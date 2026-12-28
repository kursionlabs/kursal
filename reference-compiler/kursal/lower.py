"""Lowering: inferred surface to KURS.

Ordinary local variables start in places, with loads/stores and explicit CFG
contracts computed in one forward pass (`placeflow.py`). A final frontend pass promotes roots
whose contents mention nongeneric brands to SSA block arguments, decomposing
projected products and generating generic value adapters for lending. Only
function-generic brands may remain in core local declarations.

Lowering.run first infers every function body in the resolved, signature-built
graph. FnLower consumes those annotated bodies after FnInfer.finish: local uses
and binders have matching IDs, calls have targets, and closures have captures.
Core types and call substitutions have their solved metavariables replaced.
Annotations conditional on syntax (such as a struct spread ID) are read only
for that form; lookup-only paths and folded constant subexpressions need no ty.

The result is a `core.Program`, ready for core checking before C emission.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from contextlib import AbstractContextManager, nullcontext
from dataclasses import dataclass, field, replace
from typing import Never, Optional, assert_never
from functools import partial
from itertools import count
from . import core as C
from .core import operand_of, operands_of
from . import syntax as S
from .check import Checker
from .formation import Formation
from .placeflow import PlaceFlow, place_name
from .promote import promote_locals
from .lang import OPTION_VARIANTS, RESULT_VARIANTS
from .literals import valid_literal
from .core import overlap
from .infer import (POINTER_OPS, BuiltinCall, Capture, ClosureCall, LentClosureCall, FnCall, FStringWrite, Infer, PointerCall, Receiver, TypedBuiltinCall,
                    TraitCall, TupleCall, ValueCall, VariantCall)
from .sexpr import Atom, KursError, List, Position, Str
from .sigs import OPERATORS, ConstValue, InstanceSig, OpConst, Sig, Signatures
from .resolve import Resolver, listed
from .entry import entry_wrapper, not_an_entry
from .termination import check_mono_termination
from .types import (apart, brand_name, checked_only, contains, equal, foreach_item, function_types, mapped_component, mapped_operand,
                    bool_cast_fits, pointer_cast_fits, Surface, Types, free_brands, subst)

ORDERINGS = {"Relaxed": "relaxed", "Acquire": "acquire", "Release": "release", "AcqRel": "acq_rel",
             "SeqCst": "seq_cst"}
# Each operation that needs unsafe, as the source writes it. A cast is not here: `expr_cast` says
# which casts need unsafe where the cast is written.
UNSAFE_WRITTEN: dict[C.Operation, str] = {
    C.Op.PTR_LOAD: "reading through a raw pointer", C.Op.PTR_STORE: "writing through a raw pointer",
    C.Op.PTR_LOAD_VOLATILE: "a volatile read through a raw pointer", C.Op.PTR_OFFSET: "offsetting a raw pointer",
    C.Op.PTR_STORE_VOLATILE: "a volatile write through a raw pointer", C.Op.ALLOCA: "calling alloca",
    C.Op.STATIC_BRAND: "calling static_brand", C.AtomicOp.FENCE: "calling fence",
    **{op: "an atomic access through a raw pointer" for op in C.AtomicOp if op is not C.AtomicOp.FENCE}}


# What a match arm covers: enum variant names, or integer ranges; empty for the wildcard.
type Cover = list[str | tuple[int, int]]


class LowerError(KursError):
    pass


def fail(message: str, pos: Optional[Position] = None) -> Never:
    raise LowerError(message, pos)


type BindingId = int | str       # source binder id, or a component of a ..rest bundle


@dataclass
class LoweredProgram(C.Program):
    # The function C's `main` enters, for an executable: its entry's wrapper (`entry.entry_wrapper`).
    entry: Optional[str] = None


@dataclass
class Binding:
    name: str
    ty: C.Type
    path: Optional[str] = None
    fields: Optional[dict[str, BindingId]] = None    # a `..rest` bundle: field -> binding id
    slot: Optional[str] = None        # a Copy local held as SSA values
    lent: Optional[LentSlots] = None  # a lent closure: where its parts are


@dataclass
class LentSlots:
    """Where a lent closure's parts are in the function being lowered: its Copy captures, one value, in
    `env`'s slot; the places it lends shared, then `&mut`, with their types; and its code, in `code`'s slot."""
    env: str
    env_ty: C.Type
    shared: list[tuple[str, C.Type]]
    mutable: list[tuple[str, C.Type]]
    code: str
    code_ty: C.Fn


@dataclass
class LentParts:
    """A lent closure as the arguments it is passed as: its Copy captures, one value; the places it lends
    shared, then `&mut`; and its code, read just before the call."""
    env: str
    env_ty: C.Type
    shared: list[tuple[str, C.Type]]
    mutable: list[tuple[str, C.Type]]
    code: Callable[[], str]
    code_ty: C.Fn
    # The lent closures it brings, itself or captured, by their Copy captures' slot: each one's name.
    closures: dict[str, str] = field(default_factory=dict)


def lent_code_type(code: C.Fn, env_ty: C.Type, shared: Sequence[C.Type], mutable: Sequence[C.Type]) -> C.Fn:
    """The code of a lent closure whose code type is `code` (taking its environment first), as it is
    called: its Copy captures, a value of `env_ty`; the places it lends shared, then `&mut`; then its own
    parameters."""
    k = len(shared) + len(mutable)
    places = frozenset(range(1, 1 + k)) | {p + k for p in code.places if p}
    lent_shared = frozenset(range(1, 1 + len(shared))) | {p + k for p in code.shared if p}
    return C.Fn((env_ty, *shared, *mutable, *code.params[1:]), code.ret, code.unsafe, places, lent_shared)


def lent_params(sig: Sig | C.Method) -> list[int]:
    """The indices of `sig`'s lent closure parameters."""
    return [k for k in sorted(sig.places) if C.lent_code(sig.ptypes[k]) is not None]


Key = tuple[tuple[int, int], ...]
Chain = tuple[tuple[str, Key], ...]


@dataclass
class SpecialSig:
    """A signature specialized to how many places each lent closure parameter lends shared and `&mut`
    (`Lowering.specialize`): the type parameters, without the lent closures' environments; the parameters;
    and, per lent closure parameter, its Copy captures' type, its places' types and its code's type."""
    params: tuple[C.Param, ...]
    pnames: tuple[str, ...]
    ptypes: tuple[C.Type, ...]
    places: frozenset[int]
    shared: frozenset[int]
    expansion: dict[int, tuple[C.Type, list[C.Type], list[C.Type], C.Fn]]


def special_signature(sig: Sig | C.Method, pnames: Sequence[str], key: Key) -> SpecialSig:
    """`sig` specialized to `key`: each lent closure parameter becomes its Copy captures, a value of a type
    parameter of its own, then one place parameter per place it lends, each of a type parameter of its own,
    then its code."""
    lent = lent_params(sig)
    envs = special_envs(sig)
    params = [p for p in sig.params if p.name not in envs]
    names: list[str] = []
    ptypes: list[C.Type] = []
    places: set[int] = set()
    shared: set[int] = set()
    expansion: dict[int, tuple[C.Type, list[C.Type], list[C.Type], C.Fn]] = {}
    for k, (pname, ty) in enumerate(zip(pnames, sig.ptypes)):
        if k in lent:
            j = lent.index(k)
            ns, nm = key[j]
            captured = C.Param(f"Captured#{j}", C.COPY)
            lents = [C.Param(f"Lent#{j}_{i}", C.ANY) for i in range(ns)]
            lent_muts = [C.Param(f"LentMut#{j}_{i}", C.ANY) for i in range(nm)]
            params.extend((captured, *lents, *lent_muts))
            code = C.lent_code(ty)
            assert code is not None
            env_ty = C.Named(captured.name)
            s_tys: list[C.Type] = [C.Named(q.name) for q in lents]
            m_tys: list[C.Type] = [C.Named(q.name) for q in lent_muts]
            code_ty = lent_code_type(code, env_ty, s_tys, m_tys)
            expansion[k] = (env_ty, s_tys, m_tys, code_ty)
            names.append(f"e_{pname}")
            ptypes.append(env_ty)
            for i, st in enumerate(s_tys):
                shared.add(len(ptypes))
                places.add(len(ptypes))
                names.append(f"{pname}#l{i}")
                ptypes.append(st)
            for i, mt in enumerate(m_tys):
                places.add(len(ptypes))
                names.append(f"{pname}#m{i}")
                ptypes.append(mt)
            names.append(f"c_{pname}")
            ptypes.append(code_ty)
            continue
        if k in sig.places:
            places.add(len(ptypes))
        if k in sig.shared:
            shared.add(len(ptypes))
        names.append(pname)
        ptypes.append(ty)
    return SpecialSig(tuple(params), tuple(names), tuple(ptypes), frozenset(places), frozenset(shared), expansion)


def special_name(name: str, key: Key) -> str:
    """The name of `name`'s specialization to `key`: `each#s0m1`."""
    return f"{name}#" + "".join(f"s{s}m{m}" for s, m in key)


class BlockB:
    """A block under construction."""

    def __init__(self, label: str, params: Sequence[tuple[str, C.Type]], brands: Sequence[str]) -> None:
        self.label, self.params, self.brands = label, list(params), tuple(brands)
        self.instrs: list[C.Instr] = []
        self.term: Optional[C.Terminator] = None


@dataclass
class Loop:
    """A loop being lowered: `continue` jumps to its head, `break` to its exit, which a `for` loop makes at
    its first `break`, open on the brands open where the loop is."""
    head: BlockB
    exit: Optional[BlockB]
    brands: tuple[str, ...]
    where: str


@dataclass
class OperandValue:
    index: int
    value: str
    ty: C.Type
    pos: Optional[Position]
    raw: str = ""
    place: Optional[str] = None
    hint: str = ""      # the local it was read from, which names it in a message (`place_name`)


def written_place(expr: S.Expr) -> Optional[str]:
    """`expr` as written, when it is a name and fields, `x` or `x.a.0`."""
    match expr:
        case S.Path(segments=((name, ()),)):
            return name
        case S.Field(value=value, name=name):
            inner = written_place(value)
            return None if inner is None else f"{inner}.{name}"
    return None


def set_apart(fun: C.Fun, outer: tuple[C.Param, ...]) -> None:
    """Rename each package binder of a type `fun` writes that would shadow a brand of `fun` (`apart`)."""
    scope = ({"static"} | {p.name for p in outer + fun.params if p.kind == C.BRAND}
             | {b for block in fun.blocks for b in block.brands}
             | {b for block in fun.blocks for i in block.instrs for b in i.binders})
    fun.ptypes, fun.ret = tuple(apart(t, scope) for t in fun.ptypes), apart(fun.ret, scope)
    fun.locals = tuple((name, apart(t, scope)) for name, t in fun.locals)
    for block in fun.blocks:
        block.params = tuple((name, apart(t, scope)) for name, t in block.params)
        for i in block.instrs:
            i.ty = None if i.ty is None else apart(i.ty, scope)
            i.tys = tuple(apart(t, scope) for t in i.tys)
        if isinstance(block.term, C.Switch):
            block.term.ty = apart(block.term.ty, scope)


class Lowering:
    """The program-wide state."""

    def __init__(self, resolver: Resolver, sigs: Signatures) -> None:
        self.r, self.sigs = resolver, sigs
        self.program = LoweredProgram(types=sigs.types, traits=dict(sigs.traits))
        self.types = Types(self.program)
        self.datas: dict[bytes, str] = {}
        self.closures = count()
        self.value_types: dict[int, dict[str, C.Type]] = {}
        # Each function's blocks where paths meet: label -> where in the source, for place-flow messages.
        self.sites: dict[int, dict[str, str]] = {}
        self.callees: dict[int, dict[str, frozenset[int]]] = {}
        self.required_places: set[int] = set()
        # Functions that take lent closures, lowered only as specializations: name -> (Sig, node, module).
        self.lent_takers: dict[str, tuple[Sig, S.Fn, C.ModuleId]] = {}
        self.specials: dict[tuple[str, tuple[tuple[int, int], ...]], str] = {}
        self.pending_specials: list[tuple[str, Sig, tuple[tuple[int, int], ...], tuple[tuple[str, tuple[tuple[int, int], ...]], ...]]] = []
        self.special_envs: dict[str, set[str]] = {}
        # Trait methods' specializations, each lowered for every instance of the trait: (trait, method, key)
        # -> the specialized method's name, and those still to lower, with the chain that asked for each.
        self.method_specials: dict[tuple[str, str, Key], str] = {}
        self.pending_methods: list[tuple[str, str, Key, Chain]] = []

    def specialize(self, sig: Sig, key: tuple[tuple[int, int], ...],
                   chain: tuple[tuple[str, tuple[tuple[int, int], ...]], ...], pos: Optional[Position]) -> tuple[str, set[str]]:
        """The specialization of the function `sig` names to lent closures that lend `key`'s places, shared
        and `&mut`, one pair per lent closure parameter, and the environment parameters it replaces. A
        specialization asked for while lowering one of the same function that lends fewer places could
        lead to ever more (`walk(left, &mut |x| f(x + 1))`), and is rejected, as a specialization that
        grows is in a recursive component (`termination.check_mono_termination`)."""
        if sig.name not in self.lent_takers:
            fail(f"internal error: {sig.name} takes no lent closure", pos)
        self.bounded(sig.name, key, chain, pos)
        found = self.specials.get((sig.name, key))
        if found is None:
            found = special_name(sig.name, key)
            self.specials[sig.name, key] = found
            self.pending_specials.append((found, sig, key, chain))
        return found, self.special_envs[sig.name]

    @staticmethod
    def bounded(name: str, key: Key, chain: Chain, pos: Optional[Position]) -> None:
        """A specialization of `name` asked for while lowering one of the same that lends fewer places could
        lead to ever more, and is rejected."""
        for earlier_name, earlier in chain:
            if earlier_name == name and sum(s + m for s, m in key) > sum(s + m for s, m in earlier):
                fail(f"{name} passes a lent closure that captures one of its own lent closures to a "
                     "recursive call, so every level would lend more places; pass the closure on unchanged", pos)

    def specialize_method(self, trait: str, method: C.Method, key: Key, chain: Chain,
                          pos: Optional[Position]) -> tuple[str, set[str]]:
        """The specialization of the trait method `method` to lent closures that lend `key`'s places, and the
        environment parameters it replaces. The key comes from the call, never from the instance, so each
        instance of the trait gets the specialization; a recursive call through any of them that lends more
        places is rejected as for a function (`specialize`)."""
        self.bounded(f"{trait}::{method.name}", key, chain, pos)
        found = self.method_specials.get((trait, method.name, key))
        if found is None:
            found = special_name(method.name, key)
            self.method_specials[trait, method.name, key] = found
            self.pending_methods.append((trait, method.name, key, chain))
        return found, special_envs(method)

    def lang_name(self, item: str) -> str:
        """The name of the lang item `item`, which inference found."""
        return self.sigs.name(self.sigs.lang(item))

    def lang_sig(self, item: str) -> Sig:
        return self.sigs.sigs[self.sigs.lang(item)]

    def run(self) -> LoweredProgram:
        """Lowers the program, pass by pass."""
        inference = Infer(self.r, self.sigs)
        inference.run()
        self.required_places = inference.required_places
        self.collect_lent_takers()
        self.seed_specializations()
        self.lower_functions()
        lowered_instances = self.lower_instances()
        self.drain_specializations(lowered_instances)
        self.specialize_trait_signatures()
        self.known_consts()
        self.plan_functions()
        return self.program

    def collect_lent_takers(self) -> None:
        """The functions with a body that take lent closures, which are lowered only as specializations."""
        for decl, sig in self.sigs.sigs.items():
            if isinstance(decl.node, S.Fn) and decl.node.body is not None and lent_params(sig):
                assert decl.module is not None
                self.lent_takers[sig.name] = (sig, decl.node, decl.module)
                self.special_envs[sig.name] = special_envs(sig)

    def seed_specializations(self) -> None:
        """Each body that takes lent closures is lowered, so checked, whoever calls it: at least as closures
        that lend no places, which checks it as any other key would, since it sees their places only as
        type parameters. So is each trait method that takes them."""
        for taker, _, _ in list(self.lent_takers.values()):
            self.specialize(taker, tuple((0, 0) for _ in lent_params(taker)), (), None)
        for owner, declared in self.sigs.traits.items():
            for m in declared.methods:
                if lent_params(m):
                    self.specialize_method(owner, m, tuple((0, 0) for _ in lent_params(m)), (), None)

    def lower_functions(self) -> None:
        """The externs, and each function with a body that takes no lent closure."""
        program = self.program
        for decl, sig in self.sigs.sigs.items():
            if isinstance(decl.node, S.Extern):
                with self.r.located(decl.module, decl.node.pos):
                    self.foreign_signature(decl.node, sig)
                program.externs[decl.node.name] = C.Extern(decl.node.name, sig.ret, sig.ptypes)
            elif sig.name in self.lent_takers:
                continue
            elif isinstance(decl.node, S.Fn) and decl.node.body is not None:
                node = decl.node
                with self.r.located(decl.module, node.pos):
                    program.funs[sig.name] = self.function(sig, node, sig.name)

    def lower_instances(self) -> list[tuple[C.Instance, InstanceSig, S.InstanceDecl, C.ModuleId]]:
        """Each instance, with its methods that take no lent closure; each with what its trait methods'
        specializations need."""
        lowered_instances: list[tuple[C.Instance, InstanceSig, S.InstanceDecl, C.ModuleId]] = []
        for inst, item, module in self.sigs.instances:
            methods = []
            for sig, node in zip(inst.methods, item.methods):
                if lent_params(sig):
                    continue  # lowered only as specializations, in `drain_specializations`
                with self.r.located(module, node.pos):
                    fun = self.function(sig, node, node.name)
                fun.params = sig.params[len(inst.params):]
                fun.premises = sig.premises[len(inst.premises):]
                methods.append(fun)
            lowered = C.Instance(inst.trait, inst.params, inst.premises, inst.head, tuple(methods), inst.module, inst.pos,
                                 inst.unsafe)
            self.program.instances.setdefault(inst.trait, []).append(lowered)
            lowered_instances.append((lowered, inst, item, module))
        return lowered_instances

    def drain_specializations(self, lowered_instances: list[tuple[C.Instance, InstanceSig, S.InstanceDecl, C.ModuleId]]) -> None:
        """The specializations of functions and trait methods that take lent closures, each lowered once
        something asks for it; a trait method's, for every instance of its trait."""
        while self.pending_specials or self.pending_methods:
            if self.pending_methods:
                self.specialize_pending_method(lowered_instances, self.pending_methods.pop())
                continue
            self.specialize_pending_function(self.pending_specials.pop())

    def specialize_pending_method(self, lowered_instances: list[tuple[C.Instance, InstanceSig, S.InstanceDecl, C.ModuleId]],
                                  pending: tuple[str, str, Key, Chain]) -> None:
        """A trait method's specialization, in each instance of its trait."""
        owner, m_name, key, chain = pending
        name = self.method_specials[owner, m_name, key]
        for lowered, inst, item, module in lowered_instances:
            if inst.trait != owner:
                continue
            sig, node = next((s, n) for s, n in zip(inst.methods, item.methods) if n.name == m_name)
            with self.r.located(module, node.pos):
                special = SpecialLower(self, sig, node, name, key, chain, f"{owner}::{m_name}").run()
            special.params = special.params[len(inst.params):]
            special.premises = sig.premises[len(inst.premises):]
            lowered.methods = (*lowered.methods, special)

    def specialize_pending_function(self, pending: tuple[str, Sig, Key, Chain]) -> None:
        """A function's specialization."""
        name, sig, key, chain = pending
        _, node, module = self.lent_takers[sig.name]
        with self.r.located(module, node.pos):
            self.program.funs[name] = SpecialLower(self, sig, node, name, key, chain).run()

    def specialize_trait_signatures(self) -> None:
        """A trait's methods that take lent closures are its specializations."""
        program = self.program
        for t_name, declared in list(program.traits.items()):
            if not any(lent_params(m) for m in declared.methods):
                continue
            kept = [m for m in declared.methods if not lent_params(m)]
            for (owner, m_name, key), name in self.method_specials.items():
                if owner != t_name:
                    continue
                m = next(m for m in declared.methods if m.name == m_name)
                spec = special_signature(m, [f"p{k}" for k in range(len(m.ptypes))], key)
                kept.append(C.Method(name, m.ret, spec.ptypes, m.unsafe, spec.places, spec.shared, spec.params))
            program.traits[t_name] = replace(declared, methods=tuple(kept))

    def known_consts(self) -> None:
        """Each constant whose value is known before the target, though code uses only its value."""
        for scope in self.r.scopes.values():
            for decl in scope.decls.values():
                value = self.sigs.consts.get(decl) if decl.kind == "const" else None
                if value is not None and value[0] in ("int", "bool"):
                    kind, v, ty = value
                    assert isinstance(ty, C.Prim)
                    name = self.sigs.name(decl)
                    self.program.consts[name] = C.Const(name, ty, ("true" if v else "false") if kind == "bool" else str(v), decl.module)

    def plan_functions(self) -> None:
        """Plans each function's place contracts (`plan`), then each instance method's. The checker's
        formation, under its premise discharge, forms the declarations first and then each function as
        planned: lowering completes type formation, which inference leaves under binders to it. Every
        type declaration is the signatures', whose expansion they checked."""
        program = self.program
        try:
            formation = Checker(program).formation
        except KursError as error:
            fail(error.message, error.pos)
        flow = PlaceFlow(program)
        for fun in list(program.funs.values()):
            with self.located(fun):
                self.plan(flow, formation, fun, None)
        for insts in program.instances.values():
            for lowered in insts:
                for method in lowered.methods:
                    with self.located(method):
                        self.plan(flow, formation, method, lowered)

    def plan(self, flow: PlaceFlow, formation: Formation, fun: C.Fun, instance: Optional[C.Instance]) -> None:
        """Plans `fun`'s place contracts, promotes its branded roots, sets its package binders apart and
        forms it. An instance method's outer parameters and premises are its `instance`'s."""
        program = self.program
        flow.plan(fun, instance, diagnose=True, sites=self.sites.pop(id(fun), {}), callees=self.callees.pop(id(fun), {}))
        try:
            helpers = promote_locals(fun, self.types, (instance.params if instance else ()) + fun.params,
                                     (instance.premises if instance else ()) + fun.premises,
                                     self.value_types.pop(id(fun), {}))
            for helper in helpers:
                program.funs[helper.name] = helper
                set_apart(helper, ())
                formation.function(helper)
            set_apart(fun, instance.params if instance else ())
            formation.function(fun, instance.params if instance else (),
                               instance.premises if instance else ())
        except KursError as error:
            fail(error.message, error.pos)

    def foreign_signature(self, node: S.Extern, sig: Sig) -> None:
        """The core's rules for an extern's signature (`Checker.foreign_signature`), at the source: it takes no
        type or brand parameter and no place parameter, which foreign code cannot lend back, a parameter has
        a memory form, the result holds nothing only checked code makes and no layout the compiler chooses
        and is zero-size only if it is Copy, and every function type in it is an `unsafe fn` type, whose
        parameters and result foreign code makes or takes as it does an extern's. Each error is at the
        parameter or the result type it is about."""
        name = node.name
        if sig.params:
            fail(f"extern {name} takes no type or brand parameters")
        for param in node.params:
            if param.lend:
                fail(f"extern {name} takes a place parameter; foreign code takes values", param.pos)
        for t, param in zip(sig.ptypes, node.params):
            if self.types.zero_size(t):
                fail(f"extern {name} takes a zero-size type, which has no memory form", param.pos)
        if not isinstance(sig.ret, C.Never) and contains(self.types, sig.ret, checked_only):
            fail(f"extern {name} cannot return a package, a brand witness, a safe function "
                 "value, a transform or Never, which only checked code makes", node.ret_pos)
        if self.types.chosen_layout(sig.ret):
            fail(f"extern {name} cannot return an enum or a NonNull, whose layout the compiler chooses", node.ret_pos)
        if not isinstance(sig.ret, C.Never) and self.types.zero_size(sig.ret) and not self.types.is_copy(sig.ret):
            fail(f"extern {name} returns a zero-size linear type, which foreign code would make from nothing",
                 node.ret_pos)
        inner = f"extern {name} has an unsafe fn type in its signature that"
        parts = [*zip(sig.ptypes, (param.pos for param in node.params)), (sig.ret, node.ret_pos)]
        for part, pos in parts:
            if any(not fn.unsafe for fn in function_types(self.types, part)):
                fail(f"extern {name} has a safe function type in its signature; foreign code makes and calls only "
                     "unsafe fn values", pos)
        for part, pos in parts:
            for fn in function_types(self.types, part):
                for k, t in enumerate((*fn.params, fn.ret)):
                    if k < len(fn.params) and self.types.zero_size(t):
                        fail(f"{inner} takes a zero-size type, which has no memory form", pos)
                    if contains(self.types, t, checked_only):
                        fail(f"{inner} takes or returns a package, a brand witness, a safe function value, a "
                             "transform or Never, which only checked code makes", pos)
                    if self.types.chosen_layout(t):
                        fail(f"{inner} takes or returns an enum or a NonNull, whose layout the compiler chooses", pos)
                if self.types.zero_size(fn.ret) and not self.types.is_copy(fn.ret):
                    fail(f"{inner} returns a zero-size linear type, which C's void would make vanish", pos)

    def located(self, fun: C.Fun) -> AbstractContextManager[None]:
        return self.r.located(fun.module, fun.pos) if fun.module is not None else nullcontext()

    def function(self, sig: Sig, node: S.Fn, name: str) -> C.Fun:
        return FnLower(self, sig, node, name).run()

    def data(self, text: str) -> tuple[str, int]:
        """A static byte array holding `text` and a zero byte after it, so that it has an element even for
        the empty string; returns its name and the length of `text`."""
        raw = text.encode()
        if raw not in self.datas:
            label = f"string#{len(self.datas)}"
            init = List([Str(text), Atom("0")])
            self.datas[raw] = label
            self.program.datas[label] = C.Data(label, C.Array(C.Prim("u8"), len(raw) + 1), init)
        return self.datas[raw], len(raw)


class FnLower[N: S.Fn | S.Closure | S.Foreach]:
    """Translate one function, appending instructions to the current block.

    `cur` is None before entry and after a terminator. `start` selects an open
    block; `terminate` closes it. Expression rules return a value name on paths
    that continue, including a constructed unit value for unit expressions.
    They return None when no path continues, leaving `cur` as None.
    """

    def __init__(self, lowering: Lowering, sig: Sig, node: N, name: str) -> None:
        self.lowering, self.sig, self.node, self.name = lowering, sig, node, name
        self.types = lowering.types
        assert sig.module is not None
        self.module = sig.module
        self.kinds: dict[str, C.Kind] = {p.name: p.kind for p in sig.params}
        self.blocks: list[BlockB] = []
        # Where paths meet, for place-flow messages: a block's label, or `source>target` for one edge, ->
        # where in the source.
        self.sites: dict[str, str] = {}
        # each function value called, by its value: the parameters it lends shared, as a named function's
        self.callees: dict[str, frozenset[int]] = {}
        self.loops: list[Loop] = []
        self.cur: Optional[BlockB] = None
        self.vty: dict[str, C.Type] = {}
        self.bindings: dict[BindingId, Binding] = {}
        self.definitions: dict[tuple[str, str], str] = {}
        self.inputs: dict[tuple[str, str], str] = {}
        self.pending_inputs: list[tuple[str, str, str]] = []
        # A binding a lent closure captured at field paths only (`p.right`): each path with the binding that
        # stands for what is at it. The body names the binding only through those paths.
        self.parts: dict[BindingId, list[tuple[tuple[str, ...], Binding]]] = {}
        self.locals: list[tuple[str, C.Type]] = []
        self.open_brands: list[str] = []
        self.brand_map: dict[str, C.Type] = {}
        # Brand parameters that stand for brands opened in a block of the source function: the code of a
        # lent closure takes the brands open where it is lent (`lent_brands`), and a closure or foreach body
        # lifted inside it has them too, which it may not mention, as a closure or foreach body made
        # directly in that block may not (`excluded_brands`, `check_closed`).
        self.lent_brands: frozenset[str] = frozenset()
        self.excluded_brands: frozenset[str] = frozenset()
        self.unsafe_nodes: set[int] = set()
        self.lend_frames: list[list[str]] = []
        # The places a `match &` lends shared while its arms run, each with where that match is.
        self.shared_matches: list[tuple[str, str]] = []
        self.pending_operands: list[OperandValue] = []
        # Each lent closure argument, by the marker standing for it until its call is emitted: its parts.
        self.lent_args: dict[str, LentParts] = {}
        # The specializations whose lowering asked for this one's (`Lowering.specialize`).
        self.chain: tuple[tuple[str, tuple[tuple[int, int], ...]], ...] = ()
        self.n = 0
        self.pos: Optional[Position] = None

    # ---- machinery
    @property
    def current(self) -> BlockB:
        assert self.cur is not None
        return self.cur

    def fresh(self, hint: str = "v") -> str:
        self.n += 1
        return f"%{hint}{self.n}"

    def substitute_type(self, ty: C.Type) -> C.Type:
        return subst(ty, self.brand_map) if self.brand_map else ty

    def copy(self, ty: C.Type) -> bool:
        return self.types.is_copy(ty, self.kinds)

    def authorized(self, node: Optional[S.Expr]) -> bool:
        return node is not None and id(node) in self.unsafe_nodes

    def emit(self, op: C.Operation, rty: C.Type, args: Sequence[str] = (), node: Optional[S.Expr] = None,
             unsafe: bool = False, *, ty: Optional[C.Type] = None, tys: tuple[C.Type, ...] = (),
             lit: Optional[str] = None, binders: tuple[str, ...] = (), pos: Optional[Position] = None) -> str:
        pos = pos or (node.pos if node is not None else self.pos)
        if op is C.Op.CONST and isinstance(ty, C.Prim) and lit is not None and not valid_literal(ty, lit):
            fail(f"literal {lit} does not fit {ty.name}", pos or self.pos)
        if self.shared_matches:
            if op is C.Op.LOAD and not self.copy(rty):
                self.unshared(args[0], "moved out of", pos)
            elif op is C.Op.STORE:
                self.unshared(args[0], "assigned", pos)
        name = self.fresh()
        if op in (C.Op.CALL, C.Op.TRAIT_CALL):
            for frame in self.lend_frames:
                frame.extend(a for a in args if a.startswith("&") and not a.startswith("&*"))
        discharged = unsafe or self.authorized(node)
        if op in C.UNSAFE_OPS and not discharged:
            fail(f"{UNSAFE_WRITTEN[op]} needs unsafe", pos)
        if op in C.UNSAFE_OPS:
            self.memory_operation(op, args, ty, pos)
        self.current.instrs.append(C.Instr((name,), op, tuple(operands_of(args)), unsafe=discharged, pos=pos, ty=ty, tys=tys, lit=lit,
                                           binders=binders))
        self.vty[name] = rty
        return name

    def memory_operation(self, op: C.Operation, args: Sequence[str], ty: Optional[C.Type], pos: Optional[Position]) -> None:
        """The core's rules for an unsafe operation on memory, which an `unsafe` marker does not lift: a read
        through a pointer does not produce a value that holds Never; a cast does not conjure what only a
        checked operation makes, nor reinterpret a layout the compiler chooses, nor take or produce a
        zero-size type, which has no representation to reinterpret, nor convert a pointer but to or from a
        pointer or an integer; an atomic operation works on an integer, a bool or a pointer, or a type
        parameter `T` with `Atomic[T]` (`AtomicInteger[T]` for arithmetic). A load, store or
        `alloca` is never at a zero-size type, which has no memory to touch: it needs `Sized` of the type,
        so `Sized[T]` at a type parameter `T`, as nothing is checked at an instantiation."""
        target = self.vty.get(args[0]) if args else None
        pointee = target.inner if isinstance(target, C.Ptr) else None
        raw = op in (C.Op.PTR_LOAD, C.Op.PTR_LOAD_VOLATILE, C.Op.PTR_STORE, C.Op.PTR_STORE_VOLATILE)
        accessed = ty if op is C.Op.ALLOCA else pointee if raw else None
        if accessed is not None:
            if op in (C.Op.PTR_LOAD, C.Op.PTR_LOAD_VOLATILE) and contains(self.types, accessed, lambda t: isinstance(t, C.Never)):
                fail("an unsafe read cannot produce a value that holds Never", pos)
            self.raw_access(accessed, pos)
        elif op is C.Op.CAST and target is not None and ty is not None:
            if any(contains(self.types, t, self.uncastable) for t in (target, ty)):
                fail("an unsafe cast cannot produce or take apart a package, a brand witness, a function value, "
                     "a transform, a value of a type parameter or Never", pos)
            if self.types.zero_size(target) or self.types.zero_size(ty):
                fail("a zero-size type has no memory form", pos)
            if isinstance(target, C.NonNull) or isinstance(ty, C.NonNull):
                if not (isinstance(target, (C.Ptr, C.NonNull)) and isinstance(ty, (C.Ptr, C.NonNull))):
                    fail("an unsafe cast converts a NonNull only to or from a pointer", pos)
            elif self.types.chosen_layout(target) or self.types.chosen_layout(ty):
                fail("an unsafe cast cannot reinterpret an enum or a NonNull, whose layout the compiler chooses", pos)
            elif not pointer_cast_fits(self.types, target, ty):
                fail("an unsafe cast converts a pointer only to or from a pointer or an integer", pos)
            elif not bool_cast_fits(self.types, target, ty):
                fail("nothing is cast to a bool, and a bool is cast only to its byte, u8 or i8; "
                     "compare a number instead, `x != 0`", pos)
        elif isinstance(op, C.AtomicOp) and pointee is not None:
            kind = op.kind
            if kind.startswith("fetch_") and not self.types.atomic_available("AtomicInteger", pointee, self.sig.premises):
                fail(f"atomic {kind} works on a pointer to an integer, or to a T with AtomicInteger[T]", pos)
            if not self.types.atomic_available("Atomic", pointee, self.sig.premises):
                fail(f"atomic {kind} works on a pointer to an integer, a bool or a pointer, or to a T with Atomic[T]", pos)

    def raw_access(self, ty: C.Type, pos: Optional[Position]) -> None:
        """A raw read, write, `alloca` or lend of a raw pointer's target is at a `Sized` type, never a
        zero-size one (`Checker.raw_access`)."""
        if not self.types.sized_available(ty, self.sig.premises):
            if self.types.closed(ty):
                fail("a raw read, write or alloca at a zero-size type", pos)
            written = Surface((ty,), {}).show(ty)
            fail(f"a raw read, write or alloca at {written} needs Sized[{written}]", pos)

    def uncastable(self, ty: C.Type) -> bool:
        return isinstance(ty, (C.Exists, C.Brand, C.Fn, C.Foreach, C.Never)) or \
            isinstance(ty, C.Named) and not ty.args and ty.name in self.kinds

    def unit(self) -> str:
        return self.emit(C.Op.CONSTRUCT, C.UNIT, (), ty=C.UNIT)

    def destruct(self, value: str, ty: C.Type) -> list[tuple[str, C.Type]]:
        comps = self.types.fields(ty)
        names = [self.fresh("c") for _ in comps]
        if value.startswith("&") and not self.copy(ty):
            self.unshared(value, "moved out of", self.pos)
        self.current.instrs.append(C.Instr(tuple(names), C.Op.DESTRUCT, (operand_of(value),), ty=ty, pos=self.pos))
        self.vty.update(zip(names, comps))
        return list(zip(names, comps))

    def new_block(self, params: Sequence[tuple[str, C.Type]] = (), hint: str = "b") -> BlockB:
        self.n += 1
        block = BlockB(f"{hint}{self.n}", params, self.open_brands)
        self.blocks.append(block)
        return block

    def start(self, block: BlockB) -> None:
        self.cur = block
        for name, ty in block.params:
            self.vty[name] = ty
        self.open_brands = list(block.brands)

    def terminate(self, term: C.Terminator) -> None:
        if isinstance(term, (C.Jmp, C.Jnz, C.Switch)):
            for operand in self.pending_operands:
                if operand.place is None:
                    self.spill_operand(operand)
        self.current.term = term
        self.cur = None

    def edge(self, block: BlockB, extra: Sequence[str] = ()) -> C.Edge:
        return C.Edge(block.label, tuple(operands_of(extra)), tuple(C.Skolem(b) for b in block.brands))

    def jump(self, block: BlockB, extra: Sequence[str] = ()) -> None:
        self.terminate(C.Jmp(self.edge(block, extra), self.pos))

    def ssa_input(self, label: str, slot: str, ty: C.Type) -> str:
        key = (label, slot)
        if key not in self.inputs:
            name = self.fresh("s")
            self.inputs[key] = name
            self.vty[name] = ty
            self.pending_inputs.append((label, slot, name))
        return self.inputs[key]

    def pass_ssa_inputs(self) -> None:
        """Thread only the values a block needs through its predecessor edges."""
        if not self.pending_inputs:
            return
        blocks = {block.label: block for block in self.blocks}
        incoming: dict[str, list[tuple[str, C.Edge]]] = {}
        for block in self.blocks:
            edges: tuple[C.Edge, ...]
            match block.term:
                case C.Jmp(edge=edge):
                    edges = (edge,)
                case C.Jnz(then=then, other=other):
                    edges = (then, other)
                case C.Switch(arms=arms):
                    edges = tuple(arm.edge for arm in arms)
                case _:
                    edges = ()
            for edge in edges:
                incoming.setdefault(edge.target, []).append((block.label, edge))

        # Requests added by this walk are processed too. Each block needs at most
        # one entry value per slot, even across a loop or a join.
        for label, slot, name in self.pending_inputs:
            ty = self.vty[name]
            blocks[label].params.append((name, ty))
            for predecessor, edge in incoming.get(label, ()):
                value = self.definitions.get((predecessor, slot))
                if value is None:
                    value = self.ssa_input(predecessor, slot, ty)
                edge.args += (operand_of(value),)

    def is_plain_local(self, expr: S.Expr) -> bool:
        return isinstance(expr, S.Path) and expr.ref is not None and expr.ref[0] == "local"

    def temporary(self, ty: C.Type, hint: str = "") -> str:
        """A new local holding an expression's value; `hint`, a local it was read from, names it in a message."""
        root = f"&{hint}#tmp{len(self.locals)}"
        self.locals.append((root, ty))
        return root

    def spill_operand(self, operand: OperandValue) -> None:
        operand.place = self.temporary(operand.ty, operand.hint)
        self.emit(C.Op.STORE, C.UNIT, (operand.place, operand.value), pos=operand.pos)

    def value(self, item: S.Expr | Binding | str) -> Optional[str]:
        if isinstance(item, Binding):
            return self.read(item)
        return item if isinstance(item, str) else self.expr(item)

    def operands[Item: S.Expr | Binding | str](self, items: Sequence[Item],
                                            evaluate: Optional[Callable[[Item], Optional[str]]] = None) -> Optional[list[str]]:
        """Evaluate strictly left to right.

        Items are expressions, bindings to read, or already resolved place paths.
        A value that must survive later operands waits in a temporary place, then is
        reloaded in the final block. Calls supply `operand` to interpret explicit lends.
        A plain read of a place that the same group lends is rejected, whatever its type:
        the program states the order with a binding before the expression.
        """
        return self.operand_values(items, self.operand_group(items), evaluate)

    def operand_group(self, items: Sequence[S.Expr | Binding | str]) -> tuple[list[tuple[str, Optional[str]]], list[str]]:
        """The start of an operand group: the places its items read plainly, each with the name of the
        closure capture that reads it, if one does, and its frame of lends, which is pushed until
        `operand_values` ends the group. A closure reads what it captures when it is made: a closure passed
        by value all of it, and one lent the `Copy` captures its body only reads, which go in as copies."""
        reads: list[tuple[str, Optional[str]]] = []
        for item in items:
            if isinstance(item, Binding):
                path, ty = item.path, item.ty
            elif isinstance(item, (S.Path, S.Field, S.Index)):
                path, ty = self.place_path(item), self.substitute_type(item.ty)
            else:
                reads.extend(self.captured_reads(item))
                continue
            if path is not None:
                reads.append((path, None))
        lends: list[str] = []
        self.lend_frames.append(lends)
        return reads, lends

    def captured_reads(self, item: S.Expr | str) -> list[tuple[str, Optional[str]]]:
        """The places a closure argument reads when it is made, each with its capture's name."""
        lent = isinstance(item, S.Unary) and item.op in S.LENDS
        closure = item.operand if isinstance(item, S.Unary) and item.op in S.LENDS else item
        if not isinstance(closure, S.Closure):
            return []
        reads: list[tuple[str, Optional[str]]] = []
        for capture in closure.captures:
            if capture.binder_id not in self.bindings and capture.binder_id not in self.parts:
                continue
            binding, place, ty = self.captured_at(capture)
            if place is None or binding.lent is not None:
                continue
            if lent and not (self.copy(ty) and capture.binder_id not in closure.changed):
                continue  # lent to the call, as a place
            reads.append((place, capture.spelled))
        return reads

    def operand_values[Item: S.Expr | Binding | str](self, items: Sequence[Item],
                                                  group: tuple[list[tuple[str, Optional[str]]], list[str]],
                                                  evaluate: Optional[Callable[[Item], Optional[str]]] = None,
                                                  first: Optional[str] = None) -> Optional[list[str]]:
        """The values of the group `operand_group` started, in order; `first`, if given, is the first
        item's, evaluated already."""
        reads, lends = group
        pending = len(self.pending_operands)
        try:
            evaluate = evaluate or self.value
            order = range(len(items))
            values: dict[int, str] = {}
            saved: list[OperandValue] = []
            for n, k in enumerate(order):
                v = first if n == 0 and first is not None else evaluate(items[k])
                if v is None:
                    assert self.cur is None
                    return None
                values[k] = v
                raw, name = ("&*", v[2:]) if v.startswith("&*") else ("", v)
                if not name.startswith("&") and n + 1 < len(order):
                    ty = self.vty[name]
                    item = items[k]
                    origin = self.pos if isinstance(item, (Binding, str)) else item.pos
                    hint = item.name if isinstance(item, Binding) else \
                        item.segments[0][0] if isinstance(item, S.Path) and self.is_plain_local(item) else ""
                    operand = OperandValue(k, name, ty, origin, raw, hint=hint)
                    saved.append(operand)
                    if not raw and (isinstance(ty, C.Prim) or self.copy(ty)):
                        self.pending_operands.append(operand)
                    else:
                        self.spill_operand(operand)
            for operand in saved:
                if operand.place is not None:
                    values[operand.index] = operand.raw + self.emit(C.Op.LOAD, operand.ty, (operand.place,))
            result = [values[k] for k in range(len(items))]
            lends.extend(v for v in result if v.startswith("&") and not v.startswith("&*") and v not in self.lent_args)
            lends.extend(path for v in result if v in self.lent_args
                         for path, _ in (*self.lent_args[v].shared, *self.lent_args[v].mutable))
            for path, capture in reads:
                if any(overlap(path, lent) for lent in lends):
                    if capture is not None:
                        fail(f"{capture} is captured by value, read when the closure is made, while the same "
                             "call lends it; bind the value before the call", self.pos)
                    fail("a plain read overlaps a lend in the same operand group; "
                         "bind the value before the expression", self.pos)
            return result
        finally:
            del self.pending_operands[pending:]
            self.lend_frames.pop()

    def unshared(self, path: str, what: str, pos: Optional[Position]) -> None:
        """`path` is not moved out of, assigned or lent `&mut` while a `match &` lends an overlapping place
        shared: its arms only read the scrutinee, as a function only reads a place parameter lent `&`."""
        for lent, at in self.shared_matches:
            if overlap(path, lent):
                fail(f"'{place_name(lent)}' is lent shared (&) by the match at {at} and cannot be {what}", pos)

    def here(self) -> str:
        line, col = self.pos or (0, 0)
        return f"{line}:{col}"

    def loop_sites(self, head: BlockB) -> None:
        """Where a loop at the current position repeats through its `head`: a linear value its back edges
        bring live that the loop started without, or bring consumed that it started with."""
        self.sites[head.label] = f"when the loop at {self.here()} repeats, but not where it starts"
        self.sites[f"{head.label} loop"] = f"the loop at {self.here()}"

    def arms(self, arms: Sequence[tuple[BlockB, Callable[[], Optional[str]]]], ty: C.Type, what: str) -> Optional[str]:
        """Run each arm in its block; the arms that finish meet in a join block taking their results, the end
        of the `what` at the current position."""
        outer, mapping, ends = list(self.open_brands), dict(self.brand_map), []
        for block, body in arms:
            self.start(block)
            result = body()
            if self.cur is not None:
                assert result is not None
                ends.append((self.cur, result))
            self.open_brands, self.brand_map = list(outer), dict(mapping)
        if not ends:
            self.cur = None
            return None
        join = self.new_block([(self.fresh("r"), self.substitute_type(ty))], "join")
        self.sites[join.label] = f"on some paths to the end of the `{what}` at {self.here()}"
        for block, result in ends:
            self.cur = block
            self.jump(join, (result,))
        self.start(join)
        return join.params[-1][0]

    def scoped[Result](self, fn: Callable[[], Result]) -> Result:
        """Run `fn` in a lexical scope: the brands it opens go out of scope with it."""
        brands, mapping = list(self.open_brands), dict(self.brand_map)
        try:
            return fn()
        finally:
            self.brand_map = mapping
            if self.cur is not None:
                self.open_brands = brands

    # ---- bindings
    def declare(self, bid: BindingId, name: str, ty: C.Type, value: str) -> None:
        """Keep a Copy local in SSA when no use needs its address."""
        ty = self.substitute_type(ty)
        if name.startswith(S.UNNAMED) and not self.copy(ty):
            fail("_ cannot discard a linear value", self.pos)
        if isinstance(bid, int) and bid not in self.lowering.required_places and not self.open_brands and self.copy(ty):
            slot = str(bid)
            self.bindings[bid] = Binding(name, ty, slot=slot)
            self.definitions[self.current.label, slot] = value
            return
        root = f"&{name}#{bid}"
        self.locals.append((root, ty))
        self.bindings[bid] = Binding(name, ty, root)
        self.emit(C.Op.STORE, C.UNIT, (root, value))

    def read(self, binding: Binding) -> str:
        if binding.slot is not None:
            label = self.current.label
            value = self.definitions.get((label, binding.slot))
            if value is None:
                value = self.ssa_input(label, binding.slot, binding.ty)
            return self.emit(C.Op.COPY, binding.ty, (value,))
        if binding.path is None:
            fail(f"{binding.name} is a ..rest bundle, not a value", self.pos)
        return self.emit(C.Op.LOAD, binding.ty, (binding.path,))

    def write(self, binding: Binding, value: str) -> None:
        if binding.slot is not None:
            self.definitions[self.current.label, binding.slot] = value
            return
        assert binding.path is not None
        self.emit(C.Op.STORE, C.UNIT, (binding.path, value))

    def place_path(self, expr: S.Expr) -> Optional[str]:
        """The place path `expr` names, or None if it is not rooted at a place."""
        steps: list[str] = []
        base = expr
        while isinstance(base, (S.Field, S.Index)):
            steps.append(base.name if isinstance(base, S.Field) else str(base.index))
            base = base.value
        if not (isinstance(base, S.Path) and base.ref is not None and base.ref[0] == "local"):
            return None
        binding, rest = self.part(base.binder, tuple(reversed(steps)))
        if binding.path is None:
            return None
        return ".".join((binding.path, *rest))

    def part(self, bid: BindingId, steps: tuple[str, ...]) -> tuple[Binding, tuple[str, ...]]:
        """The binding that stands for the binding `bid` at the field path `steps`, and the steps left under
        it: the binding itself, but for one a lent closure captured at field paths (`parts`)."""
        if bid not in self.parts:
            return self.bindings[bid], steps
        for prefix, part in self.parts[bid]:
            if steps[:len(prefix)] == prefix:
                return part, steps[len(prefix):]
        raise AssertionError(f"a capture at no path that covers {'.'.join(steps)}")

    def captured_at(self, capture: Capture) -> tuple[Binding, Optional[str], C.Type]:
        """What a lent closure's capture is where it is made: the binding, the place at its path, and the
        type there."""
        binding, rest = self.part(capture.binder_id, capture.path)
        ty = binding.ty
        for step in rest:
            shape = self.types.shape(ty)
            ty = dict(shape.fields)[step] if isinstance(shape, C.Struct) else shape.elems[int(step)] \
                if isinstance(shape, C.Tuple) else ty
        place = None if binding.path is None else ".".join((binding.path, *rest))
        return binding, place, ty

    # ---- the function
    def start_entry(self, params: Sequence[tuple[str, C.Type]] = ()) -> None:
        entry = self.new_block(params, "entry")
        entry.label = "entry"
        self.start(entry)

    def parameters(self, ids: Sequence[int], offset: int = 0, sources: Sequence[str] = ()) -> None:
        """Lent parameters are roots already; value parameters bind like locals.

        An offset skips raw parameters such as a closure environment. Explicit
        sources preserve the SSA names used by generated functions.
        """
        sig = self.sig
        for k, (name, ty, bid) in enumerate(zip(sig.pnames[offset:], sig.ptypes[offset:], ids), offset):
            source = sources[k - offset] if sources else ("&" if k in sig.places else "%a_") + name
            self.current.params.append((source, ty))
            if k in sig.places:
                self.bindings[bid] = Binding(name, ty, source)
            else:
                self.vty[source] = ty
                self.declare(bid, name, ty, source)

    def run(self) -> C.Fun:
        self.start_entry()
        assert isinstance(self.node, S.Fn)
        self.parameters(self.node.param_ids)
        return self.finish_body(self.node)

    def finish_body(self, expr: S.Fn | S.Closure | S.Foreach) -> C.Fun:
        assert expr.body is not None
        value = self.expr(expr.body)
        if self.cur is not None:
            assert value is not None
            # A body's value is its tail's; a block with none ends, and drops what it holds, at its `}`.
            body = expr.body
            if isinstance(body, S.Block):
                result_pos = body.end if body.tail is None else body.tail.pos
            else:
                result_pos = body.pos
            self.terminate(C.Ret(operand_of(value), result_pos))
        return self.finish()

    def finish(self) -> C.Fun:
        self.pass_ssa_inputs()
        sig = self.sig
        blocks: list[C.Block] = []
        for b in self.blocks:
            assert b.term is not None
            blocks.append(C.Block(b.label, tuple(b.params), tuple(b.instrs), b.term, b.brands))
        inline = next((a.args[0] for a in self.node.attributes if a.name == "inline"), None) \
            if isinstance(self.node, S.Fn) else None
        fun = C.Fun(self.name, sig.params, sig.premises, sig.ret, sig.ptypes, tuple(blocks), tuple(self.locals),
                    sig.unsafe, self.module, self.node.pos, sig.shared, inline,
                    # a method's, its specializations' too, which keep its Decl; a closure's Sig has none
                    sig.decl.exposure if sig.decl is not None else None)
        brands = {p.name for p in sig.params if p.kind == C.BRAND}
        if any(not free_brands(t) <= brands for _, t in self.locals):
            self.lowering.value_types[id(fun)] = dict(self.vty)
        self.lowering.sites[id(fun)] = self.sites
        self.lowering.callees[id(fun)] = self.callees
        return fun

    def identity_args(self) -> tuple[C.Type, ...]:
        """The enclosing function's own parameters, as the type arguments that instantiate a lifted function."""
        return tuple(C.Skolem(p.name) if p.kind == C.BRAND else C.Named(p.name) for p in self.sig.params)

    def check_closed(self, ty: C.Type, local_brands: Iterable[str] = ()) -> None:
        """A lifted type may mention function parameters and brands opened inside that body, but not a brand
        parameter that stands for a block-local brand of the source function, in a closure or foreach body
        that may run after the block ends (`excluded_brands`)."""
        allowed = ({p.name for p in self.sig.params if p.kind == C.BRAND} - self.excluded_brands) | {"static"} | \
            set(local_brands)
        local = free_brands(ty) - allowed
        if local:
            fail(f"a closure or foreach body cannot mention the block-local brand {brand_name(min(local))}", self.pos)

    # ---- expressions
    def expr(self, expr: S.Expr) -> Optional[str]:
        """Return the expression's value in the current block, or None if control cannot continue."""
        if self.cur is None:
            return None
        previous, self.pos = self.pos, expr.pos
        try:
            return self.lower_expr(expr)
        finally:
            self.pos = previous

    def lower_expr(self, expr: S.Expr) -> Optional[str]:
        match expr:
            case S.Lit(): return self.expr_lit(expr)
            case S.Path(): return self.expr_path(expr)
            case S.Tuple(): return self.expr_tuple(expr)
            case S.Array(): return self.expr_tuple(expr)
            case S.StructLit(): return self.expr_struct_lit(expr)
            case S.ForeachLit(): return self.expr_foreach_lit(expr)
            case S.Block(): return self.expr_block(expr)
            case S.If(): return self.expr_if(expr)
            case S.Match(): return self.expr_match(expr)
            case S.Closure(): return self.expr_closure(expr)
            case S.Return(): return self.expr_return(expr)
            case S.Break(): return self.expr_break()
            case S.Continue(): return self.expr_continue()
            case S.Pack(): return self.expr_pack(expr)
            case S.Foreach(): return self.expr_foreach(expr)
            case S.Binop(): return self.expr_binop(expr)
            case S.Unary(): return self.expr_unary(expr)
            case S.Cast(): return self.expr_cast(expr)
            case S.UnsafeStore(): return self.expr_unsafe_store(expr)
            case S.Field(): return self.expr_field(expr)
            case S.Index(): return self.expr_field(expr)
            case S.Call(): return self.expr_call(expr)
            case S.Try(): return self.expr_try(expr)
            case S.While(): return self.expr_while(expr)
            case S.For(): return self.expr_for(expr)
            case S.FStr(): raise AssertionError("inference rejects an f-string that is not written or lent")
        assert_never(expr)

    def expr_lit(self, expr: S.Lit) -> Optional[str]:
        ty = self.substitute_type(expr.ty)
        if expr.kind == "str":
            assert isinstance(expr.value, str)
            return self.string(expr.value)
        if expr.kind == "bool":
            return self.emit(C.Op.CONST, ty, ty=ty, lit="true" if expr.value else "false")
        return self.emit(C.Op.CONST, ty, ty=ty, lit=str(expr.value))

    def string(self, text: str) -> str:
        """A string literal: a `Str['static]` over static bytes."""
        data, n = self.lowering.data(text)
        u8, static = C.Prim("u8"), C.Skolem("static")
        d = self.emit(C.Op.DATA, C.Ptr(C.Array(u8, n + 1)), (data,))
        p = self.emit(C.Op.CAST, C.Ptr(u8), (d,), ty=C.Ptr(u8), unsafe=True)
        brand = self.emit(C.Op.STATIC_BRAND, C.Brand(static), unsafe=True)
        length = self.emit(C.Op.CONST, C.USIZE, ty=C.USIZE, lit=str(n))
        sig = self.lowering.lang_sig("Str::from_raw_parts_branded")
        str_ty = C.Named(self.lowering.lang_name("Str"), (static,))
        return self.emit(C.Op.CALL, str_ty, (sig.name, p, length, brand), tys=(static,), unsafe=True)

    def expr_tuple(self, expr: S.Tuple | S.Array) -> Optional[str]:
        vals = self.operands(list(expr.elems))
        if vals is None:
            return None
        ty = self.substitute_type(expr.ty)
        # `[x, ..]` copies its last element into the rest, as the checker's `construct` requires.
        if isinstance(ty, C.Array) and len(vals) < ty.length and not self.copy(ty.elem):
            fail("an array literal with `..` repeats its last element, whose type must be Copy", expr.pos)
        return self.emit(C.Op.CONSTRUCT, ty, vals, ty=ty)

    def expr_block(self, expr: S.Block) -> Optional[str]:
        def body() -> Optional[str]:
            for s in expr.stmts:
                if self.cur is None:
                    break
                self.stmt(s)
            if self.cur is None:
                return None
            return self.expr(expr.tail) if expr.tail is not None else self.unit()
        return self.scoped(body)

    def expr_path(self, expr: S.Path) -> Optional[str]:
        ref = expr.ref
        assert ref is not None
        if ref[0] == "local":
            return self.read(self.bindings[expr.binder])
        if expr.folded is not None:
            return self.const(expr.folded)
        if isinstance(expr.call, FnCall):
            call = expr.call
            return self.emit(C.Op.FN, self.substitute_type(expr.ty), (call.name,), tys=tuple(self.substitute_type(t) for t in call.targs))
        if isinstance(expr.call, VariantCall):
            return self.variant(expr.call.variant, expr.ty, None)
        fail(f"cannot lower the path {'::'.join(expr.names)}", expr.pos)

    def const(self, value: ConstValue) -> str:
        if value[0] == "str":
            return self.string(value[1])
        if value[0] == "op":
            return self.operation(value)
        if value[0] == "unit":
            return self.emit(C.Op.CONSTRUCT, value[2], [], ty=value[2])
        kind, v, ty = value
        assert ty is not None
        lit = ("true" if v else "false") if kind == "bool" else str(v)
        return self.emit(C.Op.CONST, ty, ty=ty, lit=lit)

    def operation(self, value: OpConst) -> str:
        """A constant operation the C compiler folds, as the instructions that compute it."""
        _, (op, operands), ty = value
        if op in ("and", "or"):
            c = self.const(operands[0])
            right = lambda: self.const(operands[1])
            constant = lambda: self.emit(C.Op.CONST, C.BOOL, ty=C.BOOL, lit="false" if op == "and" else "true")
            result = self.branch(c, right, constant, C.BOOL, "&&") if op == "and" else self.branch(c, constant, right, C.BOOL, "||")
            assert result is not None
            return result
        args = tuple(self.const(operand) for operand in operands)
        if op == "neg":
            return self.negate(args[0], ty)
        if op == "not":
            return self.complement(args[0], ty)
        if op in ("int_cast", "float_cast"):
            return self.emit(C.op_of(op), ty, args, ty=ty)
        return self.emit(C.op_of(op), ty, args)

    def expr_binop(self, expr: S.Binop) -> Optional[str]:
        # A chain `a + b - c ...` or `a && b || c ...` nests to the left, and is lowered by a loop over its
        # links rather than by recursion.
        short = expr.op in ("&&", "||")
        chain = [expr]
        while isinstance(chain[-1].left, S.Binop) and (chain[-1].left.op in ("&&", "||")) == short:
            chain.append(chain[-1].left)
        if short:
            c = self.expr(chain[-1].left)
            for link in reversed(chain):
                if c is None:
                    return None
                self.pos = link.pos
                c = self.short_circuit(link, c)
            return c
        # Each link's operand group starts outermost first, as each starts before its left operand.
        groups = []
        for link in chain:
            self.pos = link.pos
            groups.append(self.operand_group([link.left, link.right]))
        value: Optional[str] = None
        for depth in reversed(range(len(chain))):
            link = chain[depth]
            self.pos = link.pos
            operands = self.operand_values([link.left, link.right], groups[depth], first=value)
            if operands is None:
                del self.lend_frames[len(self.lend_frames) - depth:]
                return None
            value = self.emit(C.op_of(OPERATORS[link.op]), self.substitute_type(link.ty), operands)
        return value

    def short_circuit(self, expr: S.Binop, c: str) -> Optional[str]:
        """`&&` or `||` once its left operand is `c`."""
        lit = "false" if expr.op == "&&" else "true"
        constant = lambda: self.emit(C.Op.CONST, C.BOOL, ty=C.BOOL, lit=lit)
        if expr.op == "&&":
            return self.branch(c, lambda: self.expr(expr.right), constant, C.BOOL, "&&")
        return self.branch(c, constant, lambda: self.expr(expr.right), C.BOOL, "||")

    def expr_unary(self, expr: S.Unary) -> Optional[str]:
        op = expr.op
        if op == "unsafe":
            node = expr.operand
            while isinstance(node, S.Try) or isinstance(node, S.Unary) and node.op in S.LENDS:
                node = node.value if isinstance(node, S.Try) else node.operand
            self.unsafe_nodes.add(id(node))
            return self.expr(expr.operand)
        if op in S.LENDS:
            return self.expr(expr.operand)
        if op == "*":
            p = self.expr(expr.operand)
            return None if p is None else self.emit(C.Op.PTR_LOAD, self.substitute_type(expr.ty), (p,), node=expr)
        ty = self.substitute_type(expr.ty)
        if op == "-" and expr.group is None and isinstance(expr.operand, S.Lit) and expr.operand.kind in ("int", "float"):
            # A minus right before a number literal is part of it, `-128i8`; `-(128i8)` negates a literal
            # that must fit on its own. An integer's -0 is 0, which is how a literal spells it; a float's
            # keeps its sign.
            if expr.operand.kind == "int" and expr.operand.value == 0:
                return self.emit(C.Op.CONST, ty, ty=ty, lit="0")
            return self.emit(C.Op.CONST, ty, ty=ty, lit="-" + str(expr.operand.value))
        v = self.expr(expr.operand)
        if v is None:
            return None
        return self.negate(v, ty) if op == "-" else self.complement(v, ty)

    def negate(self, v: str, ty: C.Type) -> str:
        s = self.types.shape(ty)
        assert isinstance(s, C.Prim)
        if s.name in C.FLOATS:
            return self.emit(C.FloatOp.FNEG, ty, (v,))
        zero = self.emit(C.Op.CONST, ty, ty=ty, lit="0")
        return self.emit(C.ArithOp.SUB, ty, (zero, v))

    def complement(self, v: str, ty: C.Type) -> str:
        """`!v`: a bool's negation, or an integer's bits flipped."""
        s = self.types.shape(ty)
        assert isinstance(s, C.Prim)
        if s.name == "bool":
            f = self.emit(C.Op.CONST, ty, ty=ty, lit="false")
            return self.emit(C.EqualityOp.EQ, ty, (v, f))
        if s.name.startswith("i"):
            ones = self.emit(C.Op.CONST, ty, ty=ty, lit="-1")
        elif s.name in C.POINTER_SIZED:
            # All ones at the target's width, `0 - 1`, which the C compiler folds.
            zero, one = self.emit(C.Op.CONST, ty, ty=ty, lit="0"), self.emit(C.Op.CONST, ty, ty=ty, lit="1")
            ones = self.emit(C.ArithOp.SUB, ty, (zero, one))
        else:
            ones = self.emit(C.Op.CONST, ty, ty=ty, lit=str((1 << C.WIDTHS[s.name]) - 1))
        return self.emit(C.BitsOp.BIT_XOR, ty, (v, ones))

    def expr_cast(self, expr: S.Cast) -> Optional[str]:
        v = self.expr(expr.value)
        if v is None:
            return None
        src, dst = self.vty[v], self.substitute_type(expr.ty)
        # A number to a number is a conversion by value, which needs no `unsafe`.
        numbers = C.INTEGERS | C.FLOATS
        if isinstance(src, C.Prim) and isinstance(dst, C.Prim) and src.name in numbers and dst.name in numbers:
            op = C.Op.INT_CAST if src.name in C.INTEGERS and dst.name in C.INTEGERS else C.Op.FLOAT_CAST
            return self.emit(op, dst, (v,), ty=dst)
        # Forgetting that a pointer is not null is safe.
        if isinstance(src, C.NonNull) and isinstance(dst, C.Ptr) and equal(src.inner, dst.inner):
            return self.emit(C.Op.TO_PTR, dst, (v,), ty=dst)
        # `emit` holds a cast to the core's rules for it (`memory_operation`); a package is opened or packed.
        if isinstance(src, C.Exists) or isinstance(dst, C.Exists):
            fail("a cast cannot consume or produce an outer existential package; use opening or packing", expr.pos)
        if not self.authorized(expr):
            fail("a safe `as` converts only between number types and from a NonNull to its pointer; any other cast reinterprets bits and needs unsafe", expr.pos)
        return self.emit(C.Op.CAST, dst, (v,), ty=dst, node=expr)

    def expr_unsafe_store(self, expr: S.UnsafeStore) -> Optional[str]:
        operands = self.operands([expr.pointer, expr.value])
        return None if operands is None else self.emit(C.Op.PTR_STORE, C.UNIT, operands, node=expr)

    def expr_field(self, expr: S.Field | S.Index) -> Optional[str]:
        path = self.place_path(expr)
        if path is not None:
            return self.emit(C.Op.LOAD, self.substitute_type(expr.ty), (path,))
        return self.project(expr)

    def project(self, expr: S.Field | S.Index) -> Optional[str]:
        """Read a field of a value that is not a place: take the value apart, once per step."""
        steps: list[str | int] = []
        base: S.Expr = expr
        while isinstance(base, (S.Field, S.Index)):
            steps.append(base.name if isinstance(base, S.Field) else base.index)
            base = base.value
        v = self.expr(base)
        if v is None:
            return None
        ty = self.vty[v]
        for step in reversed(steps):
            selected = self.field_index(ty, step)
            parts = self.destruct(v, ty)
            if any(not self.copy(t) for k, (_, t) in enumerate(parts) if k != selected):
                fail("a projection cannot discard a linear sibling; destructure the value explicitly", expr.pos)
            v, ty = parts[selected]
        return v

    def field_index(self, ty: C.Type, step: str | int) -> int:
        s = self.types.shape(ty)
        if isinstance(s, C.Struct):
            assert isinstance(step, str)
            return [n for n, _ in s.fields].index(step)
        assert isinstance(step, int)
        return step

    # ---- constructors
    def expr_foreach_lit(self, expr: S.ForeachLit) -> Optional[str]:
        """`construct` at the `foreach` type, whose shape orders the components."""
        ty = self.substitute_type(expr.ty)
        if expr.elems is not None:
            vals = self.operands(list(expr.elems))
            return None if vals is None else self.emit(C.Op.CONSTRUCT, ty, vals, ty=ty)
        assert expr.fields is not None
        shape = self.types.shape(ty)
        assert isinstance(shape, C.Struct)
        names = [n for n, _ in expr.fields]
        items = [value if value is not None else self.bindings[expr.field_ids[name]] for name, value in expr.fields]
        results = self.operands(items)
        if results is None:
            return None
        values = dict(zip(names, results))
        return self.emit(C.Op.CONSTRUCT, ty, [values[n] for n, _ in shape.fields], ty=ty)

    def expr_struct_lit(self, expr: S.StructLit) -> Optional[str]:
        ty = self.substitute_type(expr.ty)
        shape = self.types.shape(ty)
        assert isinstance(shape, C.Struct)
        names = [n for n, _ in expr.fields]
        items = [value if value is not None else self.bindings[expr.field_ids[name]] for name, value in expr.fields]
        if expr.spread:
            rest = self.bindings[expr.spread_id]
            assert rest.fields is not None
            for name, _ in shape.fields:
                if name not in names:
                    names.append(name)
                    items.append(self.bindings[rest.fields[name]])
        results = self.operands(items)
        if results is None:
            return None
        values = dict(zip(names, results))
        return self.emit(C.Op.CONSTRUCT, ty, [values[n] for n, _ in shape.fields], ty=ty)

    def variant(self, variant: str, ty: C.Type, args: Optional[tuple[S.Expr, ...]]) -> Optional[str]:
        enum = self.substitute_type(ty)
        shape = self.types.shape(enum)
        assert isinstance(shape, C.Enum)
        payload_ty = dict(shape.variants)[variant]
        payload: Optional[str]
        if not args:
            assert payload_ty == C.UNIT   # inference: a variant that carries a payload is called
            payload = self.emit(C.Op.CONSTRUCT, C.UNIT, (), ty=C.UNIT)
        elif len(args) == 1:
            payload = self.expr(args[0])
        else:
            vals = self.operands(list(args))
            payload = None if vals is None else self.emit(C.Op.CONSTRUCT, payload_ty, vals, ty=payload_ty)
        if payload is None:
            return None
        return self.emit(C.Op.CONSTRUCT_VARIANT, enum, (payload,), ty=enum, lit=variant)

    # ---- calls
    def expr_call(self, expr: S.Call) -> Optional[str]:
        call = expr.call
        assert call is not None
        match call:
            case VariantCall():
                return self.variant(call.variant, expr.ty, expr.args)
            case TupleCall():
                return self.call_tuple(expr)
            case TypedBuiltinCall():
                return self.emit(C.op_of(call.name), self.substitute_type(expr.ty), ty=self.substitute_type(call.target), node=expr)
            case BuiltinCall():
                return self.builtin(expr, call)
            case PointerCall():
                return self.pointer_method(expr, call)
            case FStringWrite():
                return self.call_fstring(expr, call)
        return self.call_function(expr, call)

    def call_tuple(self, expr: S.Call) -> Optional[str]:
        """A tuple struct's constructor, `S.(a, b)`."""
        vals = self.operands(list(expr.args))
        ty = self.substitute_type(expr.ty)
        return None if vals is None else self.emit(C.Op.CONSTRUCT, ty, vals, ty=ty)

    def call_fstring(self, expr: S.Call, call: FStringWrite) -> Optional[str]:
        """`out.writef(f"...")`: the f-string's pieces written to `out`, in its context."""
        out = self.expr(expr.args[1])
        if out is None:
            return None
        context = self.place_path(call.context)
        assert context is not None
        return self.fstring(call.string, out, context, self.substitute_type(call.context.ty))

    def call_function(self, expr: S.Call, call: FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall) -> Optional[str]:
        """A call of a function, a trait method or a function value: its operands, then its callee, then the
        call. The steps keep this order, which names the values they make."""
        items, lent_code, called = self.call_items(expr, call)
        operands = self.operands(items, lambda arg: self.operand(arg, expr))
        if operands is None:
            return None
        self.lent_once(called, operands, expr.pos)
        callee_value = self.callee_value(call, operands, lent_code)
        rty = self.substitute_type(expr.ty)
        target, targs, requires_unsafe = self.call_target(call, callee_value)
        if requires_unsafe and not self.authorized(expr):
            fail("calling an unsafe function needs unsafe", expr.pos)
        return self.emit_call(expr, call, operands, rty, target, targs)

    def call_items(self, expr: S.Call, call: FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall
                   ) -> tuple[list[S.Expr | str], Optional[Callable[[], str]], dict[str, str]]:
        """What a call passes, in order: a function value's callee, a lent closure's parts, the receiver,
        the arguments; with the lent closure's code, read just before the call, and the closures it lends."""
        items: list[S.Expr | str] = [expr.callee] if isinstance(call, (ValueCall, ClosureCall)) else []
        lent_code: Optional[Callable[[], str]] = None
        called: dict[str, str] = {}
        if isinstance(call, LentClosureCall):
            lent_code, called = self.lent_closure_items(expr, items)
        if isinstance(call, (FnCall, TraitCall)) and call.receiver is not None:
            items.append(self.receiver_item(expr, call.receiver))
        items.extend(expr.args)
        return items, lent_code, called

    def lent_closure_items(self, expr: S.Call, items: list[S.Expr | str]) -> tuple[Callable[[], str], dict[str, str]]:
        """The call passes the closure's Copy captures and lends its places; its code is read just before
        the call."""
        binding = self.lent_binding(expr.callee)
        if binding is None:
            fail("a lent closure is called where it lies", expr.pos)
        parts = self.lent_of(binding)
        for lent_path, _ in parts.mutable:
            self.unshared(lent_path, "lent @", expr.pos)
        items.extend((parts.env, *(p for p, _ in parts.shared), *(p for p, _ in parts.mutable)))
        return parts.code, parts.closures

    def receiver_item(self, expr: S.Call, receiver: Receiver) -> S.Expr | str:
        """A receiver: the place it lends, or its value."""
        if not receiver.lend:
            return receiver.value
        path = self.place_path(receiver.value)
        assert path is not None   # inference: a receiver lend lends a local or a field of one
        if receiver.lend == "&mut":
            self.unshared(path, "lent @", expr.pos)
        return path

    def callee_value(self, call: FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall, operands: list[str],
                     lent_code: Optional[Callable[[], str]]) -> Optional[str]:
        """The function value called, if the callee is one: the first operand, or a lent closure's code. A
        closure is {env, code}: the code takes the environment first, which goes before the operands."""
        callee_value = operands.pop(0) if isinstance(call, (ValueCall, ClosureCall)) else None
        if lent_code is not None:
            callee_value = lent_code()
        if isinstance(call, ClosureCall):
            assert callee_value is not None
            (env, _), (callee_value, _) = self.destruct(callee_value, self.vty[callee_value])
            operands.insert(0, env)
        return callee_value

    def call_target(self, call: FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall,
                    callee_value: Optional[str]) -> tuple[tuple[str, ...], tuple[C.Type, ...], bool]:
        """What the call instruction names, its type arguments, and whether the callee is unsafe."""
        match call:
            case TraitCall():
                unsafe = next(m.unsafe for m in self.lowering.sigs.traits[call.trait].methods if m.name == call.method)
                return (call.trait, call.method), call.targs, unsafe
            case FnCall():
                return (call.name,), call.targs, call.sig.unsafe
            case ValueCall() | ClosureCall() | LentClosureCall():
                assert callee_value is not None
                signature = self.vty[callee_value]
                assert isinstance(signature, C.Fn)
                self.callees[callee_value] = signature.shared
                return (callee_value,), (), signature.unsafe

    def emit_call(self, expr: S.Call, call: FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall,
                  operands: list[str], rty: C.Type, target: tuple[str, ...], targs: tuple[C.Type, ...]) -> Optional[str]:
        """The call instruction, with each lent closure expanded to its parts (`expand_lent`), and a call to a
        specialization where that names one. A call that never returns ends its block."""
        # A raw lend's explicit authorization discharges the core call instruction,
        # but must not authorize an independently unsafe callee in the surface.
        raw_lend = any(o.startswith("&*") for o in operands)
        special, special_targs, args = self.expand_lent(call if isinstance(call, (FnCall, TraitCall)) else None,
                                                        operands, expr.pos)
        if special is not None:
            target = (call.trait, special) if isinstance(call, TraitCall) else (special,)
            targs = special_targs
        result = self.emit(C.Op.TRAIT_CALL if isinstance(call, TraitCall) else C.Op.CALL, rty, (*target, *args),
                           tys=tuple(self.substitute_type(t) for t in targs), node=expr, unsafe=raw_lend)
        if isinstance(rty, C.Never):
            self.terminate(C.Unreachable(self.pos))
            return None
        return result

    def operand(self, arg: S.Expr | str, call: S.Call) -> Optional[str]:
        """A call argument: a value, a lent place's path, a raw pointer's target, or a temporary holding a
        value lent shared (`&e`)."""
        if isinstance(arg, str):
            return arg
        if isinstance(arg, S.Unary) and arg.op in S.LENDS and isinstance(arg.operand, S.Closure):
            return self.lent_closure(arg.operand, arg.op)
        if isinstance(arg, S.Unary) and arg.op in S.LENDS and isinstance(arg.operand, S.Path) \
                and (binding := self.lent_binding(arg.operand)) is not None:
            # A lent closure lent on: its parts.
            parts = self.lent_of(binding)
            if arg.op == "&mut":
                for lent_path, _ in parts.mutable:
                    self.unshared(lent_path, "lent @", arg.pos)
            marker = f"&@lent{len(self.lent_args)}"
            self.lent_args[marker] = parts
            return marker
        if isinstance(arg, S.Unary) and arg.temporary:
            v = self.expr(arg.operand)
            if v is None:
                return None
            place = self.temporary(self.vty[v])
            self.emit(C.Op.STORE, C.UNIT, (place, v), pos=arg.pos)
            return place
        node = arg
        explicit = isinstance(node, S.Unary) and node.op == "unsafe"
        if isinstance(node, S.Unary) and node.op == "unsafe":
            node = node.operand
        if isinstance(node, S.Unary) and node.op in S.LENDS:
            target = node.operand
            if isinstance(target, S.Unary) and target.op == "*":
                p = self.expr(target.operand)
                if p is not None and not (explicit or self.authorized(call)):
                    fail("lending a raw pointer's target needs unsafe", arg.pos)
                pointer = self.vty.get(p) if p is not None else None
                if isinstance(pointer, C.Ptr) and contains(self.types, pointer.inner, lambda t: isinstance(t, C.Never)):
                    fail("an unsafe lend of a pointer's target cannot lend a value that holds Never", arg.pos)
                if isinstance(pointer, C.Ptr):
                    self.raw_access(pointer.inner, arg.pos)
                return None if p is None else "&*" + p
            path = self.place_path(target)
            if path is not None:
                if node.op == "&mut":
                    self.unshared(path, "lent @", arg.pos)
                return path
        return self.expr(arg)  # `x.@m().n`: a value, whose call lends its receiver itself

    def lent_closure(self, expr: S.Closure, mode: str) -> str:
        """A closure lent to a call, as the arguments it is passed as (`LentParts`): a Copy capture the body
        only reads goes into its Copy captures, a value; any other capture is a place it lends in `mode`;
        and a lent closure captured brings its own parts. The argument stands for the parts until the call
        is emitted (`expand_lent`)."""
        ty = self.substitute_type(expr.ty)
        # A lent closure lives only for its call, so it may mention the brands open here; its code takes
        # them as brand parameters.
        self.check_closed(ty, self.open_brands)
        code = C.lent_code(ty)
        assert code is not None and isinstance(ty, C.Struct)
        values: list[tuple[str, C.Type]] = []
        shared: list[tuple[str, C.Type]] = []
        mutable: list[tuple[str, C.Type]] = []
        layout: list[tuple[str, int, int]] = []   # per capture: its kind, and how many places it brings each way
        closures: dict[str, str] = {}
        for capture in expr.captures:
            binding, place, cty = self.captured_at(capture)
            if binding.lent is not None:
                parts = self.lent_of(binding)
                closures |= parts.closures
                if mode == "&mut":
                    for path, _ in parts.mutable:
                        self.unshared(path, "lent @", expr.pos)
                values.extend(((parts.env, parts.env_ty), (parts.code(), parts.code_ty)))
                shared.extend(parts.shared)
                mutable.extend(parts.mutable)
                layout.append(("lent", len(parts.shared), len(parts.mutable)))
                continue
            if self.copy(cty) and capture.binder_id not in expr.changed:
                whole = not capture.path and capture.binder_id not in self.parts
                if whole:
                    values.append((self.read(binding), cty))
                else:
                    assert place is not None
                    values.append((self.emit(C.Op.LOAD, cty, (place,)), cty))
                layout.append(("value", 0, 0))
                continue
            assert place is not None
            if mode == "&mut":
                self.unshared(place, "lent @", expr.pos)
                mutable.append((place, cty))
                layout.append(("mutable", 0, 1))
            else:
                shared.append((place, cty))
                layout.append(("shared", 1, 0))
        env_ty = C.Tuple(tuple(t for _, t in values))
        env = self.emit(C.Op.CONSTRUCT, env_ty, tuple(v for v, _ in values), ty=env_ty, pos=expr.pos)
        code_ty = lent_code_type(code, env_ty, [t for _, t in shared], [t for _, t in mutable])
        name = ClosureLower(self, expr, ty, (env_ty, [t for _, t in shared], [t for _, t in mutable], layout, code_ty)).lower()
        tys = (*self.identity_args(), *(C.Skolem(b) for b in self.open_brands))
        marker = f"&@lent{len(self.lent_args)}"
        self.lent_args[marker] = LentParts(env, env_ty, shared, mutable,
                                           lambda: self.emit(C.Op.FN, code_ty, (name,), tys=tys), code_ty, closures)
        return marker

    def lent_once(self, called: dict[str, str], operands: Sequence[str], pos: Optional[Position]) -> None:
        """A lent closure is lent to a call once: called, lent on or captured by a closure lent to it. Lent twice,
        whatever its places overlap with depends on how many it has, which its callers decide, so it is
        rejected for any."""
        seen = dict(called)
        for operand in operands:
            parts = self.lent_args.get(operand)
            if parts is None:
                continue
            for slot, name in parts.closures.items():
                if slot in seen:
                    fail(f"{name} is lent to the same call twice, directly or by a closure that captures it; "
                         "lend it once", pos)
                seen[slot] = name

    def lent_binding(self, expr: S.Expr) -> Optional[Binding]:
        """The lent closure `expr` names, if it names one."""
        if isinstance(expr, S.Path) and expr.ref is not None and expr.ref[0] == "local":
            binding = self.bindings.get(expr.binder)
            if binding is not None and binding.lent is not None:
                return binding
        return None

    def lent_of(self, binding: Binding) -> LentParts:
        """A lent closure binding's parts: its Copy captures read now, its code when the call is emitted."""
        slots = binding.lent
        assert slots is not None
        env = self.read(Binding(binding.name, slots.env_ty, slot=slots.env))
        return LentParts(env, slots.env_ty, list(slots.shared), list(slots.mutable),
                         lambda: self.read(Binding(binding.name, slots.code_ty, slot=slots.code)), slots.code_ty,
                         {slots.env: binding.name})

    def expand_lent(self, call: Optional[FnCall | TraitCall], operands: list[str],
                    pos: Optional[Position]) -> tuple[Optional[str], tuple[C.Type, ...], list[str]]:
        """A call's operands with each lent closure's marker replaced by its parts; for a call of a function
        or a trait method that takes lent closures, the specialization it calls (`Lowering.specialize`,
        `Lowering.specialize_method`) and its type arguments."""
        if not any(o in self.lent_args for o in operands):
            return None, (), operands
        method: Optional[C.Method] = None
        if isinstance(call, TraitCall):
            method = next(m for m in self.lowering.sigs.traits[call.trait].methods if m.name == call.method)
        taker: Optional[Sig | C.Method] = call.sig if isinstance(call, FnCall) else method
        if taker is None or not lent_params(taker):
            fail("internal error: a lent closure passed to a callee that takes none", pos)
        args: list[str] = []
        lents: list[LentParts] = []
        for operand in operands:
            parts = self.lent_args.get(operand)
            if parts is None:
                args.append(operand)
                continue
            lents.append(parts)
            args.extend((parts.env, *(p for p, _ in parts.shared), *(p for p, _ in parts.mutable), parts.code()))
        key = tuple((len(p.shared), len(p.mutable)) for p in lents)
        targs: list[C.Type]
        if isinstance(call, TraitCall):
            assert method is not None
            name, envs = self.lowering.specialize_method(call.trait, method, key, self.chain, pos)
            # The trait's arguments, then the method's own parameters but its lent closures' environments.
            n = len(call.targs) - len(method.params)
            targs = [*call.targs[:n], *(t for p, t in zip(method.params, call.targs[n:]) if p.name not in envs)]
        else:
            assert call is not None
            name, envs = self.lowering.specialize(call.sig, key, self.chain, pos)
            targs = [call.sub[p.name] for p in call.sig.params if p.name not in envs]
        for parts in lents:
            targs.extend((parts.env_ty, *(t for _, t in parts.shared), *(t for _, t in parts.mutable)))
        return name, tuple(targs), args

    def builtin(self, expr: S.Call, call: BuiltinCall) -> Optional[str]:
        name = call.name
        rty = self.substitute_type(expr.ty)
        if name == "fresh":
            return self.emit(C.Op.FRESH, rty)
        if name == "static_brand":
            return self.emit(C.Op.STATIC_BRAND, rty, node=expr)
        if name in ("obligation", "ownership"):
            assert isinstance(rty, (C.Obligation, C.Ownership))
            return self.emit(C.op_of(name), rty, ty=rty.inner, node=expr)
        if name == "trap":
            self.emit(C.Op.TRAP, C.Never(), node=expr)
            self.terminate(C.Unreachable(self.pos))
            return None
        if name == "enum_variant":
            arg = expr.args[0]
            if isinstance(arg, S.Unary) and arg.op in S.LENDS:
                path = self.place_path(arg.operand)
                if path is None:
                    fail("enum_variant(&x) needs a local", expr.pos)
                return self.emit(C.Op.VARIANT_TAG, C.U32, (path,), ty=self.substitute_type(arg.ty))
            v = self.expr(arg)
            if v is None:
                return None
            tag = self.emit(C.Op.VARIANT_TAG, C.U32, (v,), ty=self.vty[v])
            return self.emit(C.Op.CONSTRUCT, rty, (v, tag), ty=rty)
        if name == "fence":
            return self.emit(C.AtomicOp.FENCE, C.UNIT,
                             lit=self.atomic_ordering("fence", expr.args), node=expr)
        operands = self.operands(list(expr.args))
        if operands is None:
            return None
        if name in C.BIT_COUNTS:
            return self.emit(C.op_of(name), C.U32, operands, node=expr)
        if name in C.FLOAT_OPS:
            return self.emit(C.op_of(name), rty, operands, node=expr)
        if name == "load_volatile":
            return self.emit(C.Op.PTR_LOAD_VOLATILE, rty, operands, node=expr)
        return self.emit(C.Op.PTR_STORE_VOLATILE, C.UNIT, operands, node=expr)

    def ordering(self, expr: S.Expr) -> str:
        if isinstance(expr, S.Path) and expr.ref is not None and expr.ref[0] == "variant" and expr.ref[2] in ORDERINGS:
            return ORDERINGS[expr.ref[2]]
        fail("a memory ordering is written as an Ordering variant", expr.pos)

    def pointer_method(self, expr: S.Call, call: PointerCall) -> Optional[str]:
        name = call.name
        params, _ = POINTER_OPS[name]
        values = [a for a, param in zip(expr.args, params) if param != "O"]
        order_args = [a for a, param in zip(expr.args, params) if param == "O"]
        kind = name.removeprefix("atomic_")
        orders = self.atomic_ordering(kind, order_args) if order_args else None
        operands = self.operands([call.receiver, *values])
        if operands is None:
            return None
        op = ("ptr_" + name if name in ("load", "store", "load_volatile", "store_volatile", "offset")
              else "ptr_atomic_" + kind)
        return self.emit(C.op_of(op), self.substitute_type(expr.ty), operands, lit=orders, node=expr)

    def atomic_ordering(self, kind: str, args: Sequence[S.Expr]) -> str:
        orders = [self.ordering(arg) for arg in args]
        order = orders[0]
        if kind == "compare_exchange":
            failure = orders[1]
            allowed = {"relaxed"}
            if order in {"acquire", "acq_rel", "seq_cst"}:
                allowed.add("acquire")
            if order == "seq_cst":
                allowed.add("seq_cst")
            if failure not in allowed:
                fail(f"compare_exchange failure ordering {failure} is invalid for success ordering {order}", args[1].pos)
        elif (kind == "load" and order in {"release", "acq_rel"} or
              kind == "store" and order in {"acquire", "acq_rel"} or
              kind == "fence" and order == "relaxed"):
            fail(f"atomic {kind} does not support ordering {order}", args[0].pos)
        return "/".join(orders)

    # ---- control flow
    def branch(self, cond: str, then_fn: Callable[[], Optional[str]], else_fn: Callable[[], Optional[str]], ty: C.Type,
               what: str) -> Optional[str]:
        a, b = self.new_block(), self.new_block()
        self.terminate(C.Jnz(operand_of(cond), self.edge(a), self.edge(b), self.pos))
        return self.arms([(a, then_fn), (b, else_fn)], ty, what)

    def expr_if(self, expr: S.If) -> Optional[str]:
        c = self.expr(expr.cond)
        if c is None:
            return None
        other_expr = expr.other
        other = (lambda: self.expr(other_expr)) if other_expr is not None else self.unit
        return self.branch(c, lambda: self.expr(expr.then), other, expr.ty, "if")

    def expr_return(self, expr: S.Return) -> Optional[str]:
        v = self.expr(expr.value) if expr.value is not None else self.unit()
        if self.cur is not None:
            assert v is not None
            self.terminate(C.Ret(operand_of(v), self.pos))
        return None

    def expr_break(self) -> Optional[str]:
        """Jumps to the innermost loop's exit, where the paths out of the loop meet."""
        loop = self.loops[-1]
        if loop.exit is None:
            inner, self.open_brands = self.open_brands, list(loop.brands)
            loop.exit = self.new_block(hint="after")
            self.open_brands = inner
        self.sites[loop.exit.label] = f"on some paths out of {loop.where}"
        if self.cur is not None:
            self.jump(loop.exit)
        return None

    def expr_continue(self) -> Optional[str]:
        """Jumps to the innermost loop's head, as the end of its body does."""
        if self.cur is not None:
            self.jump(self.loops[-1].head)
        return None

    def expr_while(self, expr: S.While) -> Optional[str]:
        head = self.new_block(hint="while")
        self.loop_sites(head)
        self.jump(head)
        self.start(head)
        c = self.expr(expr.cond)
        if c is None:
            return None
        body, exit_ = self.new_block(), self.new_block(hint="after")
        self.terminate(C.Jnz(operand_of(c), self.edge(body), self.edge(exit_), self.pos))
        self.start(body)
        self.loops.append(Loop(head, exit_, tuple(head.brands), f"the loop at {self.here()}"))
        self.expr(expr.body)
        self.loops.pop()
        if self.cur is not None:
            self.jump(head)
        self.start(exit_)
        return self.unit()

    def expr_for(self, expr: S.For) -> Optional[str]:
        assert isinstance(expr.iterator, S.Unary)
        path = self.place_path(expr.iterator.operand)
        assert path is not None   # inference: a for loop lends its iterator from a place
        if expr.iterator.op == "&mut":
            self.unshared(path, "lent @", expr.pos)
        call = expr.next_call
        iterator_ty, item = [self.substitute_type(a) for a in call.targs]
        option = self.substitute_type(expr.option)
        head = self.new_block(hint="for")
        self.loop_sites(head)
        self.jump(head)
        self.start(head)
        step = self.emit(C.Op.TRAIT_CALL, option, (call.trait, call.method, path), tys=(iterator_ty, item))
        item_ty = self.substitute_type(item)
        some = self.new_block([(self.fresh("item"), item_ty)], "some")
        none = self.new_block([(self.fresh("unit"), C.UNIT)], "none")
        self.terminate(C.Switch(operand_of(step), option, (C.Arm(OPTION_VARIANTS[0], self.edge(some)), C.Arm(OPTION_VARIANTS[1], self.edge(none))),
                                self.pos))
        self.start(some)
        loop = Loop(head, None, tuple(head.brands), f"the loop at {self.here()}")

        def body() -> None:
            self.declare(expr.binder, expr.name, item_ty, some.params[0][0])
            self.loops.append(loop)
            self.expr(expr.body)
            self.loops.pop()
        self.scoped(body)
        if self.cur is not None:
            self.jump(head)
        self.start(none)
        if loop.exit is not None:
            self.jump(loop.exit)
            self.start(loop.exit)
        return self.unit()

    def discard_pattern(self, ty: C.Type) -> None:
        if not self.copy(ty):
            fail("a pattern cannot discard a linear value", self.pos)

    def enum_switch(self, s: str, ty: C.Type, shape: C.Enum, covers: list[Cover], blocks: list[BlockB],
                    place: bool) -> None:
        """One core arm per variant. A value arm covering several variants, or none by name, gets one
        block per variant that takes the payload and jumps on; the coverage check discarded it."""
        payloads = dict(shape.variants)
        arms, hops = [], []
        for cover, block in zip(covers, blocks):
            for variant in cover:
                assert isinstance(variant, str)
                if place or block.params:
                    arms.append(C.Arm(variant, self.edge(block)))
                    continue
                hop = self.new_block([(self.fresh("pay"), payloads[variant])])
                arms.append(C.Arm(variant, self.edge(hop)))
                hops.append((hop, block))
        self.terminate(C.Switch(operand_of(s), ty, tuple(arms), self.pos))
        for hop, block in hops:
            self.start(hop)
            self.jump(block)

    def integer_tests(self, s: str, ty: C.Type, covers: list[Cover], blocks: list[BlockB]) -> None:
        """An integer match as comparisons in arm order: each range is tested, and a miss goes on to the
        next test; the wildcard arm takes what is left. The tests run in several blocks, so a scrutinee
        value is kept in a temporary place and loaded by each."""
        if not s.startswith("&"):
            root = self.temporary(ty)
            self.emit(C.Op.STORE, C.UNIT, (root, s))
            s = root

        def compare(op: C.Operation, bound: int) -> str:
            value = self.emit(C.Op.LOAD, ty, (s,))
            limit = self.emit(C.Op.CONST, ty, ty=ty, lit=str(bound))
            return self.emit(op, C.BOOL, (value, limit))

        for cover, block in zip(covers, blocks):
            if not cover:
                self.jump(block)
                return
            for item in cover:
                assert isinstance(item, tuple)
                lo, hi = item
                miss = self.new_block()
                if lo == hi:
                    self.terminate(C.Jnz(operand_of(compare(C.EqualityOp.EQ, lo)), self.edge(block), self.edge(miss), self.pos))
                else:
                    upper = self.new_block()
                    self.terminate(C.Jnz(operand_of(compare(C.OrderOp.GE, lo)), self.edge(upper), self.edge(miss), self.pos))
                    self.start(upper)
                    self.terminate(C.Jnz(operand_of(compare(C.OrderOp.LE, hi)), self.edge(block), self.edge(miss), self.pos))
                self.start(miss)

    def match_coverage(self, expr: S.Match, shape: C.Type, covers: list[Cover]) -> list[Cover]:
        """Check that the arms partition the scrutinee's values; returns each arm's cover with its wildcard
        resolved: an integer arm's ranges, or an enum arm's variants."""
        if isinstance(shape, C.Prim) and shape.name in C.INTEGERS:
            if not covers or covers[-1]:
                fail("an integer match must end with a wildcard", expr.pos)
            bits = C.LITERAL_BITS[shape.name]
            low, high = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if shape.name.startswith("i") else (0, (1 << bits) - 1)
            spans: list[tuple[int, int]] = []
            for cover in covers:   # a wildcard comes last: the parser
                for item in cover:
                    assert isinstance(item, tuple)
                    lo, hi = item
                    if not low <= lo <= hi <= high or any(lo <= h and l <= hi for l, h in spans):
                        fail("match ranges must fit the integer type and not overlap", expr.pos)
                    spans.append((lo, hi))
            return covers
        if not isinstance(shape, C.Enum):
            fail("a match requires an integer or enum scrutinee", expr.pos)
        variants = dict(shape.variants)
        seen: set[str] = set()
        resolved: list[Cover] = []
        for cover, source in zip(covers, expr.arms):   # a wildcard comes last: the parser
            names: Cover = [name for name in cover if isinstance(name, str)] or [n for n in variants if n not in seen]
            for name in names:
                assert isinstance(name, str)
                if name not in variants or name in seen:
                    fail("match variants must not repeat", expr.pos)
                seen.add(name)
            binds = len(source.cases) == 1 and source.cases[0].binders is not None
            if not expr.lent and not binds:
                for name in names:
                    assert isinstance(name, str)
                    self.discard_pattern(variants[name])
            resolved.append(names)
        missing = [name for name in variants if name not in seen]
        if missing:
            fail(f"a match must cover every enum variant; it misses {listed(missing)}", expr.pos)
        return resolved

    def expr_match(self, expr: S.Match) -> Optional[str]:
        if expr.lent:
            assert isinstance(expr.scrutinee, S.Unary)
            scrutinee = expr.scrutinee.operand
            place = self.place_path(scrutinee)
        else:
            scrutinee = expr.scrutinee
            place = None
        assert place is not None or not expr.lent   # inference: a match lends a place
        shared = expr.lent and isinstance(expr.scrutinee, S.Unary) and expr.scrutinee.op == "&"
        if place is not None and not shared:
            self.unshared(place, "lent @", expr.pos)
        s = place or self.expr(expr.scrutinee)
        if s is None:
            return None
        sty = self.substitute_type(scrutinee.ty)
        if isinstance(sty, C.Named) and sty.name in self.kinds:
            fail("a match requires an integer or enum scrutinee; an abstract type has no known matchable shape", expr.pos)
        shape = self.types.shape(sty)
        covers: list[Cover] = []
        blocks = []
        for arm in expr.arms:
            single = len(arm.cases) == 1 and arm.cases[0].kind == "variant"
            payload = [] if place or not single else [(self.fresh("pay"), self.substitute_type(arm.cases[0].ty))]
            blocks.append(self.new_block(payload))
            cover: Cover = []
            for case in arm.cases:
                if case.kind == "variant":
                    cover.append(case.label)
                elif case.kind == "value":
                    assert case.low is not None and case.high is not None
                    assert isinstance(case.low.value, int) and isinstance(case.high.value, int)
                    cover.append((case.low.value, case.high.value))
            covers.append(cover)
        covers = self.match_coverage(expr, shape, covers)
        if isinstance(shape, C.Enum):
            self.enum_switch(s, sty, shape, covers, blocks, bool(place))
        else:
            self.integer_tests(s, sty, covers, blocks)

        at = f"{expr.pos[0]}:{expr.pos[1]}" if expr.pos else self.here()

        def body(arm: S.Arm, block: BlockB) -> Optional[str]:
            case = arm.cases[0]
            if len(arm.cases) == 1 and case.kind == "variant" and case.binders is not None:
                self.bind_payload(case, place or block.params[0][0], lent=bool(place))
            if not shared:
                return self.scoped(lambda: self.expr(arm.body))
            # The arms of a `match &` only read the place it lends (`unshared`).
            assert place is not None
            self.shared_matches.append((place, at))
            try:
                return self.scoped(lambda: self.expr(arm.body))
            finally:
                self.shared_matches.pop()
        return self.arms([(block, partial(body, arm, block)) for arm, block in zip(expr.arms, blocks)],
                         expr.ty, "match")

    def bind_payload(self, case: S.Case, payload: str, lent: bool = False) -> None:
        """Bind the whole payload or its components, by value or by place alias."""
        ty = self.substitute_type(case.ty)
        assert case.binders is not None
        whole = len(case.binders) == 1
        types = (ty,) if whole else self.types.fields(ty)
        if lent:
            path = f"{payload}.{case.label}"
            sources = [path] if whole else [f"{path}.{k}" for k in range(len(types))]
        else:
            sources = [payload] if whole else [v for v, _ in self.destruct(payload, ty)]
        for bid, name, t, source in zip(case.binder_ids, case.binders, types, sources):
            if bid is None and not lent:
                self.discard_pattern(t)
            if bid is not None:
                if lent:
                    self.bindings[bid] = Binding(name, t, source)
                else:
                    self.declare(bid, name, t, source)

    def expr_try(self, expr: S.Try) -> Optional[str]:
        v = self.expr(expr.value)
        if v is None:
            return None
        enum_ty = self.vty[v]
        ok, err = RESULT_VARIANTS if expr.kind == "result" else OPTION_VARIANTS
        shape = self.types.shape(enum_ty)
        assert isinstance(shape, C.Enum)
        variants = dict(shape.variants)
        ok_block = self.new_block([(self.fresh("ok"), variants[ok])])
        err_block = self.new_block([(self.fresh("err"), variants[err])])
        self.terminate(C.Switch(operand_of(v), enum_ty, (C.Arm(ok, self.edge(ok_block)), C.Arm(err, self.edge(err_block))),
                                self.pos))
        self.start(err_block)
        ret = self.substitute_type(self.sig.ret)
        failure = self.emit(C.Op.CONSTRUCT_VARIANT, ret, (err_block.params[0][0],), ty=ret, lit=err)
        self.terminate(C.Ret(operand_of(failure), self.pos))
        self.start(ok_block)
        return ok_block.params[0][0]

    # ---- closures, foreach, f-strings
    def expr_closure(self, expr: S.Closure) -> Optional[str]:
        ty = self.substitute_type(expr.ty)
        self.check_closed(ty)
        assert isinstance(ty, C.Struct)
        env_ty, code_ty = ty.fields[0][1], ty.fields[1][1]
        vals = self.operands([self.bindings[c.binder_id] for c in expr.captures])
        if vals is None:
            return None
        env = self.emit(C.Op.CONSTRUCT, env_ty, vals, ty=env_ty)
        name = ClosureLower(self, expr, ty).lower()
        code = self.emit(C.Op.FN, code_ty, (name,), tys=self.identity_args())
        return self.emit(C.Op.CONSTRUCT, ty, (env, code), ty=ty)

    def expr_foreach(self, expr: S.Foreach) -> Optional[str]:
        ty = self.substitute_type(expr.ty)
        self.check_closed(ty)
        vals = self.operands([expr.source] + [self.bindings[c.binder_id] for c in expr.captures])
        if vals is None:
            return None
        assert isinstance(ty, C.Foreach)
        # A mapped value (the map form) holds its components.
        mapped = mapped_operand(self.vty[vals[0]])
        item = foreach_item(ty) if mapped is None else mapped_component(mapped, C.Named(ty.binder))
        name = MapperLower(self, expr, ty, item).lower()
        return self.emit(C.Op.FOREACH, ty, (vals[0], name, *vals[1:]), node=expr, ty=ty, tys=self.identity_args())

    def fstring(self, expr: S.FStr, writer: str, context: str, cty: C.Type) -> Optional[str]:
        """Write each segment into the writer `w`: literals, and `{x}` of type `Str['static]`,
        through `Write::write_static`, any other `{x}` through `Format::format`, which is lent the place
        `context`, of type `cty`, and the value: `{&x}`'s place, or a temporary holding a Copy value."""
        module, wty = self.module, self.vty[writer]
        writer_trait, fmt = self.lowering.lang_name("Write"), self.lowering.lang_name("Format")
        for index, part in enumerate(expr.parts):
            if isinstance(part, str):
                if part:
                    writer = self.emit(C.Op.TRAIT_CALL, wty, (writer_trait, "write_static", writer, self.string(part)), tys=(wty,))
                continue
            if index in expr.calls:
                # `f(&cx, w)`: the closure's Copy captures and its places, then the context and the writer.
                binding = self.lent_binding(part)
                assert binding is not None
                parts = self.lent_of(binding)
                for lent_path, _ in parts.mutable:
                    self.unshared(lent_path, "lent @", part.pos)
                code = parts.code()
                args = (parts.env, *(p for p, _ in parts.shared), *(p for p, _ in parts.mutable), context, writer)
                writer = self.emit(C.Op.CALL, wty, (code, *args), tys=())
                continue
            lend = isinstance(part, S.Unary) and part.op in S.LENDS
            operand = part.operand if isinstance(part, S.Unary) and lend else part
            if lend and index not in expr.static_parts:
                path = self.place_path(operand)
                assert path is not None   # inference: a lend in an f-string is of a place
                vty = self.substitute_type(operand.ty)
                writer = self.emit(C.Op.TRAIT_CALL, wty, (fmt, "format", context, path, writer), tys=(vty, wty, cty))
                continue
            values = self.operands([writer, operand])
            if values is None:
                return None
            writer, v = values
            if index in expr.static_parts:
                writer = self.emit(C.Op.TRAIT_CALL, wty, (writer_trait, "write_static", writer, v), tys=(wty,))
                continue
            if not lend and not self.copy(self.vty[v]):
                place = written_place(part)
                if place is None:
                    fail("a value in an f-string is formatted and dropped, and this one is linear; bind it to a let and lend that", part.pos)
                fail(f"{{{place}}} in an f-string drops a linear value; lend it with {{&{place}}}", part.pos)
            vty = self.vty[v]
            held = self.temporary(vty)
            self.emit(C.Op.STORE, C.UNIT, (held, v))
            writer = self.emit(C.Op.TRAIT_CALL, wty, (fmt, "format", context, held, writer), tys=(vty, wty, cty))
        return writer

    # ---- brands
    def expr_pack(self, expr: S.Pack) -> Optional[str]:
        v = self.expr(expr.value)
        if v is None:
            return None
        witnesses = tuple(self.substitute_type(w) for w in expr.witnesses)
        ty = self.substitute_type(expr.ty)
        return self.emit(C.Op.PACK, ty, (v,), ty=ty, tys=witnesses)

    # ---- statements
    def stmt(self, stmt: S.Statement) -> None:
        previous, self.pos = self.pos, stmt.pos
        try:
            self.lower_stmt(stmt)
        finally:
            self.pos = previous

    def lower_stmt(self, stmt: S.Statement) -> None:
        if isinstance(stmt, S.Let):
            return self.let(stmt)
        if isinstance(stmt, S.Const):
            assert stmt.folded[2] is not None
            self.declare(stmt.binder, stmt.name, stmt.folded[2], self.const(stmt.folded))
            return
        if isinstance(stmt, S.Assign):
            return self.assign(stmt)
        if isinstance(stmt, S.ExprStmt):
            value = self.expr(stmt.value)
            if value is not None and not self.copy(self.vty[value]):
                fail("cannot discard a linear expression result; bind or consume it", stmt.value.pos)
            return
        assert_never(stmt)

    def let(self, stmt: S.Let) -> None:
        v = self.expr(stmt.value)
        if v is None:
            return
        if stmt.brands:
            package = self.types.shape(self.vty[v])
            assert isinstance(package, C.Exists)
            actual = tuple(f"{b}#{self.fresh('')[1:]}" for b in stmt.opened_brands)
            payload = subst(package.body, {b: C.Skolem(a) for b, a in zip(package.binders, actual)})
            v = self.emit(C.Op.OPEN, payload, (v,), binders=actual)
            for b, a in zip(stmt.opened_brands, actual):
                self.brand_map[b] = C.Skolem(a)
            self.open_brands.extend(actual)
        self.pattern(stmt.pattern, v)

    def pattern(self, pattern: S.Pattern, value: str) -> None:
        match pattern:
            case S.PBind():
                self.declare(pattern.binder, pattern.name, pattern.ty, value)
            case S.PWild():
                self.discard_pattern(self.vty[value])
            case S.PTuple(elems=elems) | S.PArray(elems=elems):
                for sub, (c, _) in zip(elems, self.destruct(value, self.vty[value])):
                    self.pattern(sub, c)
            case S.PStruct(fields=pfields, rest=prest):
                comps = self.destruct(value, self.vty[value])
                shape = self.types.shape(self.vty[value])
                assert isinstance(shape, C.Struct)
                names = [n for n, _ in shape.fields]
                named = dict(pfields)
                rest: dict[str, BindingId] = {}
                for name, (c, t) in zip(names, comps):
                    if name in named:
                        self.pattern(named[name], c)
                    elif prest:
                        rest[name] = f"{pattern.rest_id}_{name}"
                        self.declare(rest[name], name, t, c)
                    else:
                        self.discard_pattern(t)
                if prest:
                    self.bindings[pattern.rest_id] = Binding(prest, C.UNIT, fields=rest)

    def assign(self, stmt: S.Assign) -> None:
        v = self.expr(stmt.value)
        if v is None:
            return
        t = stmt.target
        if isinstance(t, S.Path):
            self.write(self.bindings[t.binder], v)
            return
        path = self.place_path(t)
        if path is None:
            fail("assignment through a field needs a place", stmt.pos)
        self.emit(C.Op.STORE, C.UNIT, (path, v))


class Lifted[N: S.Closure | S.Foreach](FnLower[N]):
    """A function lifted out of another: a closure body or a foreach mapper."""

    def substitute_type(self, ty: C.Type) -> C.Type:
        # Signature checks miss type-only uses, e.g. sizeof[Brand['outer]]().
        # Locally opened brands are renamed by this body's own brand map.
        ty = super().substitute_type(ty)
        self.check_closed(ty, self.open_brands)
        return ty

    def lower(self) -> str:
        fun = self.run()
        self.lowering.program.funs[self.name] = fun
        return self.name



type LentLayout = tuple[C.Type, list[C.Type], list[C.Type], list[tuple[str, int, int]], C.Fn]


class ClosureLower(Lifted[S.Closure]):
    """A closure's body. A lent closure's code takes its Copy captures, one value, then the places it lends
    shared and `&mut`, one parameter apiece (`lent`: their types, and each capture's kind)."""

    def __init__[P: S.Fn | S.Closure | S.Foreach](self, parent: FnLower[P], expr: S.Closure, ty: C.Struct,
                                                  lent: Optional[LentLayout] = None) -> None:
        lowering, (env_ty, code_ty) = parent.lowering, (ty.fields[0][1], ty.fields[1][1])
        assert isinstance(code_ty, C.Fn)
        name = f"{parent.name}#closure{next(lowering.closures)}"
        if lent is not None:
            env_ty, shared, mutable, _, code_ty = lent
            k = len(shared) + len(mutable)
            pnames = ("env", *(f"s{i}" for i in range(len(shared))), *(f"m{i}" for i in range(len(mutable))),
                      *(n for _, n, _ in expr.params))
            # The brands open where it is lent are brand parameters of its code (`lent_closure`).
            params = (*parent.sig.params, *(C.Param(b, C.BRAND) for b in parent.open_brands))
            sig = Sig(name, None, params, parent.sig.premises, pnames, tuple(code_ty.params),
                      code_ty.places, code_ty.ret, False, parent.sig.module, code_ty.shared)
        else:
            places = frozenset(i + 1 for i, (lend, _, _) in enumerate(expr.params) if lend)
            shared_params = frozenset(i + 1 for i, (lend, _, _) in enumerate(expr.params) if lend == "&")
            sig = Sig(name, None, parent.sig.params, parent.sig.premises, ("env", *(n for _, n, _ in expr.params)),
                      tuple(code_ty.params), places, code_ty.ret, False, parent.sig.module, shared_params)
        super().__init__(lowering, sig, expr, name)
        self.pos = expr.pos   # until its body sets one: its parameters' types are where it is written
        self.excluded_brands = parent.excluded_brands
        if lent is not None:
            self.brand_map = dict(parent.brand_map)   # the brands in scope where it is lent
            self.lent_brands = parent.lent_brands | frozenset(parent.open_brands)
        else:
            self.lent_brands = parent.lent_brands
            self.excluded_brands = parent.excluded_brands | parent.lent_brands
        self.env_ty = env_ty
        self.lent = lent
        self.chain = parent.chain

    def run(self) -> C.Fun:
        e = self.node
        if self.lent is not None:
            env_ty, shared, mutable, layout, _ = self.lent
            k = len(shared) + len(mutable)
            # Each place is named for the capture it is, so that a message names it so (`place_name`).
            s_names: list[str] = []
            m_names: list[str] = []
            for capture, (kind, ns, nm) in zip(e.captures, layout):
                s_names.extend(f"&{capture.local}#s{len(s_names) + i}" for i in range(ns))
                m_names.extend(f"&{capture.local}#m{len(m_names) + i}" for i in range(nm))
            places = list(zip(s_names, shared)) + list(zip(m_names, mutable))
            self.start_entry([("%env", env_ty), *places])
            self.parameters(e.param_ids, offset=1 + k)
            assert isinstance(env_ty, C.Tuple)
            values = iter(self.destruct("%env", env_ty) if env_ty.elems else [])
            s = iter(places[:len(shared)])
            m = iter(places[len(shared):])
            for n, (capture, (kind, ns, nm)) in enumerate(zip(e.captures, layout)):
                # A capture at a field path binds a part of its binding (`Binding.parts`).
                bid: BindingId = capture.binder_id if not capture.path else f"{capture.binder_id}p{n}"
                if kind == "value":
                    value, ty = next(values)
                    self.declare(bid, capture.local, ty, value)
                elif kind == "shared":
                    path, ty = next(s)
                    self.bindings[bid] = Binding(capture.local, ty, path)
                elif kind == "mutable":
                    path, ty = next(m)
                    self.bindings[bid] = Binding(capture.local, ty, path)
                if capture.path and kind != "lent":
                    self.parts.setdefault(capture.binder_id, []).append((capture.path, self.bindings.pop(bid)))
                elif kind == "lent":
                    (env, env_t), (code, code_t) = next(values), next(values)
                    assert isinstance(code_t, C.Fn)
                    slots = LentSlots(f"lentenv:{capture.binder_id}", env_t, [next(s) for _ in range(ns)],
                                      [next(m) for _ in range(nm)], f"code:{capture.binder_id}", code_t)
                    self.definitions[self.current.label, slots.env] = env
                    self.definitions[self.current.label, slots.code] = code
                    self.bindings[capture.binder_id] = Binding(capture.name, env_t, lent=slots)
            return self.finish_body(e)
        self.start_entry([("%env", self.env_ty)])
        self.parameters(e.param_ids, offset=1)
        for capture, (value, ty) in zip(e.captures, self.destruct("%env", self.env_ty)):
            self.declare(capture.binder_id, capture.name, ty, value)
        return self.finish_body(e)


class SpecialLower(FnLower[S.Fn]):
    """A function that takes lent closures, specialized to how many places each one lends shared and
    `&mut` (`key`): each lent closure parameter is its Copy captures, a value of a type parameter of its
    own, then one place parameter per place it lends, each of a type parameter of its own, then its code."""

    def __init__(self, lowering: Lowering, sig: Sig, node: S.Fn, name: str, key: Key, chain: Chain,
                 chain_name: Optional[str] = None) -> None:
        spec = special_signature(sig, sig.pnames, key)
        self.expansion = spec.expansion
        special = Sig(name, sig.decl, spec.params, sig.premises, spec.pnames, spec.ptypes, spec.places,
                      sig.ret, sig.unsafe, sig.module, spec.shared)
        super().__init__(lowering, special, node, name)
        self.original = sig
        # A trait method's specializations are one per instance, but grow as one (`Lowering.specialize_method`).
        self.chain = (*chain, (chain_name or sig.name, key))

    def run(self) -> C.Fun:
        self.start_entry()
        sig = self.original
        for k, (name, ty, bid) in enumerate(zip(sig.pnames, sig.ptypes, self.node.param_ids)):
            if k in self.expansion:
                env_ty, s_tys, m_tys, code_ty = self.expansion[k]
                # `#` is in no name a program writes, so no parameter's `%a_NAME` is either.
                env, code = f"%a_{name}#env", f"%a_{name}#code"
                s = [(f"&{name}#l{i}", st) for i, st in enumerate(s_tys)]
                m = [(f"&{name}#m{i}", mt) for i, mt in enumerate(m_tys)]
                self.current.params.extend(((env, env_ty), *s, *m, (code, code_ty)))
                self.vty[env], self.vty[code] = env_ty, code_ty
                slots = LentSlots(f"lentenv:{bid}", env_ty, s, m, f"code:{bid}", code_ty)
                self.definitions[self.current.label, slots.env] = env
                self.definitions[self.current.label, slots.code] = code
                self.bindings[bid] = Binding(name, ty, lent=slots)
                continue
            source = ("&" if k in sig.places else "%a_") + name
            self.current.params.append((source, ty))
            if k in sig.places:
                self.bindings[bid] = Binding(name, ty, source)
            else:
                self.vty[source] = ty
                self.declare(bid, name, ty, source)
        return self.finish_body(self.node)


def special_envs(sig: Sig | C.Method) -> set[str]:
    """The implicit environment parameters of `sig`'s lent closure parameters, which its specializations
    replace."""
    envs = set()
    for k in lent_params(sig):
        ty = sig.ptypes[k]
        assert isinstance(ty, C.Struct)
        env = ty.fields[0][1]
        if not isinstance(env, C.Named) or env.args:
            fail("internal error: a lent closure parameter's environment is not a type parameter")
        envs.add(env.name)
    return envs


class MapperLower(Lifted[S.Foreach]):
    """The function a `foreach` applies to each component, `item`: the component, then the (Copy)
    captures."""

    def __init__[P: S.Fn | S.Closure | S.Foreach](self, parent: FnLower[P], expr: S.Foreach, ty: C.Foreach,
                                                  item: C.Type) -> None:
        lowering = parent.lowering
        name = f"{parent.name}#foreach{next(lowering.closures)}"
        captured = [parent.bindings[c.binder_id].ty for c in expr.captures]
        sig = Sig(name, None, (C.Param(ty.binder, C.ANY), *parent.sig.params), parent.sig.premises,
                  (expr.name, *(c.name for c in expr.captures)), (item, *captured), frozenset(), ty.body, False, parent.sig.module)
        super().__init__(lowering, sig, expr, name)
        self.pos = expr.pos   # until its body sets one: its parameters' types are where it is written
        self.lent_brands = parent.lent_brands
        self.excluded_brands = parent.excluded_brands | parent.lent_brands
        self.chain = parent.chain

    def run(self) -> C.Fun:
        e = self.node
        self.start_entry()
        self.parameters((e.name_id, *(c.binder_id for c in e.captures)),
                        sources=("%item", *(f"%a_{c.name}" for c in e.captures)))
        return self.finish_body(e)


def lower(resolver: Resolver, sigs: Signatures) -> LoweredProgram:
    """The core program for a resolved, signature-built package graph."""
    lowering = Lowering(resolver, sigs)
    program = lowering.run()
    # Every executable's entry has its wrapper, checked with the program; C's `main` enters the root package's.
    for index, package in enumerate(resolver.packages):
        decl = package.entry_decl
        if decl is None:
            continue
        entry = sigs.name(decl)
        assert decl.module is not None
        with resolver.located(decl.module, decl.node.pos):
            if entry not in program.funs:
                # one taking lent closures, lowered only as specializations
                raise LowerError(not_an_entry(entry), decl.node.pos)
            wrapper = entry_wrapper(program.funs[entry], lowering.types, program.instances)
        program.funs[wrapper.name] = wrapper
        if index == 0:
            program.entry = wrapper.name
    # Specialization terminates: the one check that reads across bodies (README, "The rule of each stage").
    check_mono_termination(program, resolver.file)
    return program
