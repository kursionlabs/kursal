"""The KURS assertion checker: every block is checked alone against its
declared contract, using only signatures of its successors and callees."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence, Set
from typing import Never as NoReturn, Optional
from dataclasses import dataclass, field
from .core import (ATOMIC_OPS, BIT_COUNTS, FLOAT_OPS, UNSAFE_OPS, BOOL, BRAND, COPY, FLOATS, INTEGERS, U32, UNIT, USIZE, Array, Brand, Gather, Shape, call_slots, Obligation, Ownership, Enum, Exists, Fn,
                   Foreach, Jmp, Jnz, Named, Never, NonNull, Prim, Ptr, Ret, Skolem, Struct, Switch, Tuple,
                   Unreachable, Type, Kind, Program, Fun, Instance, Param, Premise, Block, Instr, Terminator, Edge, ModuleId,
                   ancestor_in, method_renaming, overlap, prefix, root_of)
from .sexpr import Form, KursError, List, Position, Str
from .types import (Kinds, checked_only, contains, foreach_item, function_types, mapped_component, mapped_operand, pointer_cast_fits,
                    equal, fits, free_brands, fresh, subst)
from .termination import check_instance_termination
from .formation import Formation
from .layout import check_type_expansion
from .coherence import check_coherence
from .literals import valid_literal
from .unify import Candidates, match_head

ARITH = {"add", "sub", "mul", "div", "mod"}
ORDER = {"lt", "le", "gt", "ge"}
EQUALITY = {"eq", "ne"}
BITS = {"bit_and", "bit_or", "bit_xor", "shl", "shr"}
ORDERINGS = {"relaxed", "acquire", "release", "acq_rel", "seq_cst"}
CAS_FAILURE = {"relaxed": {"relaxed"}, "acquire": {"relaxed", "acquire"}, "release": {"relaxed"},
               "acq_rel": {"relaxed", "acquire"}, "seq_cst": {"relaxed", "acquire", "seq_cst"}}
ATOMIC_ARITY = {"load": 1, "store": 2, "swap": 2, "compare_exchange": 3,
                "fetch_add": 2, "fetch_sub": 2, "fetch_and": 2, "fetch_or": 2,
                "fetch_xor": 2, "fence": 0}
STATIC = "static"
# The module of a declaration that names none: inside no exposure scope, so it has no shape authority over
# restricted declarations.
NOWHERE = ModuleId(-1, ("<no module>",))
SEALED = {"Copy", "Exposed", "Sized"}     # compiler-reserved trait names: no user trait or instance


class CheckError(KursError):
    pass


def segments(path: str) -> list[str]:
    return path.split(".")


def join(parts: Sequence[str]) -> str:
    return ".".join(parts)


def canonical_tuple_index(segment: str, arity: int) -> Optional[int]:
    """Resolve a bounded decimal tuple component without parsing huge atoms."""
    if (arity == 0 or not segment.isascii() or not segment.isdecimal()
            or len(segment) > 1 and segment[0] == "0"):
        return None
    largest = str(arity - 1)
    if len(segment) > len(largest) or len(segment) == len(largest) and segment > largest:
        return None
    return int(segment)


@dataclass
class Places:
    """P = (Z, K, O): empty paths, known variants, opened views."""
    empty: set[str] = field(default_factory=set)
    known: dict[str, str] = field(default_factory=dict)
    opened: dict[str, tuple[str, ...]] = field(default_factory=dict)

    def copy(self) -> Places:
        return Places(set(self.empty), dict(self.known), dict(self.opened))

    def covered(self, path: str) -> bool:
        return ancestor_in(self.empty, path)

    def full(self, path: str) -> bool:
        return not any(overlap(z, path) for z in self.empty)

    def forget(self, path: str, keep_own_view: bool = True) -> None:
        self.known = {q: v for q, v in self.known.items() if not prefix(path, q)}
        self.opened = {q: b for q, b in self.opened.items() if not prefix(path, q) or (keep_own_view and q == path)}

    def forget_roots(self, roots: Set[str]) -> None:
        """Empties each of `roots`, none of which has a view opened at or below it, and forgets what is known
        below them: `empty` and `forget` for each, in one pass over the state."""
        self.empty = {p for p in self.empty if root_of(p) not in roots} | roots
        self.known = {q: v for q, v in self.known.items() if root_of(q) not in roots}

    def keep_opened(self, wanted: dict[str, tuple[str, ...]]) -> None:
        """Retain views only when all their opened ancestors are retained too."""
        self.opened = {p: b for p, b in wanted.items()
                       if all(q in wanted for q in self.opened if q != p and prefix(q, p))}


class Checker:
    def __init__(self, program: Program) -> None:
        check_type_expansion(program)
        self.formation = Formation(program)
        self.formation.declarations()
        check_coherence((Premise(inst.trait, inst.head), inst.params, inst.pos)
                        for instances in program.instances.values() for inst in instances)
        check_instance_termination((Premise(inst.trait, inst.head), inst.premises, None)
                                   for instances in program.instances.values() for inst in instances)
        self.program = program
        self.candidates = Candidates(program.instances)
        self.types = self.formation.types
        self.typed: dict[int, dict[tuple[str, str], Type]] = {}  # id(fun) -> {(block label, SSA name): type}, for the backend
        self.module: Optional[ModuleId] = None
        self.kinds: dict[str, Kind] = {}
        self.brands: set[str] = {STATIC}
        self.premises: tuple[Premise, ...] = ()
        self.formation.discharge = self.formation_holds
        self.formation.declarations()

    def formation_holds(self, premise: Premise, kinds: Kinds, premises: tuple[Premise, ...],
                        module: Optional[ModuleId]) -> bool:
        saved = self.kinds, self.premises, self.module, self.brands
        self.kinds, self.premises, self.module = dict(kinds), premises, module
        self.brands = {n for n, k in kinds.items() if k == BRAND}
        try:
            return self.holds(premise.trait, premise.args)
        finally:
            self.kinds, self.premises, self.module, self.brands = saved


    def fail(self, message: str, pos: Optional[Position] = None) -> NoReturn:
        raise CheckError(f"{self.where}: {message}", pos)

    # ---------------------------------------------------------- program --

    def check(self) -> None:
        for ext in self.program.externs.values():
            self.where = f"extern {ext.name}"
            self.foreign_signature(ext.ptypes, ext.ret)
        for trait in self.program.traits.values():
            self.where = f"trait {trait.name}"
            if trait.name in SEALED:
                self.fail("trait_name_is_reserved")
            if len({m.name for m in trait.methods}) != len(trait.methods):
                self.fail("duplicate_trait_method")
        for fun in self.program.funs.values():
            self.check_fun(fun)
        for instances in self.program.instances.values():
            for inst in instances:
                self.check_instance(inst)
        for data in self.program.datas.values():
            self.where = data.name
            self.module = data.module or NOWHERE
            # A data item's static object is never written, and a load through a pointer to it must
            # leave it as it is: a move out of a linear value would change it. So its type is Copy.
            if not self.types.is_copy(data.ty):
                self.fail("data_type_not_copy")
            self.check_data(data.ty, data.init)
        for const in self.program.consts.values():
            self.where = f"const {const.name}"
            if const.ty.name not in INTEGERS and const.ty != BOOL:
                self.fail("const_scalar_type")
            self.scalar_literal(const.ty, const.lit)

    def check_instance(self, inst: Instance) -> None:
        trait = self.program.traits.get(inst.trait)
        self.where = f"instance {inst.trait}"
        if inst.trait in SEALED:
            self.fail("trait_name_is_reserved")
        if trait is None or len(trait.params) != len(inst.head):
            self.fail("instance_unknown_trait_wrong")
        head = dict(zip(trait.params, inst.head))
        by_name = {m.name: m for m in inst.methods}
        if len(by_name) != len(inst.methods):
            self.fail("duplicate_instance_method")
        if set(by_name) - {sig.name for sig in trait.methods}:
            self.fail("instance_method_not_in_trait")
        for sig in trait.methods:
            fun = by_name.get(sig.name)
            if fun is None:
                self.fail("instance_lacks_method")
            # The method's own parameters are the trait method's, in order and kind; it has no premises.
            renaming = method_renaming(sig, fun.params)
            if renaming is None or fun.premises:
                self.fail("instance_method_has_own_quantifier")
            at = head | renaming
            want = Fn(tuple(subst(t, at) for t in sig.ptypes), subst(sig.ret, at), places=sig.places,
                      shared=sig.shared)
            got = Fn(fun.ptypes, fun.ret, places=fun.places, shared=fun.shared)
            if not equal(got, want) or (fun.unsafe and not sig.unsafe):
                self.fail("method_does_match_trait")
            self.check_fun(fun, inst.params, inst.premises)

    def check_data(self, ty: Type, form: Form) -> None:
        s = self.types.shape(ty, self.module)
        if isinstance(s, Prim):
            if isinstance(form, (List, Str)):
                self.fail("data_scalar_requires_atom")
            self.scalar_literal(s, str(form))
            return
        if not isinstance(s, (Tuple, Struct, Array)):
            self.fail("data_initializer_type")
        if not isinstance(form, List):
            self.fail("data_product_requires_list")
        if isinstance(s, Array):
            count = 0
            for part in form:
                if s.elem == Prim("u8") and isinstance(part, Str):
                    count += len(part.encode())
                else:
                    self.check_data(s.elem, part)
                    count += 1
            if count != s.length:
                self.fail("data_initializer_wrong_number")
            return
        parts = self.types.fields(ty, self.module)
        if len(form) != len(parts):
            self.fail("data_initializer_wrong_number")
        for component, part in zip(parts, form):
            self.check_data(component, part)

    # --------------------------------------------------------- function --

    def check_fun(self, fun: Fun, outer_params: tuple[Param, ...] = (),
                  outer_premises: tuple[Premise, ...] = ()) -> None:
        self.formation.function(fun, outer_params, outer_premises)
        self.fun = fun
        self.where = fun.name
        self.params = outer_params + fun.params
        self.kinds = {p.name: p.kind for p in self.params}
        self.premises = outer_premises + fun.premises
        self.module = fun.module or NOWHERE
        self.blocks = {b.label: b for b in fun.blocks}
        self.record = self.typed.setdefault(id(fun), {})
        if len(self.blocks) != len(fun.blocks):
            self.fail("duplicate_block_label")
        entry = fun.blocks[0]
        if len(entry.params) != len(fun.ptypes) or entry.brands:
            self.fail("entry_parameters_disagree_signature")
        self.roots = dict(fun.locals)
        if len(self.roots) != len(fun.locals):
            self.fail("duplicate_place_root")
        for (name, ty), declared in zip(entry.params, fun.ptypes):
            if not equal(ty, declared):
                self.fail("entry_parameter_disagrees_signature")
            if name.startswith("&"):
                if name in self.roots:
                    self.fail("duplicate_place_root")
                self.roots[name] = ty
        self.param_roots = {n for n, _ in entry.params if n.startswith("&")}
        self.shared_roots = {entry.params[i][0] for i in fun.shared}
        for block in fun.blocks:
            self.check_block(block, block is entry)

    def check_block(self, block: Block, is_entry: bool) -> None:
        self.formation.pos = block.pos
        self.where = f"{self.fun.name}/{block.label}"
        self.label = block.label
        self.brands = {p.name for p in self.params if p.kind == BRAND} | set(block.brands) | {STATIC}
        self.env: dict[str, Type] = {}
        self.used: set[str] = set()
        for name, ty in block.params:
            if name.startswith("&"):
                if not is_entry:
                    self.fail("only_entry_declares_place")
                continue
            self.bind(name, ty)
        if is_entry:
            if block.opened:
                self.fail("entry_cannot_assume_opened_views")
            self.places = Places(empty={n for n, _ in self.fun.locals})
        else:
            if any(root_of(path) in self.shared_roots for path in block.empty):
                self.fail("shared_place_emptied")
            self.places = Places(empty=set(block.empty), known=dict(block.known))
            if len(dict(block.opened)) != len(block.opened):
                self.fail("duplicate_opened_view")
            for path, brands in sorted(block.opened):
                ty = self.path_type(path)
                if not isinstance(ty, Exists) or len(ty.binders) != len(brands) or len(set(brands)) != len(brands):
                    self.fail("opened_contract_requires_package_brands")
                if not set(brands) <= set(block.brands):
                    self.fail("opened_contract_requires_block_brands")
                if any(set(brands) & set(other) for other in self.places.opened.values()):
                    self.fail("opened_contract_brand_names_one_view")
                self.places.opened[path] = brands
            for path in block.empty:
                self.path_type(path)
            for path, variant in block.known:
                shape = self.types.shape(self.path_type(path), self.module)
                if not isinstance(shape, Enum) or variant not in dict(shape.variants):
                    self.fail("known_contract_names_a_variant")
        last = None
        for instr in block.instrs:
            self.check_instr(instr)
            last = instr
        self.check_term(block.term, last)

    # ------------------------------------------------------- SSA values --

    def bind(self, name: str, ty: Type) -> None:
        self.formation.fits(ty, "any", {**self.kinds, **{b: BRAND for b in self.brands}})
        if name in self.env:
            self.fail("defined_twice")
        self.env[name] = ty
        self.record[self.label, name] = ty

    def use(self, name: str) -> Type:
        ty = self.peek(name)
        self.used.add(name)
        return ty

    def peek(self, name: str) -> Type:
        if name not in self.env:
            self.fail("defined")
        if name in self.used:
            self.fail("was_already_consumed")
        return self.env[name]

    def copy_type(self, ty: Type) -> bool:
        return self.types.is_copy(ty, self.kinds)

    def accounted(self, used: Set[str]) -> None:
        for name, ty in self.env.items():
            if name not in used and not self.copy_type(ty):
                self.fail("linear_value_never_consumed")

    # ------------------------------------------------------------ places --

    def path_type(self, path: str) -> Type:
        return self.view(path, self.storage_type(path))

    def storage_type(self, path: str) -> Type:
        """The final slot's stored type, applying views only to its ancestors."""
        parts = segments(path)
        if parts[0] not in self.roots:
            self.fail("place_function")
        ty, sofar = self.roots[parts[0]], parts[0]
        for seg in parts[1:]:
            ty = self.view(sofar, ty)
            match self.types.shape(ty, self.module):
                case Enum(variants=variants):
                    if self.places.known.get(sofar) != seg:
                        self.fail("known")
                    component = dict(variants).get(seg)
                case Tuple(elems=elems):
                    index = canonical_tuple_index(seg, len(elems))
                    component = elems[index] if index is not None else None
                case Struct(fields=fields):
                    component = dict(fields).get(seg)
                case _:
                    component = None
            if component is None:
                self.fail("names_component")
            sofar = f"{sofar}.{seg}"
            ty = component
        return ty

    def view(self, path: str, ty: Type) -> Type:
        brands = self.places.opened.get(path)
        if brands is None:
            return ty
        if not isinstance(ty, Exists):
            self.fail("opened_view_requires_existential")
        return subst(ty.body, {b: Skolem(c) for b, c in zip(ty.binders, brands)})

    def no_linear(self, path: str, ty: Type) -> bool:
        """Whether p may be discarded; ty is its stored type, before its own view."""
        if self.copy_type(ty) or self.places.covered(path):
            return True
        if path in self.places.opened:
            return self.no_linear_parts(path, self.view(path, ty))
        return self.no_linear_parts(path, ty)

    def no_linear_parts(self, path: str, ty: Type) -> bool:
        if self.copy_type(ty):
            return True
        decomposed = any(prefix(path, z) and z != path for z in self.places.empty)
        if not decomposed and path not in self.places.known:
            # A full non-Copy value cannot be discarded, irrespective of shape.
            # In particular, abstract parameters have no nominal body to unfold.
            return False
        match self.types.shape(ty, self.module):
            case Enum(variants=variants) if path in self.places.known:
                variant = self.places.known[path]
                return self.no_linear(f"{path}.{variant}", dict(variants)[variant])
            case Struct(fields=rows) if decomposed:
                pass
            case Tuple(elems=elems) if decomposed:
                rows = tuple((str(i), e) for i, e in enumerate(elems))
            case _:
                return False
        return all(self.no_linear(f"{path}.{n}", f) for n, f in rows)

    def nested_view_closed(self, path: str) -> None:
        """A view opened strictly inside `path` is closed (packed) before `path` is loaded or lent."""
        if any(prefix(path, q) and q != path for q in self.places.opened):
            self.fail("nested_view_open")

    def load(self, path: str) -> Type:
        ty = self.path_type(path)
        if not self.places.full(path):
            self.fail("full")
        self.nested_view_closed(path)
        if not self.copy_type(ty):
            if root_of(path) in self.shared_roots:
                self.fail("shared_place_moved")
            self.places.empty.add(path)
            self.places.forget(path)
        return ty

    def store(self, path: str, ty: Type) -> None:
        if root_of(path) in self.shared_roots:
            self.fail("shared_place_written")
        want = self.path_type(path)
        if not fits(ty, want):
            self.fail("storing_into")
        if any(prefix(z, path) and z != path for z in self.places.empty):
            self.fail("empty_ancestor_store_whole")
        # What the store overwrites holds no linear contents: a Copy value, or a place whose linear parts
        # were moved out (dropping that empty linear place is its destruct in the value-only translation).
        if not self.no_linear(path, self.storage_type(path)):
            self.fail("storing_into_discard_linear")
        self.places.empty = {z for z in self.places.empty if not prefix(path, z)}
        self.places.forget(path)

    def lend(self, lent: Sequence[tuple[str, bool]]) -> None:
        """Lends one call makes, each a path and whether it is lent shared. A path lent exclusively, or
        lent shared at a linear type, is lent whole and given back: any number of whole roots and paths
        below them, all disjoint. A path lent shared at a Copy type is read, not given back: it may
        overlap other such paths, and no other."""
        reads = [p for p, shared in lent if shared and self.copy_type(self.path_type(p))]
        whole = [(p, shared) for p, shared in lent if not (shared and p in reads)]
        for p, shared in lent:
            if not shared and root_of(p) in self.shared_roots:
                self.fail("shared_place_lent_mut")
            if not self.places.full(p):
                self.fail("lent_place_full")
            self.nested_view_closed(p)
        for i, (p, shared) in enumerate(whole):
            for q, other in whole[i + 1:]:
                if overlap(p, q):
                    self.fail("shared_linear_overlap" if shared and other else "lent_places_overlap")
            if any(overlap(p, q) for q in reads):
                self.fail("lent_places_overlap")

    def common_parent(self, paths: Sequence[str]) -> str:
        parts = [segments(p) for p in paths]
        common = 0
        while all(len(s) > common + 1 for s in parts) and len({s[common] for s in parts}) == 1:
            common += 1
        return join(parts[0][:common])

    def product_branches(self, paths: Sequence[str]) -> bool:
        """The paths part at a struct or tuple, and reach it through structs and tuples only, past no
        known variant or opened view."""
        parts = [segments(p) for p in paths]
        common = 0
        while all(len(s) > common + 1 for s in parts) and len({s[common] for s in parts}) == 1:
            common += 1
        if len({s[common] for s in parts}) == 1:
            return False
        for s in parts:
            for depth in range(1, len(s)):
                step = join(s[:depth])
                if step in self.places.known or step in self.places.opened or \
                        not isinstance(self.types.shape(self.path_type(step), self.module), (Struct, Tuple)):
                    return False
        return True

    def after_call(self, lent: Iterable[tuple[str, bool]]) -> None:
        """A place lent whole and given back (exclusively, or shared at a linear type) comes back as a new
        value: what was known below it is forgotten. A path lent shared at a Copy type was only read."""
        for p, shared in lent:
            if not (shared and self.copy_type(self.path_type(p))):
                self.places.forget(p)

    # ---------------------------------------------------------- premises --

    def holds(self, trait: str, args: tuple[Type, ...]) -> bool:
        """A premise is discharged by an assumption, or by an instance whose
        head matches and whose own premises hold."""
        if trait == "Exposed":
            return len(args) == 1 and self.types.exposure_available(args[0], self.module, self.kinds, self.premises)
        if trait == "Sized":
            return len(args) == 1 and self.types.sized_available(args[0], self.premises)
        for p in self.premises:
            if p.trait == trait and len(p.args) == len(args) and all(equal(a, b) for a, b in zip(p.args, args)):
                return True
        return self.find_instance(trait, args) is not None

    def matching_instance(self, trait: str, args: tuple[Type, ...]) -> Optional[tuple[Instance, dict[str, Type]]]:
        """Select the unique coherent head whose Copy parameters match Copy types; this does not authorize
        its use. Coherence lets a head with a Copy parameter overlap a linear type's head, which then
        matches alone."""
        for inst in self.candidates(trait, args):
            sub = match_head(inst.params, inst.head, args, require_extractable=True)
            if sub is not None and all(p.kind != COPY or self.copy_type(sub[p.name]) for p in inst.params):
                return inst, sub
        return None

    def find_instance(self, trait: str, args: tuple[Type, ...]) -> Optional[tuple[Instance, dict[str, Type]]]:
        found = self.matching_instance(trait, args)
        if found is None:
            return None
        inst, sub = found
        # A matched type can have been formed under a function type's own
        # premises. Those assumptions do not escape into this instance call.
        saved = self.formation.premises, self.formation.module
        self.formation.premises, self.formation.module = self.premises, self.module
        try:
            scope: dict[str, Kind] = {**self.kinds, **{b: BRAND for b in self.brands}}
            self.formation.arguments(inst.params, tuple(sub[p.name] for p in inst.params), scope)
        finally:
            self.formation.premises, self.formation.module = saved
        return found if all(self.holds(p.trait, tuple(subst(a, sub) for a in p.args))
                            for p in inst.premises) else None

    # -------------------------------------------------------- signatures --

    def instantiate(self, params: Sequence[Param], premises: Sequence[Premise],
                    tys: tuple[Type, ...]) -> dict[str, Type]:
        if len(tys) != len(params):
            self.fail("takes_type_arguments_got")
        sub = {}
        for p, t in zip(params, tys):
            if p.kind == BRAND:
                if not isinstance(t, Skolem) or t.label not in self.brands:
                    self.fail("brand_argument_scope")
            elif p.kind == COPY and not self.copy_type(t):
                self.fail("copy")
            sub[p.name] = t
        for premise in premises:
            args = tuple(subst(a, sub) for a in premise.args)
            if not self.holds(premise.trait, args):
                self.fail("unsatisfied_premise")
        return sub

    def signature(self, instr: Instr) -> tuple[list[Type], Type, bool, frozenset[int], frozenset[int]]:
        """(param types, result, unsafe, place indices, shared place indices) of a call's callee."""
        callee, tys = instr.args[0], instr.tys
        if callee.startswith("%"):
            ty = self.use(callee)
            if not isinstance(ty, Fn):
                self.fail("function_value")
            if tys:
                self.fail("takes_type_arguments_got")
            return list(ty.params), ty.ret, ty.unsafe, ty.places, ty.shared
        if callee in self.program.externs:
            ext = self.program.externs[callee]
            return list(ext.ptypes), ext.ret, True, frozenset(), frozenset()
        fun = self.program.funs.get(callee)
        if fun is None:
            self.fail("unknown_function")
        sub = self.instantiate(fun.params, fun.premises, tys)
        return [subst(t, sub) for t in fun.ptypes], subst(fun.ret, sub), fun.unsafe, fun.places, fun.shared

    def arguments(self, ptypes: Sequence[Type], args: tuple[str, ...], places: frozenset[int],
                  shared: frozenset[int], gathers: Sequence[Gather] = (), fixed: int = 0) -> list[tuple[str, bool]]:
        """Checks a call's arguments against its callee's parameters; the places it lends, each with
        whether it is lent shared. A lend takes its mode from the parameter. `args` are the call's
        arguments after its `fixed` leading ones, which `gathers` count."""
        slots = call_slots(("",) * fixed + tuple(args), gathers, fixed)
        if len(ptypes) != len(slots):
            self.fail("expected_arguments_got")
        lent: list[tuple[str, bool]] = []
        for k, (want, (gather, parts)) in enumerate(zip(ptypes, slots)):
            if gather is not None:
                if k not in places:
                    self.fail("argument_mode")
                if not equal(gather.ty, want):
                    self.fail("lent_place_type_expected")
                self.gather_parts(gather.ty, gather.shape, iter(parts), k in shared, lent)
                continue
            arg = parts[0]
            if (k in places) != arg.startswith("&"):
                self.fail("argument_mode")
            if arg.startswith("&*"):
                self.authorize(self.instr, True)
                ty = self.use(arg[2:])
                if not isinstance(ty, Ptr) or not equal(ty.inner, want):
                    self.fail("raw_target_lend_wrong")
                if contains(self.types, want, lambda t: isinstance(t, Never)):
                    self.fail("unsafe_read_cannot_produce_never")
                self.raw_access(want)
            elif arg.startswith("&"):
                if not equal(self.path_type(arg), want):
                    self.fail("lent_place_type_expected")
                lent.append((arg, k in shared))
            else:
                got = self.use(arg)
                if not fits(got, want):
                    self.fail("argument_expected")
        self.lend(lent)
        return lent

    def gather_parts(self, ty: Type, shape: Shape, parts: Iterator[str], shared: bool,
                     lent: list[tuple[str, bool]]) -> None:
        """The parts of a gather of structural type `ty`: each place is lent in the gather's mode, as if
        alone, and given back after the call; each value goes into the gather and must be Copy, since
        nothing gives it back."""
        if not isinstance(ty, (Struct, Tuple)):
            self.fail("gather_type_structural")
        components = [t for _, t in ty.fields] if isinstance(ty, Struct) else list(ty.elems)
        if len(components) != len(shape):
            self.fail("gather_parts_count")
        for want, sub in zip(components, shape):
            if sub is not None:
                self.gather_parts(want, sub, parts, shared, lent)
                continue
            part = next(parts)
            if part.startswith("&*"):
                self.fail("gather_raw_target")
            if part.startswith("&"):
                if not equal(self.path_type(part), want):
                    self.fail("lent_place_type_expected")
                lent.append((part, shared))
            else:
                if not fits(self.use(part), want):
                    self.fail("argument_expected")
                if not self.copy_type(want):
                    self.fail("gather_value_not_copy")

    def authorize(self, instr: Instr, unsafe: bool) -> None:
        if unsafe and not instr.unsafe:
            self.fail("unsafe_authorization")

    # ------------------------------------------------------ instructions --

    def check_instr(self, instr: Instr) -> None:
        self.formation.pos = instr.pos
        op = instr.op
        self.instr = instr
        if op in UNSAFE_OPS:
            self.authorize(instr, True)
        count = OPERAND_COUNTS.get(op)
        if count is not None and len(instr.args) != count:
            self.fail(("takes_no_operands", "takes_one_operand", "takes_two_operands")[count])
        result = OPERATIONS.get(op)
        if result is not None:
            out = result(self, instr)
        elif op in ARITH | ORDER | EQUALITY | BITS:
            out = self.primitive(instr)
        elif op in ATOMIC_OPS:
            out = self.atomic(instr)
        else:
            self.fail("unknown_instruction")
        outs = out if isinstance(out, list) else [out]
        if len(outs) != len(instr.lhs):
            self.fail("produces_results_named")
        for name, ty in zip(instr.lhs, outs):
            self.bind(name, ty)

    def op_const(self, instr: Instr) -> Type:
        t, lit = instr.ty, instr.lit
        if lit is None:
            self.fail("const_requires_literal")
        if not isinstance(t, Prim):
            self.fail("const_scalar_type")
        self.scalar_literal(t, lit)
        return t

    def scalar_literal(self, t: Prim, lit: str) -> None:
        if not valid_literal(t, lit):
            self.fail("invalid")

    def op_copy(self, instr: Instr) -> Type:
        t = self.peek(instr.args[0])
        if not self.copy_type(t):
            self.fail("copy_linear")
        return t

    def op_construct(self, instr: Instr) -> Type:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        s = self.types.shape(instr.ty, self.module)
        if isinstance(s, Array):
            n = len(instr.args)
            if not (n == s.length or 0 < n < s.length and self.copy_type(s.elem)):
                self.fail("array_construct_element_copy")
            want = (s.elem,) * n
        else:
            want = self.types.fields(instr.ty, self.module)
            if len(want) != len(instr.args):
                self.fail("components_given")
        for arg, w in zip(instr.args, want):
            got = self.use(arg)
            if not fits(got, w):
                self.fail("component_expected")
        return instr.ty

    def op_destruct(self, instr: Instr) -> list[Type]:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        arg = instr.args[0]
        if arg.startswith("&"):
            got = self.load(arg)
        else:
            got = self.use(arg)
        if isinstance(got, Ptr):
            if not equal(got, instr.ty):
                self.fail("destruct")
            return [Ptr(f) for f in self.types.fields(got.inner, self.module)]
        if not equal(got, instr.ty):
            self.fail("destruct")
        return list(self.types.fields(instr.ty, self.module))

    def op_construct_variant(self, instr: Instr) -> Type:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        variants = dict(self.types.variants(instr.ty, self.module))
        if instr.lit is None or instr.lit not in variants:
            self.fail("variant")
        got = self.use(instr.args[0])
        if not fits(got, variants[instr.lit]):
            self.fail("payload_expected")
        return instr.ty

    def op_variant_tag(self, instr: Instr) -> Type:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        arg = instr.args[0]
        if arg.startswith("&"):
            if not self.places.full(arg):
                self.fail("readable_tag")
            got = self.path_type(arg)
        else:
            got = self.peek(arg)
        if not equal(got, instr.ty):
            self.fail("variant_tag")
        self.types.variants(instr.ty, self.module)
        return U32

    def op_int_cast(self, instr: Instr) -> Type:
        got, ty = self.use(instr.args[0]), instr.ty
        if not (isinstance(got, Prim) and got.name in INTEGERS and isinstance(ty, Prim) and ty.name in INTEGERS):
            self.fail("int_cast_converts_between")
        return ty

    def op_float_cast(self, instr: Instr) -> Type:
        """A conversion by value between two number types, at least one of them a float: an integer to
        the nearest float; a float toward zero to an integer, saturating at its bounds, NaN to 0; a float
        to the nearest float of the other width."""
        got, ty = self.use(instr.args[0]), instr.ty
        numbers = INTEGERS | FLOATS
        if not (isinstance(got, Prim) and got.name in numbers and isinstance(ty, Prim) and ty.name in numbers and
                FLOATS & {got.name, ty.name}):
            self.fail("float_cast_converts_between")
        return ty

    def op_to_ptr(self, instr: Instr) -> Type:
        """`NonNull T` to `*T`: forgetting that a pointer is not null is safe."""
        got, ty = self.use(instr.args[0]), instr.ty
        if not (isinstance(got, NonNull) and ty is not None and equal(Ptr(got.inner), ty)):
            self.fail("to_ptr_converts_non_null")
        return ty

    def op_cast(self, instr: Instr) -> Type:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        got = self.use(instr.args[0])
        if any(contains(self.types, t, self.uncastable) for t in (got, instr.ty)):
            self.fail("unsafe_cast_cannot_produce")
        self.has_memory_form(got)
        self.has_memory_form(instr.ty)
        self.castable(got, instr.ty)
        return instr.ty

    def castable(self, got: Type, want: Type) -> None:
        """An unsafe cast reinterprets only representations the program fixes: a `NonNull` is cast
        only from or to a pointer (whose obligation is that it is not null), and nothing that holds an
        enum or a `NonNull` within it is cast, since the compiler chooses an enum's layout (a tag, or
        the niche of a `NonNull`: `Types.niche_variant`). A raw pointer is cast only to or from a pointer
        or an integer (`pointer_cast_fits`). A type parameter cannot be cast at all. Nor is a number cast
        to a number: that is a conversion by value, `int_cast` or `float_cast`."""
        pointers = (Ptr, NonNull)
        if isinstance(got, NonNull) or isinstance(want, NonNull):
            if not (isinstance(got, pointers) and isinstance(want, pointers)):
                self.fail("non_null_cast_pointer")
            return
        if self.types.chosen_layout(got) or self.types.chosen_layout(want):
            self.fail("unsafe_cast_layout_chosen")
        if not pointer_cast_fits(self.types, got, want):
            self.fail("pointer_cast_pointer_or_integer")
        numbers = INTEGERS | FLOATS
        if isinstance(got, Prim) and got.name in numbers and isinstance(want, Prim) and want.name in numbers:
            self.fail("unsafe_cast_between_numbers")

    def uncastable(self, ty: Type) -> bool:
        """What no unsafe cast may conjure in a value: a package, a brand witness, a function value, a
        transform, a value of an abstract type parameter, or Never. Behind a pointer, reading any of them
        is a separate unsafe operation."""
        return isinstance(ty, (Exists, Brand, Fn, Foreach, Never)) or \
            isinstance(ty, Named) and not ty.args and ty.name in self.kinds

    def primitive(self, instr: Instr) -> Type:
        if len(instr.args) != 2:
            self.fail("takes_two_operands")
        x, y = self.use(instr.args[0]), self.use(instr.args[1])
        if not equal(x, y):
            self.fail("operands_differ")
        name = x.name if isinstance(x, Prim) else None
        integer, floating = name in INTEGERS, name in FLOATS
        if instr.op in ORDER or instr.op in ARITH - {"mod"}:
            ok = integer or floating
        elif instr.op in BITS | {"mod"}:
            ok = integer
        else:
            ok = isinstance(x, (Prim, Ptr, NonNull))
        if not ok:
            self.fail("does_apply")
        return BOOL if instr.op in ORDER | EQUALITY else x

    def op_call(self, instr: Instr) -> Type:
        ptypes, ret, unsafe, places, shared = self.signature(instr)
        self.authorize(instr, unsafe)
        self.after_call(self.arguments(ptypes, instr.args[1:], places, shared, instr.gathers, 1))
        return ret

    def op_trait_call(self, instr: Instr) -> Type:
        trait = self.program.traits.get(instr.args[0])
        if trait is None or len(trait.params) > len(instr.tys):
            self.fail("unknown_trait_wrong_arity")
        sig = next((m for m in trait.methods if m.name == instr.args[1]), None)
        if sig is None:
            self.fail("trait_method")
        # The trait's arguments, then the method's own.
        n = len(trait.params)
        if not self.holds(trait.name, instr.tys[:n]):
            self.fail("evidence")
        sub = dict(zip(trait.params, instr.tys[:n])) | self.instantiate(sig.params, (), instr.tys[n:])
        self.authorize(instr, sig.unsafe)
        self.after_call(self.arguments([subst(t, sub) for t in sig.ptypes], instr.args[2:], sig.places, sig.shared,
                                       instr.gathers, 2))
        return subst(sig.ret, sub)

    def op_fn(self, instr: Instr) -> Type:
        name = instr.args[0]
        if name in self.program.externs:
            ext = self.program.externs[name]
            return Fn(ext.ptypes, ext.ret, unsafe=True)
        fun = self.program.funs.get(name)
        if fun is None:
            self.fail("unknown_function")
        sub = self.instantiate(fun.params, fun.premises, instr.tys)
        return subst(Fn(fun.ptypes, fun.ret, fun.unsafe, fun.places, fun.shared), sub)

    def foreign_signature(self, ptypes: Sequence[Type], ret: Type) -> None:
        """An extern's signature, which crosses to foreign code. A parameter has a memory form, and the result
        holds nothing only checked code makes (`foreign_result`) and is zero-size only if it is Copy: a
        zero-size linear result would be a resource foreign code made from nothing. A function type anywhere
        in the signature is an `unsafe fn` type: no safe function value comes from foreign code or goes to it.
        Foreign code calls such a value with arguments it makes, and takes its result, or hands the value
        back, so the program calls it: each parameter of one has a memory form and holds nothing only checked
        code makes, and so does its result, which may be zero-size only if it is Copy (C's `void`, where a
        linear value would vanish), and none of its parameters is a place, which foreign code cannot lend. The
        walk reaches the function types nested in those too."""
        for t in ptypes:
            self.has_memory_form(t)
        if not isinstance(ret, Never):
            self.foreign_result(ret)
            if self.types.zero_size(ret) and not self.copy_type(ret):
                self.fail("extern_zero_size_linear_result")
        functions = [fn for part in (*ptypes, ret) for fn in function_types(self.types, part)]
        if any(not fn.unsafe for fn in functions):
            self.fail("extern_safe_function_type")
        for fn in functions:
            if fn.places:
                self.fail("extern_place_parameter")
            for t in fn.params:
                self.has_memory_form(t)
                self.foreign_result(t)
            self.foreign_result(fn.ret)
            if self.types.zero_size(fn.ret) and not self.copy_type(fn.ret):
                self.fail("zero_size_type_has_no_memory_form")

    def foreign_result(self, ty: Type) -> None:
        """What foreign code hands the program, an extern function's result or a value it passes to an
        `unsafe fn` of the signature, is reinterpreted from C's bytes as an unsafe cast's result is: it
        holds nothing only checked code makes (`checked_only`; an extern's result of `!` itself says the
        function does not return), and no enum or `NonNull`, whose layout the compiler chooses. The walk
        is `contains`'s, which finds what a value holds: named types unfolded, not through a pointer or a
        function value."""
        if contains(self.types, ty, checked_only):
            self.fail("extern_result_cannot_produce")
        if self.types.chosen_layout(ty):
            self.fail("extern_result_layout_chosen")

    def has_memory_form(self, ty: Type) -> None:
        """A zero-size type is erased: it has no C object and no C value, and `sizeof` of one is 0. An unsafe
        cast reinterprets a representation, which a zero-size type does not have, and C has no zero-size
        parameter, so casts and extern parameters reject zero-size types (as a raw load, store or `alloca`
        does, `raw_access`)."""
        if self.types.zero_size(ty):
            self.fail("zero_size_type_has_no_memory_form")

    def op_alloca(self, instr: Instr) -> Type:
        if instr.ty is None:
            self.fail("instruction_requires_type")
        self.raw_access(instr.ty)
        return Ptr(instr.ty)

    def op_sizeof(self, instr: Instr) -> Type:
        """`sizeof`: the source of a foreach type, and a foreach type's pointer source that mentions a
        parameter, is `Exposed`, as a traversal needs (`Types.size_sources`)."""
        if instr.ty is None:
            self.fail("instruction_requires_type")
        if any(not self.holds("Exposed", (source,)) for source in self.types.size_sources(instr.ty)):
            self.fail("foreach_source_not_exposed")
        return USIZE

    def op_data(self, instr: Instr) -> Type:
        data = self.program.datas.get(instr.args[0])
        if data is None:
            self.fail("unknown_data")
        return Ptr(data.ty)

    def op_obligation(self, instr: Instr) -> Type:
        """`obligation T`: the value of `Obligation[T]`, which has no bytes and grants nothing."""
        if instr.ty is None:
            self.fail("instruction_requires_type")
        return Obligation(instr.ty)

    def op_ownership(self, instr: Instr) -> Type:
        """`ownership T`: the value of `Ownership[T]`, which has no bytes and grants nothing."""
        if instr.ty is None:
            self.fail("instruction_requires_type")
        return Ownership(instr.ty)

    def op_static_brand(self, instr: Instr) -> Type:
        return Brand(Skolem(STATIC))

    def op_trap(self, instr: Instr) -> Type:
        return Never()

    def op_bit_count(self, instr: Instr) -> Type:
        if len(instr.args) != 1:
            self.fail("takes_one_operand")
        x = self.use(instr.args[0])
        if not (isinstance(x, Prim) and x.name in INTEGERS):
            self.fail("does_apply")
        return U32

    def op_float(self, instr: Instr) -> Type:
        if len(instr.args) != 1:
            self.fail("takes_one_operand")
        x = self.use(instr.args[0])
        if not (isinstance(x, Prim) and x.name in FLOATS):
            self.fail("does_apply")
        return x

    def op_fresh(self, instr: Instr) -> Type:
        return Exists(("k",), Brand(Skolem("k")))

    def op_pack(self, instr: Instr) -> Type:
        t = instr.ty
        if not isinstance(t, Exists) or len(instr.tys) != len(t.binders):
            self.fail("pack_existential_type_brand")
        witnesses: list[str] = []
        for w in instr.tys:
            if not isinstance(w, Skolem) or w.label not in self.brands:
                self.fail("pack_witness_scope")
            witnesses.append(w.label)
        payload = subst(t.body, {b: w for b, w in zip(t.binders, instr.tys)})
        arg = instr.args[0]
        if arg.startswith("&"):
            root_view = self.places.opened.get(arg)
            if root_view is None or tuple(witnesses) != root_view:
                self.fail("open_at_those_brands")
            if not equal(self.path_type(arg), payload):
                self.fail("packing")
            if not self.places.full(arg):
                self.fail("pack_place_full")
            self.places.forget(arg, keep_own_view=False)
            if not equal(self.path_type(arg), t):
                self.fail("pack_place_type")
            return UNIT
        got = self.use(arg)
        if not fits(got, payload):
            self.fail("packing")
        return t

    def op_open(self, instr: Instr) -> Type:
        arg = instr.args[0]
        for b in instr.binders:
            if b in self.brands:
                self.fail("open_binder_already_scope")
            self.brands.add(b)
        if arg.startswith("&"):
            if root_of(arg) in self.shared_roots:
                self.fail("shared_place_opened")
            if arg in self.places.opened:
                self.fail("place_already_open")
            t = self.path_type(arg)
            if not isinstance(t, Exists) or len(t.binders) != len(instr.binders) or not self.places.full(arg):
                self.fail("full_package_brands")
            self.places.opened[arg] = instr.binders
            return UNIT
        t = self.use(arg)
        if not isinstance(t, Exists) or len(t.binders) != len(instr.binders):
            self.fail("open_binders")
        return subst(t.body, {b: Skolem(c) for b, c in zip(t.binders, instr.binders)})

    def op_ptr_load(self, instr: Instr) -> Type:
        t = self.use(instr.args[0])
        if not isinstance(t, Ptr):
            self.fail("ptr_load_non_pointer")
        if contains(self.types, t.inner, lambda ty: isinstance(ty, Never)):
            self.fail("unsafe_read_cannot_produce_never")
        self.raw_access(t.inner)
        return t.inner

    op_ptr_load_volatile = op_ptr_load

    def op_ptr_store(self, instr: Instr) -> Type:
        p, v = self.use(instr.args[0]), self.use(instr.args[1])
        if not isinstance(p, Ptr) or not fits(v, p.inner):
            self.fail("store_through_pointer_another")
        self.raw_access(p.inner)
        return UNIT

    op_ptr_store_volatile = op_ptr_store

    def op_ptr_offset(self, instr: Instr) -> Type:
        p, n = self.use(instr.args[0]), self.use(instr.args[1])
        if not isinstance(p, Ptr) or not fits(n, USIZE):
            self.fail("ptr_offset_operands")
        return p

    def raw_access(self, ty: Type) -> None:
        """A raw load, store, `alloca` or lend of a raw pointer's target (`&*p`, a read
        and a write) is at a type of non-zero size, never a zero-size one, which has no memory to read,
        write or reserve: it needs `Sized` of the type
        (`Types.sized_available`), which the shape decides for a type without parameters, and which
        otherwise holds by an exact premise or a part with bytes whatever the parameters are. Nothing is
        checked again at an instantiation; a caller discharges `Sized`."""
        if not self.types.sized_available(ty, self.premises):
            self.fail("raw_access_at_zero_size" if self.types.closed(ty) else "raw_access_needs_sized")

    def atomic(self, instr: Instr) -> Type:
        kind = ATOMIC_OPS[instr.op]
        if len(instr.args) != ATOMIC_ARITY[kind]:
            self.fail("atomic_operand_count")
        order = instr.lit
        if order is None:
            self.fail("atomic_requires_ordering")
        if kind == "compare_exchange":
            success, _, failure = order.partition("/")
            if success not in CAS_FAILURE or failure not in CAS_FAILURE[success]:
                self.fail("bad_compare_exchange_ordering")
        elif order not in ORDERINGS or kind == "load" and order in ("release", "acq_rel") or \
                kind == "store" and order in ("acquire", "acq_rel") or kind == "fence" and order == "relaxed":
            self.fail("bad_ordering")
        if kind == "fence":
            return UNIT
        p = self.use(instr.args[0])
        if not isinstance(p, Ptr):
            self.fail("atomic_operation_non_pointer")
        integer = isinstance(p.inner, Prim) and p.inner.name in INTEGERS
        if kind.startswith("fetch_") and not integer or \
                not (integer or p.inner == BOOL or isinstance(p.inner, Ptr)):
            self.fail("atomic_pointee_type")
        for arg in instr.args[1:]:
            if not equal(self.use(arg), p.inner):
                self.fail("atomic_operand_wrong_type")
        return {"load": p.inner, "store": UNIT, "compare_exchange": Tuple((p.inner, BOOL))}.get(kind, p.inner)

    def op_load(self, instr: Instr) -> Type:
        return self.load(instr.args[0])

    def op_store(self, instr: Instr) -> Type:
        self.store(instr.args[0], self.use(instr.args[1]))
        return UNIT

    def op_foreach(self, instr: Instr) -> Type:
        t = instr.ty
        if not isinstance(t, Foreach):
            self.fail("foreach_builds_foreach_type")
        got = self.use(instr.args[0])
        # The operand is the source, or (the map form) a value of a foreach type over the same source with
        # the same pattern, whose components are the mapper's inputs.
        mapped = mapped_operand(got)
        if mapped is None and not equal(got, t.source) or mapped is not None and (
                mapped.indirect != t.indirect or not equal(mapped.source, t.source)):
            self.fail("foreach_source")
        # No foreach type is exposed, not even by a premise: a map takes the components of a value of
        # one, over a source that is none.
        if isinstance(t.source, Foreach) or not self.holds("Exposed", (t.source,)):
            self.fail("foreach_source_not_exposed")
        mapper = self.program.funs.get(instr.args[1])
        if mapper is None:
            self.fail("unknown_mapper")
        if len(mapper.params) != 1 + len(instr.tys) or mapper.places:
            self.fail("mapper_takes_traversal_binders")
        # The mapper is checked for an arbitrary component, not only today's rows: the binder is a new
        # variable, under a name no type of the caller's, premise or declaration has.
        occupied = {*self.kinds, *self.program.types, t.binder}
        name = fresh(t.binder)
        while name in occupied:
            name = fresh(t.binder)
        rigid = Named(name)
        sub = {mapper.params[0].name: rigid, **dict(zip((p.name for p in mapper.params[1:]), instr.tys))}
        saved_kinds = self.kinds
        self.kinds = {**self.kinds, name: "any"}
        try:
            self.instantiate(mapper.params, mapper.premises,
                             tuple(sub[param.name] for param in mapper.params))
        finally:
            self.kinds = saved_kinds
        item = subst(foreach_item(t), {t.binder: rigid}) if mapped is None else mapped_component(mapped, rigid)
        ptypes = [subst(p, sub) for p in mapper.ptypes]
        if not ptypes or not equal(ptypes[0], item) or not equal(subst(mapper.ret, sub), subst(t.body, {t.binder: rigid})):
            self.fail("mapper_does_map")
        for cap, want in zip(instr.args[2:], ptypes[1:]):
            got = self.use(cap)
            if not self.copy_type(got) or not fits(got, want):
                self.fail("foreach_capture_copy_fit")
        if len(instr.args) - 2 != len(ptypes) - 1:
            self.fail("foreach_capture_count_disagrees")
        self.authorize(instr, mapper.unsafe)
        return t

    # ------------------------------------------------------- terminators --

    def check_term(self, term: Terminator, last: Optional[Instr]) -> None:
        match term:
            case Ret():
                got = self.use(term.value)
                if not fits(got, self.fun.ret):
                    self.fail("returning_function")
                self.accounted(self.used)
                for root, ty in self.roots.items():
                    if root in self.param_roots and any(prefix(root, path) for path in self.places.opened):
                        self.fail("place_parameter_sealed")
                    if root in self.param_roots and not self.places.full(root):
                        self.fail("place_parameter_restored")
                    if root not in self.param_roots and not self.no_linear(root, ty):
                        self.fail("local_place_still_holds")
                local = set().union(*(free_brands(t) for t in (got,))) - {
                    p.name for p in self.params if p.kind == BRAND} - {STATIC}
                if local and not isinstance(got, Never):
                    self.fail("result_mentions_local_brands")
            case Jmp():
                self.edge(term.edge, self.used, self.places)
            case Jnz():
                if self.use(term.cond) != BOOL:
                    self.fail("jnz_bool_condition")
                used = set(self.used)
                self.edge(term.then, set(used), self.places.copy())
                self.edge(term.other, set(used), self.places.copy())
            case Switch():
                self.switch(term)
            case Unreachable():
                if last is None or len(last.lhs) != 1 or not isinstance(self.env[last.lhs[0]], Never):
                    self.fail("unreachable_follow_instruction_producing")

    def edge(self, edge: Edge, used: set[str], places: Places, payload: Optional[Type] = None) -> None:
        target = self.blocks.get(edge.target)
        if target is None or target is self.fun.blocks[0]:
            self.fail("jump")
        if len(edge.tys) != len(target.brands):
            self.fail("takes_brand_arguments")
        sub = {}
        for b, t in zip(target.brands, edge.tys):
            if not isinstance(t, Skolem) or t.label not in self.brands:
                self.fail("brand_argument_scope")
            sub[b] = t
        args = ([payload] if payload is not None else []) + list(edge.args)
        if len(args) != len(target.params):
            self.fail("takes_arguments_got")
        saved = self.used
        self.used = used
        for arg, (name, want) in zip(args, target.params):
            got = arg if not isinstance(arg, str) else self.use(arg)
            if not fits(got, subst(want, sub)):
                self.fail("argument_expected")
        self.accounted(self.used)
        self.used = saved
        self.entails(places, target, sub)
        kept = {p.name for p in self.params if p.kind == BRAND} | {STATIC} | {
            b for b, t in sub.items() if t.label == b}
        empty = set(target.empty)
        for root, ty in self.roots.items():
            if root not in self.param_roots and not ancestor_in(empty, root) and not free_brands(ty) <= kept:
                self.fail("full_local_block_brand")

    def entails(self, places: Places, target: Block, sub: Mapping[str, Skolem]) -> None:
        saved, self.places = self.places, places
        try:
            wanted = {path: tuple(sub.get(b, Skolem(b)).label for b in brands)
                      for path, brands in target.opened}
            if places.opened != wanted:
                self.fail("opened_view_contract")
            empty = set(target.empty)
            for z in places.empty:
                if not ancestor_in(empty, z):
                    self.fail("empty_assumes_full")
            fresh = [q for q in target.empty if not places.covered(q)]
            # Each root once, in the order the block names it, so that the first error is the same in every run.
            for root in {segments(q)[0]: None for q in fresh}:
                own = [q for q in fresh if segments(q)[0] == root]
                # One newly empty path per root, or leaves of one full product tree.
                if len(own) > 1 and not (self.product_branches(own) and places.full(self.common_parent(own))):
                    self.fail("edge_empties_one_path_or_product_leaves")
            for q in target.empty:
                if not self.no_linear(q, self.storage_type(q)):
                    self.fail("holds_linear_contents_assumes")
            for path, variant in target.known:
                if places.known.get(path) != variant:
                    self.fail("assumes")
        finally:
            self.places = saved

    def switch(self, term: Switch) -> None:
        """An enum switch: one arm per variant, each variant once. A value switch passes each arm its
        variant's payload; a place switch tells each arm which variant the place holds."""
        arg, ty = term.scrutinee, term.ty
        place = arg.startswith("&")
        if place:
            got = self.path_type(arg)
            if not self.places.full(arg):
                self.fail("switch_which_full")
        else:
            got = self.use(arg)
        if not equal(got, ty):
            self.fail("switch")
        if isinstance(self.types.shape(ty, self.module), Prim):
            self.fail("switch_on_enum")
        variants = dict(self.types.variants(ty, self.module))
        arms = [arm.variant for arm in term.arms]
        if len(set(arms)) != len(arms) or set(arms) != set(variants):
            self.fail("switch_arm_per_variant")
        used = set(self.used)
        for arm in term.arms:
            places = self.places.copy()
            payload = None
            if place:
                places.known[arg] = arm.variant
            else:
                payload = variants[arm.variant]
            self.edge(arm.edge, set(used), places, payload)

OPERATIONS: dict[str, Callable[[Checker, Instr], Type | list[Type]]] = {
    "const": Checker.op_const,
    "copy": Checker.op_copy,
    "construct": Checker.op_construct,
    "destruct": Checker.op_destruct,
    "construct_variant": Checker.op_construct_variant,
    "variant_tag": Checker.op_variant_tag,
    "int_cast": Checker.op_int_cast,
    "float_cast": Checker.op_float_cast,
    "to_ptr": Checker.op_to_ptr,
    "cast": Checker.op_cast,
    "call": Checker.op_call,
    "trait_call": Checker.op_trait_call,
    "fn": Checker.op_fn,
    "alloca": Checker.op_alloca,
    "sizeof": Checker.op_sizeof,
    "data": Checker.op_data,
    "static_brand": Checker.op_static_brand,
    "obligation": Checker.op_obligation,
    "ownership": Checker.op_ownership,
    "fresh": Checker.op_fresh,
    "trap": Checker.op_trap,
    **{name: Checker.op_bit_count for name in BIT_COUNTS},
    **{name: Checker.op_float for name in FLOAT_OPS},
    "pack": Checker.op_pack,
    "open": Checker.op_open,
    "ptr_load": Checker.op_ptr_load,
    "ptr_load_volatile": Checker.op_ptr_load_volatile,
    "ptr_store": Checker.op_ptr_store,
    "ptr_offset": Checker.op_ptr_offset,
    "ptr_store_volatile": Checker.op_ptr_store_volatile,
    "load": Checker.op_load,
    "store": Checker.op_store,
    "foreach": Checker.op_foreach,
}

# The operands of each instruction whose operands are a fixed number of names, which the reader leaves
# uncounted. The reader shapes the others' operands, and `primitive`, `atomic` and `op_bit_count` count
# their own.
OPERAND_COUNTS = {
    "static_brand": 0, "obligation": 0, "ownership": 0, "fresh": 0, "trap": 0,
    "copy": 1, "data": 1, "load": 1, "ptr_load": 1, "ptr_load_volatile": 1,
    "store": 2, "ptr_store": 2, "ptr_store_volatile": 2, "ptr_offset": 2,
}


def check_program(program: Program) -> Checker:
    checker = Checker(program)
    checker.check()
    return checker
