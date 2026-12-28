"""Type inference for function bodies, by constraint solving.

Walking a body assigns types, using fresh metavariables for unknowns. Unification solves equalities
immediately. Field selection, method lookup and trait selection can need information learned later:
`wait` stores a readiness predicate, an action and a diagnostic position. `later` waits for a type's head.

Adding a waiter or unifying types calls `solve`, which scans waiting actions until none is ready.
Each ready action is removed before it runs. Actions may unify types or add waiters; `solving` prevents
nested solver loops, so the outer loop picks up the resulting work.

Divergence is a constraint on types, never on the expression written: Fits(actual, expected) holds at
once when the actual type is `!`, unifies the two when it is known to be anything else, and otherwise
waits (`fits`). A join (the arms of a `match`, the operands of an operator rule) is `!` when every type
joined is (`joined`), and a block diverges when one of its statements has type `!` (`diverging`). What
still waits once the whole body has been walked is settled in stages (`quiesce`).

Nothing has a default: a `pack`'s type comes from where it is used, and an integer literal's from
context or a suffix. `finish` settles what waits (`quiesce`), rejects packs and waiters whose types
nothing determined and undetermined numeric literals, then replaces solved metavariables in recorded AST types
and call annotations for lowering.

Results are recorded on the AST for lowering:
  expression.ty      its core type
  Call.call          what is called (see `Callee`)
  Closure/Foreach.captures   Capture(name, binder_id) records, in first-use order
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence, Set
from typing import Literal, Never, Optional, assert_never
from dataclasses import dataclass, field
from functools import partial
from itertools import count
from . import core as C
from . import syntax as S
from .lang import OPTION_VARIANTS, RESULT_VARIANTS, canonical
from .literals import valid_literal
from .resolve import Decl, ResolveError, Resolver, listed
from .sigs import InstanceSig, Scope, Sig, Signatures
from .sexpr import KursError, Position, counted
from .types import (FOREACH_OF_FOREACH, POINTER_TO_SUM, Surface, brand_differences, brand_name, equal, free_brands, free_names, made_from,
                    mapped_component, subst)
from .types import children as type_children
from .termination import check_instance_termination
from .coherence import check_coherence, check_coverage
from .unify import Candidates, Meta, ground, head_constructor, instantiate, match_head, metas, prune, unify, zonk

INTS = set(C.INTEGERS)
FLOATS = C.FLOATS
# Pointer operations, as (parameter types, result): "T" is the pointee, "O" a memory ordering.
POINTER_OPS = {
    "load": ((), "T"), "load_volatile": ((), "T"), "offset": (("usize",), "*T"),
    "store": (("T",), "()"), "store_volatile": (("T",), "()"),
    "atomic_load": (("O",), "T"), "atomic_store": (("T", "O"), "()"),
    "compare_exchange": (("T", "T", "O", "O"), "(T, bool)"),
    **{name: (("T", "O"), "T") for name in ("atomic_swap", "fetch_add", "fetch_sub", "fetch_and", "fetch_or", "fetch_xor")},
}
POINTER_METHODS = set(POINTER_OPS)
BUILTIN_ARITY = {"fresh": 0, "static_brand": 0, "obligation": 0, "ownership": 0, "sizeof": 0, "alloca": 0, "enum_variant": 1,
                 "fence": 1, "load_volatile": 1, "store_volatile": 2, "trap": 0,
                 **{name: 1 for name in C.BIT_COUNTS}, **{name: 1 for name in C.FLOAT_OPS}}


ARITH = {"+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"}
COMPARE = {"==", "!=", "<", "<=", ">", ">="}
type Operand = tuple[C.Type, str]  # (operand_ty, lend: "" for a value, "&" or "&mut" for a place)
type MethodLookup = tuple[Literal["pointer"]] | tuple[Literal["method"], Sig] | tuple[Literal["trait"], C.Trait, list[C.Type]]

CONSTANTS: dict[str, C.Type] = {"bool": C.BOOL, "()": C.UNIT, "!": C.permanent(C.Never())}


class InferError(KursError):
    pass


def fail(message: str, pos: Optional[Position] = None) -> Never:
    raise InferError(message, pos)


# ------------------------------------------------------------------ types --

_ids = count()  # source binding identities, numbered from 0 in each compilation


def _number_bindings_again() -> None:
    global _ids
    _ids = count()


C.on_new_compilation(_number_bindings_again)


def lend_mode(k: int, places: Set[int], shared: Set[int]) -> str:
    """How parameter `k` takes its argument: "&" lent shared, "&mut" lent exclusively, "" by value."""
    if k not in places:
        return ""
    return "&" if k in shared else "&mut"


def is_fstring_body(call: S.Call) -> bool:
    """Whether `call` is the body the parser gives an f-string argument's closure: its writer is the
    closure's parameter, which no source can name."""
    return len(call.args) == 2 and isinstance(call.args[1], S.Path) and call.args[1].segments[0][0] == S.FSTRING_WRITER


def is_lent_fstring(arg: Optional[S.Expr]) -> bool:
    """Whether `arg` is an f-string argument, which the parser makes a closure lent to the call."""
    return (isinstance(arg, S.Unary) and isinstance(arg.operand, S.Closure) and bool(arg.operand.params)
            and arg.operand.params[0][1] == S.FSTRING_CONTEXT)


def mode_mismatch(mode: str) -> str:
    """The error for an argument whose lend disagrees with its parameter's mode."""
    if mode == "":
        return "this parameter takes a value, not a lent place"
    return "an & parameter takes `&place`" if mode == "&" else "an @ parameter takes `@place`"


def spelled(mode: str) -> str:
    """A lend mode as it is written: `&`, or `@` for the exclusive "&mut"."""
    return "@" if mode == "&mut" else mode


def receiver_mode(mode: str) -> str:
    return f"by {spelled(mode)}" if mode else "by value"


# ------------------------------------------------------- what gets recorded --

@dataclass
class Receiver:
    value: S.Expr
    lend: str  # "", "&" (shared) or "&mut" (exclusive)


@dataclass
class FnCall:
    sig: Sig
    sub: dict[str, C.Type]
    receiver: Optional[Receiver] = None

    @property
    def name(self) -> str:
        decl = self.sig.decl
        return decl.node.name if decl is not None and decl.kind == "extern" else self.sig.name

    @property
    def targs(self) -> tuple[C.Type, ...]:
        """In signature order."""
        return tuple(self.sub[p.name] for p in self.sig.params)


@dataclass
class TraitCall:
    trait: str
    method: str
    targs: tuple[C.Type, ...]
    receiver: Optional[Receiver] = None


@dataclass
class ValueCall:
    pass


@dataclass
class ClosureCall:
    pass


LENT_CLOSURE_USE = "{name} is a closure lent to this function: it is only called, or lent on to a call"


@dataclass
class LentClosureCall:
    """A call of a closure place whose code takes its environment as a place lent in `mode`."""
    mode: str


@dataclass
class VariantCall:
    variant: str


@dataclass
class TupleCall:
    pass


@dataclass
class BuiltinCall:
    name: str


@dataclass
class TypedBuiltinCall:
    """A builtin of one type argument, `alloca[T]()` or `sizeof[T]()`."""
    name: str
    target: C.Type


@dataclass
class PointerCall:
    name: str
    receiver: S.Expr


@dataclass
class FStringWrite:
    """The body of the closure an f-string argument is: it writes the f-string into the writer, its `{x}`
    parts formatted under the context, the closure's parameters."""
    string: S.FStr
    context: S.Expr     # the context parameter, lent shared to each `{x}`'s `Format`


type Callee = (
    FnCall | TraitCall | ValueCall | ClosureCall | LentClosureCall | VariantCall | TupleCall
    | BuiltinCall | TypedBuiltinCall | PointerCall | FStringWrite
)


@dataclass
class Bundle:
    """The fields a `..rest` pattern left over: known once the type matched against is."""
    types: dict[str, C.Type] = field(default_factory=dict)
    filled: bool = False


@dataclass
class Local:
    type: C.Type
    mutable: bool = False   # a `var`, an `@` parameter, or a binder of a case of a match lent `@`
    rest: Optional[Bundle] = None     # a `..rest` bundle
    depth: int = 0          # how many closures deep it was bound
    shared: bool = False    # a place parameter lent `&`, read only
    closure: bool = False   # a lent closure parameter, only called or lent on
    id: int = field(default_factory=lambda: next(_ids))


@dataclass
class Level:
    """A lexical scope: the names bound in it, and the brands a `let exists` opened in it."""
    names: dict[str, Local] = field(default_factory=dict)
    brands: dict[str, str] = field(default_factory=dict)  # source spelling -> unique witness


@dataclass(frozen=True)
class Capture:
    """One captured binding, in first-use order, or one field path of it that a lent closure's body uses:
    `p.right` when the body names only `p.right` and what is under it."""
    name: str
    binder_id: int
    path: tuple[str, ...] = ()

    @property
    def spelled(self) -> str:
        """The capture as a message names it: its variable and its field path, `p.right`."""
        return ".".join((self.name, *self.path))

    @property
    def local(self) -> str:
        """The name of the capture's slot or local in the lowered program, `p:right`: `.` separates a
        place's fields there, and `placeflow.place_name` spells it `p.right` again."""
        return ":".join((self.name, *self.path))


@dataclass
class Frame:
    """A closure or foreach body being walked: the outer locals it captures, in first-use order."""
    locals: list[tuple[str, Local, Optional[Position]]] = field(default_factory=list)   # (name, Local, first use)
    lent: str = ""          # "&" or "&mut": a closure lent to a call, whose captures are places of its environment
    changed: set[int] = field(default_factory=set)     # the captures its body assigns or lends `&mut`
    # per capture, the field paths its body uses it at: `()` for the binding itself
    paths: dict[int, set[tuple[str, ...]]] = field(default_factory=dict)


def covering(paths: set[tuple[str, ...]]) -> list[tuple[str, ...]]:
    """The field paths a lent closure captures a binding at: the shortest of those its body uses, each
    one not under another; the binding itself when the body uses it whole."""
    if not paths or () in paths:
        return [()]
    kept: list[tuple[str, ...]] = []
    for path in sorted(sorted(paths), key=len):
        if not any(path[:len(k)] == k for k in kept):
            kept.append(path)
    return kept


# -------------------------------------------------------------- inference --

class Infer:
    """What inference knows of the whole program: its declarations and instances, the traits visible in
    each module, and what it finds for lowering. Each declaration is checked under its `Premises`, and each
    function body is inferred by its own `FnInfer`."""

    def __init__(self, resolver: Resolver, sigs: Signatures) -> None:
        self.r, self.sigs = resolver, sigs
        self.types = sigs.queries
        self.decl_of: dict[str, Decl] = {}
        for scope in resolver.scopes.values():
            for decl in scope.decls.values():
                if decl.kind in ("struct", "enum", "tuple", "trait"):
                    self.decl_of[sigs.name(decl)] = decl
        self.inputs = {name: len(decl.node.forall.params) if decl.node.forall else 1
                       for name, decl in self.decl_of.items() if decl.kind == "trait"}
        self.check_instances()
        self.instances: dict[str, list[InstanceSig]] = {}
        self.visible: dict[C.ModuleId, set[Decl]] = {}
        self.required_places: set[int] = set()
        self.origins: dict[str, Position] = {}    # an opened brand's label -> where its `let exists` is
        for inst, item, module in sigs.instances:
            self.instances.setdefault(inst.trait, []).append(inst)
        self.candidates = Candidates(self.instances)

    def check_instances(self) -> None:
        """Each instance's place and head: where it may be declared, its termination, that it overlaps no
        other on the trait's inputs, and that its outputs follow from them. A package's instances are checked
        after those of the packages it depends on, so that an overlap is reported at the later one, in the
        code that added it."""
        heights = self.package_heights()
        instances = [entry for h in range(max(heights, default=0) + 1)
                     for entry in self.sigs.instances if heights[entry[2].package] == h]
        files = [str(self.r.file(module)) for _, _, module in instances]
        for (inst, _, module), file in zip(instances, files):
            with self.r.located(module, inst.pos):
                self.home(inst, module)
                check_coverage(C.Premise(inst.trait, inst.head), inst.params, inst.premises, self.inputs, inst.pos,
                               surface=True)
        check_instance_termination([(C.Premise(inst.trait, inst.head), inst.premises, inst.pos)
                                    for inst, _, _ in instances], files, surface=True)
        check_coherence([(C.Premise(inst.trait, inst.head), inst.params, inst.pos)
                         for inst, _, _ in instances], files, surface=True, inputs=self.inputs)

    def package_heights(self) -> list[int]:
        """Each package's height: 0 for one with no dependencies, otherwise one more than its highest
        dependency's. Packages that depend on each other stop growing at the number of packages."""
        heights = [0] * len(self.r.packages)
        changed = True
        while changed:
            changed = False
            for package in self.r.packages:
                height = max((heights[d] + 1 for d in package.deps.values()), default=0)
                if heights[package.id] < height < len(self.r.packages):
                    heights[package.id], changed = height, True
        return heights

    def home(self, inst: InstanceSig, module: C.ModuleId) -> None:
        """An instance is declared in the package of its trait or of the type its first argument names, so
        that no two packages that each check can hold instances that overlap."""
        trait = self.decl_of.get(inst.trait)
        if trait is not None and trait.module.package == module.package:
            return
        first = inst.head[0] if inst.head else None
        if isinstance(first, C.Named) and (decl := self.decl_of.get(first.name)) is not None \
                and decl.module.package == module.package:
            return
        names = (inst.trait, first.name) if isinstance(first, C.Named) else (inst.trait,)
        surface = Surface((), {}, names)
        trait_name = surface.name(inst.trait)
        owner = surface.name(first.name) if isinstance(first, C.Named) else "its first argument's type"
        fail(f"an instance of {trait_name} belongs in the package that declares {trait_name} or {owner}", inst.pos)

    def declarations(self) -> None:
        """Each struct's, tuple's and enum's parts are formed under its own premises."""
        for name, decl in self.decl_of.items():
            node = decl.node
            if not isinstance(node, (S.Struct, S.TupleDecl, S.EnumDecl)):
                continue
            td = self.types.program.types[name]
            premises = Premises(self, decl.module, {p.name: p.kind for p in td.params}, list(td.premises))
            parts: list[tuple[Sequence[S.Type], C.Type]]
            match node, td.body:
                case S.Struct(fields=fields), C.Struct(fields=body):
                    parts = [((t,), ty) for (_, t), (_, ty) in zip(fields, body)]
                case S.TupleDecl(elems=elems), C.Tuple(elems=body):
                    parts = [((t,), ty) for t, ty in zip(elems, body)]
                case S.EnumDecl(variants=variants), C.Enum(variants=body):
                    parts = [(written, ty) for (_, written), (_, ty) in zip(variants, body)]
                case _:
                    parts = []
            with self.r.located(decl.module, node.pos):
                for written, ty in parts:
                    premises.check_formation(ty, written_pos(written[0]) if written else node.pos)

    def visible_traits(self, module: C.ModuleId) -> set[Decl]:
        """The traits a name in `module`'s scope resolves to: declared, imported by name or glob, or
        re-exported. A glob's names are those its source module declares, imports or exports, and
        every trait's own name."""
        if module in self.visible:
            return self.visible[module]
        scope = self.r.scopes[module]
        names = [*scope.decls, *scope.imports, *(d.name for d in self.decl_of.values() if d.kind == "trait")]
        for path in scope.globs:
            try:
                source = self.r.lookup(module, path)
            except ResolveError:
                continue
            if isinstance(source, C.ModuleId) and source in self.r.scopes:
                other = self.r.scopes[source]
                names += [*other.decls, *other.imports, *other.exports]
        found: set[Decl] = set()
        for name in dict.fromkeys(names, True):
            try:
                target = self.r.lookup(module, (name,))
            except ResolveError:
                continue
            if isinstance(target, Decl) and target.kind == "trait":
                found.add(target)
        self.visible[module] = found
        return found

    def run(self) -> None:
        self.declarations()
        for decl, sig in self.sigs.sigs.items():
            if isinstance(decl.node, S.Fn) and decl.node.body is not None:
                with self.r.located(decl.module, decl.node.pos):
                    FnInfer(self, sig, decl.node, decl.module).run()
        for inst, item, module in self.sigs.instances:
            for sig, node in zip(inst.methods, item.methods):
                with self.r.located(module, node.pos):
                    FnInfer(self, sig, node, module, inst).run()

    def shown(self, ty: C.Type) -> str:
        """`ty` as a message writes it."""
        return Surface((ty,), self.origins).show(ty)

    def spelled(self, trait: str, args: Sequence[C.Type]) -> str:
        """The premise `trait[args]` as a message writes it, its outputs after `->`."""
        written = [zonk(a) for a in args]
        surface = Surface(written, self.origins, (trait,))
        n = self.inputs.get(trait, len(written))
        inputs, outputs = ", ".join(map(surface.show, written[:n])), ", ".join(map(surface.show, written[n:]))
        return f"{surface.name(trait)}[{inputs}{' -> ' + outputs if outputs else ''}]"


class Premises:
    """What follows from the premises a declaration or a function is checked under: its module, the kinds of
    its parameters, and its assumptions. Whether a type is well formed (`check_formation`) and whether a
    premise holds of known types (`holds`) are asked here; inference's requirements, which may wait for a
    type, are `FnInfer`'s."""

    def __init__(self, infer: Infer, module: C.ModuleId, kinds: dict[str, C.Kind], assumptions: list[C.Premise]) -> None:
        self.infer, self.module, self.kinds, self.assumptions = infer, module, kinds, assumptions
        self.types, self.candidates = infer.types, infer.candidates

    def check_formation(self, ty: C.Type, pos: Optional[Position], bound: frozenset[str] = frozenset()) -> None:
        """Each declaration `ty` names has its premises hold at its arguments. A type under a binder is left
        to the KURS checker."""
        match ty:
            case C.Exists(binders=binders, body=body):
                self.check_formation(body, pos, bound | set(binders))
                return
            case C.Foreach(binder=binder, source=source, body=body):
                self.check_formation(source, pos, bound)
                self.check_formation(body, pos, bound | {binder})
                return
            case C.Named(name=name, args=args) if name in self.types.program.types:
                decl = self.types.program.types[name]
                if decl.premises and ground(ty) and not free_names(ty) & bound:
                    sub = dict(zip((p.name for p in decl.params), args))
                    for premise in decl.premises:
                        required = tuple(subst(a, sub) for a in premise.args)
                        if not self.holds(premise.trait, required):
                            fail(f"{self.infer.shown(ty)} needs {self.infer.spelled(premise.trait, required)}", pos)
        for child in type_children(ty):
            self.check_formation(child, pos, bound)

    def holds(self, trait: str, args: Sequence[C.Type]) -> bool:
        """Whether the premise `trait[args]`, its arguments known, holds: by an assumption, or by the instance
        whose head matches, its own premises holding."""
        if trait == "Exposed":
            return self.types.exposure_available(args[0], self.module, self.kinds, self.assumptions)
        if trait == "Sized":
            return self.types.sized_available(args[0], self.assumptions)
        if trait in ("Atomic", "AtomicInteger"):
            return self.types.atomic_available(trait, args[0], self.assumptions)
        if any(p.trait == trait and len(p.args) == len(args) and all(equal(zonk(a), b) for a, b in zip(p.args, args))
               for p in self.assumptions):
            return True
        for inst in self.candidates(trait, list(args[:self.infer.inputs.get(trait, len(args))])):
            sub = match_head(inst.params, inst.head, args)
            if sub is not None and self.copy_ok(inst, sub):
                if any(p.name not in sub for p in inst.params):
                    return True     # a parameter only its premises determine: left to the KURS checker
                return all(self.holds(p.trait, [subst(a, sub) for a in p.args]) for p in inst.premises)
        return False

    def copy_ok(self, inst: InstanceSig, sub: Mapping[str, C.Type]) -> bool:
        return all(p.name not in sub or self.types.is_copy(sub[p.name], self.kinds)
                   for p in inst.params if p.kind == C.COPY)


@dataclass(eq=False)
class Waiter:
    """A requirement waiting on inference variables: `action` runs once `ready()` holds. `produces` gives
    the unsolved variables the waiting operation will determine. A Fits, or a block that may diverge, has
    `settle`, what `quiesce` does with it if it still waits, and `subject`, the types it waits on, with the
    Fits's `expected` type; an `optional` one is dropped if it never becomes ready."""
    ready: Callable[[], bool]
    action: Callable[[], None]
    pos: Optional[Position]
    produces: Optional[Callable[[], set[Meta]]] = None
    settle: Optional[Callable[[], None]] = None
    subject: tuple[C.Type, ...] = ()
    expected: Optional[C.Type] = None
    optional: bool = False


def decided(ty: C.Type) -> bool:
    """Whether `ty` is known to be `!` or known not to be: its head is known, or it is a numeric literal's."""
    ty = prune(ty)
    return not isinstance(ty, Meta) or ty.kind in ("int", "float")


def diverges(ty: C.Type) -> bool:
    return isinstance(prune(ty), C.Never)


def produced(args: Sequence[C.Type], inputs: int) -> set[Meta]:
    """What a trait's waiting premise determines: the variables of its outputs that are not of its inputs."""
    known = {m for a in args[:inputs] for m in metas(a)}
    return {m for a in args[inputs:] for m in metas(a)} - known


class FnInfer:
    """The inference of one function body: its scopes and locals, the requirements waiting on its inference
    variables and the checks deferred to its end (`finish`). Each body has its own, so nothing carries from
    one function to the next."""

    def __init__(self, infer: Infer, sig: Sig, node: S.Fn, module: C.ModuleId,
                 instance: Optional[InstanceSig] = None) -> None:
        self.infer, self.node = infer, node
        self.r, self.sigs, self.types, self.candidates = infer.r, infer.sigs, infer.types, infer.candidates
        self.module, self.sig = module, sig
        # Shared with `premises`: a foreach body's binder is added to the kinds while it is open.
        self.kinds: dict[str, C.Kind] = {p.name: p.kind for p in sig.params}
        head = C.Premise(instance.trait, instance.head) if instance else None
        self.assumptions = list(sig.premises) + ([head] if head is not None and head not in sig.premises else [])
        self.premises = Premises(infer, module, self.kinds, self.assumptions)
        # the field path `projection` is typing, from a local
        self.chain: Optional[tuple[str, ...]] = None
        self.waiting: list[Waiter] = []
        # each `pack`'s type, which where it is used must determine, and its position
        self.packs: list[tuple[C.Type, Optional[Position]]] = []
        self.recorded: list[S.Expr | S.Pattern | S.Case] = []
        self.literals: list[Meta] = []
        self.brand_checks: list[tuple[C.Type, set[str], Optional[Position]]] = []
        # each type the body or signature writes or infers, whose declarations' premises must hold, and where
        self.formation_checks: list[tuple[C.Type, Optional[Position]]] = []
        for param, ty in zip(node.params, sig.ptypes):
            self.formation_checks.append((ty, (written_pos(param.type) if param.type else None) or param.pos))
        if node.ret is not None:
            self.formation_checks.append((sig.ret, written_pos(node.ret) or node.pos))
        # The binder of each `foreach`, with its item's name and where it is; the binders whose bodies are
        # open; and each local's type, with the binders open where it was bound.
        self.foreaches: dict[str, tuple[str, Optional[Position]]] = {}
        self.open_binders: tuple[str, ...] = ()
        self.binder_checks: list[tuple[C.Type, tuple[str, ...]]] = []
        # each local a foreach body captures: its name, its type and where it is first used there
        self.capture_checks: list[tuple[str, C.Type, Optional[Position]]] = []
        # Each instantiation of a generic declaration: its parameters, their metavariables, the name it is
        # used by, and where.
        self.instantiations: list[tuple[tuple[C.Param, ...], dict[str, C.Type], str, Optional[Position]]] = []
        # Each type no source writes that the body must determine: the type, what it is, and where.
        self.unwritten: list[tuple[C.Type, str, Optional[Position]]] = []
        self.solving = False
        # The return types of the function and of the closures around the current expression, innermost last:
        # what `return` and `?` return from.
        self.returns = [sig.ret]
        # The loops around the current expression, in the function, closure or foreach body it is in.
        self.loops = [0]
        level, node.param_ids = Level(), []
        self.scopes, self.frames = [level], [Frame()]
        for k, (name, ty) in enumerate(zip(sig.pnames, sig.ptypes)):
            level.names[name] = Local(ty, mutable=k in sig.places and k not in sig.shared, shared=k in sig.shared,
                                      closure=k in sig.places and C.lent_code(ty) is not None)
            node.param_ids.append(level.names[name].id)

    def run(self) -> None:
        """Infers the body, then finishes: pending inference, reports and the annotations lowering reads."""
        assert self.node.body is not None
        self.check(self.node.body, self.sig.ret)
        self.finish()

    def finish(self) -> None:
        """Finish pending inference, report unresolved requirements, and normalize annotations for lowering."""
        self.quiesce()
        self.report_unknown_packs()
        self.report_waiting()
        self.report_undetermined_literals()
        zonked = self.check_brand_scopes()
        self.check_foreach_scopes()
        self.report_unwritten()
        self.report_uninferred_arguments()
        self.check_formations()
        self.check_foreach_captures()
        self.zonk_recorded(zonked)

    def report_unknown_packs(self) -> None:
        """A pack's type comes from where it is used: an annotation, a parameter or a return type."""
        for ty, pos in self.packs:
            if isinstance(prune(ty), Meta):
                fail("the type this pack is used at is not known; annotate it", pos)

    def report_waiting(self) -> None:
        """A requirement still waiting has a type nothing determined."""
        for waiter in self.waiting:
            if not waiter.optional:
                fail("a type here is not known yet; annotate it", waiter.pos)

    def report_undetermined_literals(self) -> None:
        for m in self.literals:
            if isinstance(prune(m), Meta):
                fail(f"{'a float' if m.kind == 'float' else 'an integer'} literal's type is not determined; write a suffix", m.pos)

    def check_brand_scopes(self) -> dict[int, C.Type]:
        """No brand escapes the scope that binds it. Many expressions share one type: each is zonked, and its
        brands found, once; the zonked types, by identity, are returned for `zonk_recorded`."""
        zonked: dict[int, C.Type] = {}
        brands: dict[int, set[str]] = {}
        for ty, _, _ in self.brand_checks:
            if id(ty) not in brands:
                zonked[id(ty)] = zonk(ty)
                brands[id(ty)] = free_brands(zonked[id(ty)])
        for ty, allowed, pos in self.brand_checks:
            escaped = brands[id(ty)] - allowed
            if escaped:
                fail(f"brand {self.infer.shown(C.Skolem(min(escaped)))} escapes its lexical scope", pos)
        return zonked

    def check_foreach_scopes(self) -> None:
        """No foreach item's type escapes the body that binds it."""
        for ty, open_binders in self.binder_checks:
            escaped = {b for b in free_names(zonk(ty)) if b in self.foreaches and b not in open_binders}
            if escaped:
                item, pos = self.foreaches[min(escaped)]
                fail(f"the type of foreach item {item} escapes its lexical scope", pos)

    def report_unwritten(self) -> None:
        for ty, what, pos in self.unwritten:
            if not ground(ty):
                fail(f"cannot infer the {what}", pos)

    def report_uninferred_arguments(self) -> None:
        for params, sub, owner, pos in self.instantiations:
            for p in params:
                if not ground(sub[p.name]):
                    argument = brand_name(p.name) if p.kind == C.BRAND else Surface((), {}).name(p.name)
                    fail(f"cannot infer the type argument {argument} of {owner}", pos)

    def check_formations(self) -> None:
        checked: set[int] = set()
        for ty, pos in self.formation_checks:
            if id(ty) not in checked:
                checked.add(id(ty))
                self.premises.check_formation(zonk(ty), pos)

    def check_foreach_captures(self) -> None:
        """A foreach body runs once for each component, so what it captures is Copy."""
        for name, ty, pos in self.capture_checks:
            if not self.types.is_copy(zonk(ty), self.kinds):
                fail(f"{name} is captured by a foreach body, which runs once for each component: a capture must be Copy", pos)

    def zonk_recorded(self, zonked: dict[int, C.Type]) -> None:
        """The types lowering reads, with every metavariable solved."""
        for e in self.recorded:
            e.ty = zonked[id(e.ty)] if id(e.ty) in zonked else zonk(e.ty)
            if isinstance(e, S.For):
                e.option = zonk(e.option)
                e.next_call.targs = tuple(zonk(t) for t in e.next_call.targs)
            if not isinstance(e, (S.Path, S.Call)) or e.call is None:
                continue
            call = e.call
            match call:
                case FnCall():
                    call.sub = {k: zonk(v) for k, v in call.sub.items()}
                case TraitCall():
                    call.targs = tuple(zonk(t) for t in call.targs)
                case TypedBuiltinCall():
                    call.target = zonk(call.target)

    # ---- the solver
    def wait(self, ready: Callable[[], bool], action: Callable[[], None], pos: Optional[Position] = None,
             produces: Sequence[C.Type] | Callable[[], set[Meta]] = ()) -> None:
        """Run `action()` once `ready()` holds; `produces`, the types (or a function giving the variables)
        the action determines."""
        made = produces if callable(produces) else (lambda: {m for t in produces for m in metas(t)}) if produces else None
        self.waiting.append(Waiter(ready, action, pos, made))
        self.solve()

    def later(self, ty: C.Type, action: Callable[[], None], pos: Optional[Position] = None,
              produces: Sequence[C.Type] = ()) -> None:
        """Run `action()` once the head of the type `ty` is known."""
        self.wait(lambda: not isinstance(prune(ty), Meta), action, pos, produces)

    def fits(self, actual: C.Type, expected: C.Type, pos: Optional[Position], *, flip: bool = False,
             failed: Optional[Callable[[], None]] = None) -> None:
        """Fits(actual, expected): a value of type `!` fits any type, and one of any other type is of the
        expected type. Decided once the actual type's head is known; `quiesce` settles it otherwise.
        `flip` unifies expected with actual, for the order a message names them in; `failed` reports a
        mismatch in place of the usual message."""
        def equal() -> None:
            a, b = (expected, actual) if flip else (actual, expected)
            if failed is None:
                self.unify(a, b, pos)
            elif unify(a, b):
                self.solve()
            else:
                failed()

        def known() -> None:
            if not diverges(actual):
                equal()
        if decided(actual):
            known()
            return
        self.waiting.append(Waiter(lambda: decided(actual), known, pos, settle=equal, subject=(actual,), expected=expected))
        self.solve()

    def joined(self, types: Sequence[C.Type], result: C.Type) -> None:
        """`result`, which each of `types` fits, is `!` when every one of them is: no value reaches it."""
        def known() -> None:
            if all(diverges(t) for t in types) and isinstance(prune(result), Meta):
                self.unify(result, C.Never())
        self.waiting.append(Waiter(lambda: all(decided(t) for t in types) or any(decided(t) and not diverges(t) for t in types),
                                   known, None, optional=True))
        self.solve()

    def diverging(self, outcomes: Sequence[C.Type], ty: C.Type, pos: Optional[Position]) -> C.Type:
        """The type of a block whose statements have types `outcomes` and whose tail has type `ty`: `!` if a
        statement has type `!`, else `ty`. A statement of a type not yet known is settled by `quiesce` as one
        that does not diverge."""
        if any(diverges(t) for t in outcomes):
            return C.Never()
        open_types = tuple(t for t in outcomes if not decided(t))
        if not open_types:
            return ty
        result = Meta()

        def known() -> None:
            self.unify(result, C.Never() if any(diverges(t) for t in open_types) else ty, pos)
        self.waiting.append(Waiter(lambda: any(diverges(t) for t in open_types) or all(decided(t) for t in open_types),
                                   known, pos, settle=lambda: self.unify(result, ty, pos), subject=open_types))
        self.solve()
        return result

    def quiesce(self) -> None:
        """Settle the Fits still waiting once the whole body is walked, in stages, solving after each:
        (1) only `!` fits `!`, so a Fits whose expected type is `!` makes its actual type `!`, to a fixed
        point; (2) every Fits whose actual type mentions no variable a waiting operation will determine
        unifies the two, all at once; (3) repeat from (1) while anything changes; (4) for a cycle, where
        none qualifies, every remaining Fits unifies its two types at once. A block that may diverge
        settles as a Fits does, as one that does not."""
        self.solve()
        while True:
            pending = [w for w in self.waiting if w.settle is not None]
            if not pending:
                return
            never = [w for w in pending if w.expected is not None and diverges(w.expected)]
            if never:
                self.settle(never)
                continue
            made = {m for w in self.waiting if w.produces is not None for m in w.produces()}
            free = [w for w in pending if not any(m in made for t in w.subject for m in metas(t))]
            self.settle(free or pending)

    def settle(self, chosen: list[Waiter]) -> None:
        """Settle every waiter of `chosen`, then solve."""
        self.waiting = [w for w in self.waiting if all(w is not c for c in chosen)]
        self.solving = True
        try:
            for waiter in chosen:
                assert waiter.settle is not None
                waiter.settle()
        finally:
            self.solving = False
        self.solve()

    def solve(self) -> None:
        """Drain ready actions; a nested call leaves its work to the active solver loop."""
        if self.solving:
            return
        self.solving = True
        try:
            progress = True
            while progress:
                # Each pass runs the waiters present when it began, in order; the others stay, in order,
                # followed by the ones added during the pass.
                pending, self.waiting, kept = self.waiting, [], []
                for item in pending:
                    if item.ready():
                        item.action()
                    else:
                        kept.append(item)
                progress = len(kept) < len(pending)
                self.waiting = kept + self.waiting
        finally:
            self.solving = False

    def unify(self, a: C.Type, b: C.Type, pos: Optional[Position] = None) -> None:
        if not unify(a, b):
            fail(self.mismatch(zonk(a), zonk(b)), pos)
        self.solve()

    def mismatch(self, a: C.Type, b: C.Type) -> str:
        """Why `a` and `b` failed to unify. Unification is symmetric and its callers pass the two sides in
        no fixed order, so the message names neither as the expected one. Types that differ only in brands
        are a brand mismatch, which says where a `let exists` opened each brand that differs."""
        surface = Surface((a, b), self.infer.origins)
        both = f"{surface.show(a)} and {surface.show(b)}"
        brands = brand_differences(a, b)
        if not brands:
            return f"type mismatch: {both}"
        opened = [label for label in brands if label in self.infer.origins and label not in surface.qualified]
        where = ", ".join(f"{surface.brand(label)}{' was opened' if k == 0 else ''} at "
                          f"{self.infer.origins[label][0]}:{self.infer.origins[label][1]}" for k, label in enumerate(opened))
        return f"brand mismatch: {both}" + (f"; {where}" if where else "")

    def coerce(self, actual: C.Type, expected: Optional[C.Type], pos: Optional[Position]) -> None:
        if expected is not None:
            self.fits(actual, expected, pos)

    def shape(self, ty: C.Type, pos: Optional[Position] = None) -> C.Type:
        """The structure of `ty`, needed now: a type still unknown is an error."""
        if isinstance(zonk(ty), Meta):
            self.solve()
        ty = zonk(ty)
        if isinstance(ty, Meta):
            fail("the type here is not known yet; annotate it", pos)
        # A type parameter, and a foreach whose rows one decides, has no shape here.
        if isinstance(ty, C.Named) and ty.name not in self.types.program.types or \
                isinstance(ty, C.Foreach) and not self.types.rows_fixed(ty.source, ty.indirect, self.kinds):
            return ty
        return self.types.shape(ty) if isinstance(ty, (C.Named, C.Foreach)) else ty

    # ---- premises
    def require_visible_shape(self, ty: C.Type, pos: Optional[Position]) -> None:
        """Check nominal authority at shape-using source operations, not type uses."""
        ty = zonk(ty)
        if isinstance(ty, C.Named) and ty.name in self.types.program.types:
            decl = self.types.program.types[ty.name]
            if not self.types.exposed(decl, self.module):
                fail(f"the shape of {ty.name} is not exposed here", pos)

    def require_copy(self, ty: C.Type, pos: Optional[Position], message: str = "type argument must satisfy Copy") -> None:
        def known() -> None:
            if not self.types.is_copy(zonk(ty), self.kinds):
                fail(message, pos)
        self.wait(lambda: ground(ty), known, pos)

    def require_parameter_kinds(self, params: Sequence[C.Param], sub: Mapping[str, C.Type], pos: Optional[Position]) -> None:
        for param in params:
            if param.kind == C.COPY:
                self.require_copy(sub[param.name], pos)

    def require(self, trait: str, args: Sequence[C.Type], pos: Optional[Position]) -> None:
        """Discharge a premise once its input arguments are known."""
        n = self.infer.inputs.get(trait, len(args))
        self.wait(lambda: all(ground(a) for a in args[:n]), lambda: self.discharge(trait, args, n, pos), pos,
                  lambda: produced(args, n))

    def discharge(self, trait: str, args: Sequence[C.Type], input_count: int, pos: Optional[Position]) -> None:
        """An assumption or a unique matching instance solves the output arguments."""
        if trait == "Exposed":
            source = zonk(args[0])
            if not self.types.exposure_available(source, self.module, self.kinds, self.assumptions):
                # Neither a foreach type nor a pointer to a sum is exposed by its shape.
                if isinstance(source, C.Foreach):
                    fail(FOREACH_OF_FOREACH, pos)
                if self.types.points_to_sum(source, self.kinds):
                    fail(POINTER_TO_SUM, pos)
                shown = self.infer.shown(source)
                fail(f"the shape of {shown} is not visible here: write `where Exposed[{shown}]`, "
                     "or expose its declaration to this module", pos)
            return
        if trait == "Sized":
            if not self.types.sized_available(zonk(args[0]), self.assumptions):
                fail("Sized requires an exact premise or a part whose size is not zero whatever the type parameters "
                     "are", pos)
            return
        if trait in ("Atomic", "AtomicInteger"):
            if not self.types.atomic_available(trait, zonk(args[0]), self.assumptions):
                shown = self.infer.shown(zonk(args[0]))
                fail(f"no instance of {trait}[{shown}]: " + ("an integer" if trait == "AtomicInteger" else
                     "an integer, bool or raw pointer") + " is needed", pos)
            return
        inputs = [zonk(a) for a in args[:input_count]]
        for p in self.assumptions:
            if p.trait == trait and len(p.args) == len(args) and all(equal(zonk(a), b) for a, b in zip(p.args[:input_count], inputs)):
                for a, b in zip(p.args[input_count:], args[input_count:]):
                    self.unify(a, b, pos)
                return
        found: list[tuple[InstanceSig, dict[str, C.Type]]] = []
        for inst in self.candidates(trait, inputs):
            sub = match_head(inst.params, inst.head[:input_count], inputs)
            if sub is not None and self.premises.copy_ok(inst, sub):
                found.append((inst, sub))
        if len(found) != 1:
            fail(f"{'no instance' if not found else 'several instances'} of {self.infer.spelled(trait, args)}", pos)
        inst, sub = found[0]
        for param in inst.params:
            sub.setdefault(param.name, Meta("brand" if param.kind == C.BRAND else "type"))
        for h, a in zip(inst.head, args):
            self.unify(subst(h, sub), a, pos)
        for premise in inst.premises:
            self.require(premise.trait, [subst(a, sub) for a in premise.args], pos)

    def instantiate(self, params: Sequence[C.Param], owner: str, pos: Optional[Position]) -> dict[str, C.Type]:
        """A fresh metavariable for each of `params`, the parameters of `owner` used at `pos`; each must be
        solved by the end of the body."""
        sub = instantiate(params)
        self.instantiations.append((tuple(params), sub, owner, pos))
        return sub

    # ---- scopes
    def record(self, expr: S.Expr, ty: C.Type) -> C.Type:
        expr.ty = ty
        self.check_brand_scope(ty, expr.pos)
        self.formation_checks.append((ty, expr.pos))
        self.recorded.append(expr)
        return ty

    def lang(self, item: str, pos: Optional[Position]) -> str:
        """The name of the lang item `item`, needed at `pos`."""
        try:
            return self.sigs.name(self.sigs.lang(item))
        except ResolveError as error:
            fail(error.message, pos)

    def lent_closure_local(self, name: str) -> bool:
        """Whether `name` is a local, and a closure lent to this function."""
        for level in reversed(self.scopes):
            if name in level.names:
                return level.names[name].closure
        return False

    def lookup(self, name: str, pos: Optional[Position]) -> Optional[Local]:
        """The local `name`, used at `pos`, at the field path `projection` is typing, if any."""
        chain, self.chain = self.chain or (), None
        for level in reversed(self.scopes):
            local = level.names.get(name)
            if local is not None:
                # Every closure it is used inside captures it: at the field path, while only lent closures lie
                # between that closure and the use; whole outside a by-value closure or foreach body, which
                # takes it whole.
                for frame in reversed(self.frames[local.depth + 1:]):
                    if local.closure and not frame.lent:
                        fail(f"{name} is a closure lent to this function, and only a closure lent to a call can "
                             "capture it", pos)
                    if all(l is not local for _, l, _ in frame.locals):
                        frame.locals.append((name, local, pos))
                    frame.paths.setdefault(local.id, set()).add(chain)
                    if not frame.lent:
                        chain = ()
                return local
        return None

    def bind(self, name: str, ty: C.Type, mutable: bool = False, rest: Optional[Bundle] = None,
             shared: bool = False) -> Local:
        self.check_brand_scope(ty, None)
        self.binder_checks.append((ty, self.open_binders))
        local = self.scopes[-1].names[name] = Local(ty, mutable, rest, len(self.frames) - 1, shared)
        return local

    def brand_sub(self) -> dict[str, C.Skolem]:
        return {name: C.Skolem(label) for level in self.scopes for name, label in level.brands.items()}

    def check_brand_scope(self, ty: C.Type, pos: Optional[Position]) -> None:
        # Check after solving: an outer metavariable may acquire a local brand later.
        allowed = {p.name for p in self.sig.params if p.kind == C.BRAND} | {"static"}
        allowed.update(label for level in self.scopes for label in level.brands.values())
        self.brand_checks.append((ty, allowed, pos))

    def type(self, type_expr: S.Type) -> C.Type:
        scope = Scope({p.name: p.kind for p in self.sig.params if p.kind != C.BRAND},
                      {p.name for p in self.sig.params if p.kind == C.BRAND} | set(self.brand_sub()))
        # a foreach binder as written names the binder of its own `foreach`
        binders = {made_from(b): C.Named(b) for b in self.open_binders if made_from(b)}
        return subst(self.sigs.type(type_expr, scope), {**binders, **self.brand_sub()})

    # ---- statements
    def block(self, block: S.Block) -> C.Type:
        self.scopes.append(Level())
        try:
            outcomes = [t for t in map(self.stmt, block.stmts) if t is not None]
            # A block diverges after a statement that diverges, its tail checked all the same.
            ty = self.expr(block.tail) if block.tail is not None else C.UNIT
            ty = self.diverging(outcomes, ty, block.pos)
        finally:
            self.scopes.pop()
        return self.record(block, ty)

    def stmt(self, stmt: S.Statement) -> Optional[C.Type]:
        """Type one statement; the type that, if `!`, makes it one that cannot complete normally."""
        match stmt:
            case S.Let(brands=brands) if brands:
                self.let_exists(stmt)
            case S.Let(pattern=pattern, type=ty, value=value, pos=pos):
                want = self.type(ty) if ty is not None else None
                got = self.check(value, want)
                self.pattern(pattern, want or got, pos, stmt.mutable)
                return got
            case S.Const(name=name, type=ty, value=value):
                want = self.type(ty)
                stmt.folded = self.sigs.typed(name, value, want, self.module)
                stmt.binder = self.bind(name, want).id
            case S.Assign(target=target, value=value):
                return self.check(value, self.place_type(target, assign=True))
            case S.ExprStmt(value=value):
                return self.expr(value)
            case _:
                assert_never(stmt)
        return None

    def let_exists(self, stmt: S.Let) -> None:
        """The brands it opens come from what it writes; the package's type, once known, gives the payload."""
        value = self.expr(stmt.value)
        form = "var exists" if stmt.mutable else "let exists"
        names = tuple(b[1:] for b in stmt.brands)
        if len(set(names)) != len(names):
            fail("an existential opening repeats a brand name", stmt.pos)
        in_scope = {p.name for p in self.sig.params if p.kind == C.BRAND} | {"static"} | set(self.brand_sub())
        for name in names:
            if name in in_scope:
                fail(f"{form} '{name} reuses a brand already in scope", stmt.pos)
        labels = stmt.opened_brands = tuple(f"{name}#open{next(_ids)}" for name in names)
        if stmt.pos is not None:
            self.infer.origins.update((label, stmt.pos) for label in labels)
        self.scopes[-1].brands.update(zip(names, labels))
        payload = Meta()

        def known() -> None:
            package = self.shape(value, stmt.pos)
            if not isinstance(package, C.Exists) or len(package.binders) != len(labels):
                fail(f"{form} opens {counted(len(labels), 'brand')} of {self.infer.shown(zonk(package))}", stmt.pos)
            self.unify(payload, subst(package.body, {b: C.Skolem(l) for b, l in zip(package.binders, labels)}), stmt.pos)
        self.later(value, known, stmt.pos, (payload,))
        if stmt.type is not None:
            self.unify(payload, self.type(stmt.type), stmt.pos)
        self.pattern(stmt.pattern, payload, stmt.pos, stmt.mutable)

    def pattern(self, pattern: S.Pattern, ty: C.Type, pos: Optional[Position], mutable: bool = False) -> None:
        pattern.ty = ty
        self.recorded.append(pattern)
        match pattern:
            case S.PBind(name=name):
                pattern.binder = self.bind(name, ty, mutable).id
            case S.PTuple(elems=elems) | S.PArray(elems=elems):
                types = [Meta() for _ in elems]          # the names are bound now, their types related when known

                def known() -> None:
                    self.require_visible_shape(ty, pos)
                    match pattern, self.shape(ty, pos):
                        case S.PTuple(), C.Tuple(elems=actual) if len(actual) == len(elems):
                            pass
                        case S.PArray(), C.Array(elem=elem, length=length) if length == len(elems):
                            actual = (elem,) * length
                        case _:
                            fail(f"pattern does not match {self.infer.shown(zonk(ty))}", pos)
                    for t, a in zip(types, actual):
                        self.unify(t, a, pos)
                self.later(ty, known, pos, types)
                for q, t in zip(elems, types):
                    self.pattern(q, t, pos, mutable)
            case S.PStruct(fields=pfields, rest=rest):
                field_types, bundle = {name: Meta() for name, _ in pfields}, Bundle()

                def known() -> None:
                    self.require_visible_shape(ty, pos)
                    s = self.shape(ty, pos)
                    if not isinstance(s, C.Struct):
                        fail(f"a struct pattern needs a struct, not {self.infer.shown(zonk(ty))}", pos)
                    fields = dict(s.fields)
                    for name, t in field_types.items():
                        if name not in fields:
                            fail(f"no field {name}", pos)
                        self.unify(t, fields[name], pos)
                    bundle.types.update({n: t for n, t in s.fields if n not in field_types})
                    bundle.filled = True
                self.later(ty, known, pos, list(field_types.values()))
                for name, q in pfields:
                    self.pattern(q, field_types[name], pos, mutable)
                if rest:
                    pattern.rest_id = self.bind(rest, C.UNIT, rest=bundle).id

    # ---- expressions
    def check(self, expr: S.Expr, expected: Optional[C.Type]) -> C.Type:
        ty = self.expr(expr)
        self.coerce(ty, expected, expr.pos)
        return ty

    def expr(self, expr: S.Expr) -> C.Type:
        return self.record(expr, self.infer_expr(expr))

    def infer_expr(self, expr: S.Expr) -> C.Type:
        match expr:
            case S.While(): return self.expr_while(expr)
            case S.Break(): return self.leave_or_repeat("break", expr.pos)
            case S.Continue(): return self.leave_or_repeat("continue", expr.pos)
            case S.If(): return self.expr_if(expr)
            case S.Binop(): return self.expr_binop(expr)
            case S.Unary(op=op) if op in {"unsafe", "-", "!", "*"}: return self.expr_prefix(expr)
            case S.UnsafeStore(): return self.expr_unsafe_store(expr)
            case S.Lit(): return self.expr_lit(expr)
            case S.FStr(): fail("an f-string is a closure lent to a call: pass it as an argument, out.writef(f\"...\")", expr.pos)
            case S.Path(): return self.expr_path(expr)
            case S.Tuple(): return self.expr_tuple(expr)
            case S.Array(): return self.expr_array(expr)
            case S.StructLit(): return self.expr_struct_lit(expr)
            case S.ForeachLit(): return self.expr_foreach_lit(expr)
            case S.Block(): return self.expr_block(expr)
            case S.For(): return self.expr_for(expr)
            case S.Return(): return self.expr_return(expr)
            case S.Match(): return self.expr_match(expr)
            case S.Closure(): return self.expr_closure(expr)
            case S.Pack(): return self.expr_pack(expr)
            case S.Foreach(): return self.expr_foreach(expr)
            case S.Cast(): return self.expr_cast(expr)
            case S.Unary(): return self.expr_unary(expr)
            case S.Field(): return self.expr_field(expr)
            case S.Index(): return self.expr_field(expr)
            case S.Try(): return self.expr_try(expr)
            case S.Call(): return self.expr_call(expr)
        assert_never(expr)

    def expr_while(self, expr: S.While) -> C.Type:
        cond = self.expr(expr.cond)
        self.loops[-1] += 1       # the body's, not the condition's: a `break` there leaves this loop
        ty = self.apply(((expr.cond, "bool"), (expr.body, "()")), "()", expr.pos, first=cond)
        self.loops[-1] -= 1
        return ty

    def leave_or_repeat(self, word: str, pos: Optional[Position]) -> C.Type:
        """`break` or `continue`, which only a loop's body holds."""
        if not self.loops[-1]:
            fail(f"a `{word}` is outside the body of any loop of its function", pos)
        return C.Never()

    def expr_if(self, expr: S.If) -> C.Type:
        """Without `else`, the block is of type ()."""
        if expr.other is not None:
            return self.apply(((expr.cond, "bool"), (expr.then, "t"), (expr.other, "t")), "t", expr.pos)
        self.apply(((expr.cond, "bool"),), "()", expr.pos)
        then = self.expr(expr.then)
        self.fits(then, C.UNIT, expr.pos, failed=lambda: fail(
            f"an `if` without `else` has type (), but its block has type {self.infer.shown(zonk(then))}", expr.pos))
        return C.UNIT

    def expr_prefix(self, expr: S.Unary) -> C.Type:
        """`unsafe e`, `-e`, `!e` and `*p`; the lends are `expr_unary`'s."""
        op = expr.op
        result = self.apply(((expr.operand, "*t" if op == "*" else "t"),), "t", expr.pos)
        if op in {"-", "!"}:
            self.require_primitive(op, expr.operand.ty, expr.pos, unary=True)
        return result

    def expr_unsafe_store(self, expr: S.UnsafeStore) -> C.Type:
        return self.apply(((expr.pointer, "*t"), (expr.value, "t")), "()", expr.pos)

    def require_primitive(self, op: str, operand: C.Type, pos: Optional[Position], *, unary: bool = False) -> None:
        """Primitive applicability waits for inference, without unfolding nominal types."""
        if isinstance(prune(operand), C.Never):
            return  # No operand value reaches this operation.

        def known() -> None:
            ty = zonk(operand)
            if isinstance(ty, C.Never):
                return
            name = ty.name if isinstance(ty, C.Prim) else None
            integer, numeric = name in INTS, name in INTS | FLOATS
            if unary:
                valid = numeric if op == "-" else integer or ty == C.BOOL
            elif op in {"==", "!="}:
                valid = isinstance(ty, (C.Prim, C.Ptr, C.NonNull))
            elif op in {"%", "&", "|", "^", "<<", ">>"}:
                valid = integer
            else:
                valid = numeric
            if not valid:
                fail(f"operator {op} is not defined for {self.infer.shown(ty)}", pos)

        self.later(operand, known, pos)

    def expr_binop(self, expr: S.Binop) -> C.Type:
        """A chain `a + b - c ...` nests to the left; its links are inferred by a loop, innermost first,
        rather than by recursion."""
        chain = [expr]
        while isinstance(chain[-1].left, S.Binop):
            chain.append(chain[-1].left)
        left = self.expr(chain[-1].left)
        for link in reversed(chain[1:]):
            left = self.record(link, self.binop(link, left))
        return self.binop(expr, left)

    def binop(self, expr: S.Binop, left: C.Type) -> C.Type:
        """`expr`, whose left operand has the type `left` already."""
        if expr.op in {"&&", "||"}:
            return self.apply(((expr.left, "bool"), (expr.right, "bool")), "bool", expr.pos, left)
        assert expr.op in COMPARE | ARITH
        variables: dict[str, C.Type] = {}
        result = self.apply(((expr.left, "t"), (expr.right, "t")), "bool" if expr.op in COMPARE else "t", expr.pos, left,
                            variables)
        self.require_primitive(expr.op, variables["t"], expr.pos)
        return result

    def apply(self, premises: Sequence[tuple[S.Expr, str]], result: str, pos: Optional[Position],
              first: Optional[C.Type] = None, variables: Optional[dict[str, C.Type]] = None) -> C.Type:
        """Each premise pairs an expression with a type pattern; variables are shared by the rule, and given
        in `variables`. `first`, if given, is the first premise's type, inferred already. A child fits its
        pattern; a variable only children that diverge feed is `!`."""
        variables = {} if variables is None else variables
        feeds: dict[str, list[C.Type]] = {}

        def pattern(pattern_text: str) -> C.Type:
            if pattern_text.startswith("*"):
                return C.Ptr(pattern(pattern_text[1:]))
            return CONSTANTS.get(pattern_text) or variables.setdefault(pattern_text, Meta())
        for n, (child, p) in enumerate(premises):
            got = first if n == 0 and first is not None else self.expr(child)
            self.fits(got, pattern(p), pos)
            if p.lstrip("*") in variables:
                feeds.setdefault(p.lstrip("*"), []).append(got)
        for name, types in feeds.items():
            self.joined(types, variables[name])
        return pattern(result)

    def expr_lit(self, expr: S.Lit) -> C.Type:
        match expr:
            case S.Lit(kind="int", suffix=None):
                m = Meta("int")
                m.pos = expr.pos
                self.literals.append(m)
                return m
            case S.Lit(kind="int" | "float", suffix=suffix) if suffix:
                return C.Prim(suffix)
            case S.Lit(kind="float"):
                m = Meta("float")
                m.pos = expr.pos
                self.literals.append(m)
                return m
            case S.Lit(kind="bool"):
                return C.BOOL
        return self.static_str(expr.pos)

    def expr_fstring(self, expr: S.FStr, writer: C.Type, context: C.Type) -> C.Type:
        """Each `{x}` of the f-string needs `Format[X, W, C]`, for `W` the `writer` it is written into and `C`
        the `context` lent to it (`()` but for `writef(&cx, f"...")`), but one of type `Str['static]`, which is
        written as the text around it is, by `write_static`. An `{f}` that names a closure lent to this
        function is called instead, `f(&cx, w)`: it writes into the writer."""
        for index, part in enumerate(expr.parts):
            if isinstance(part, str):
                continue
            if isinstance(part, S.Path) and len(part.segments) == 1 and self.lent_closure_local(part.segments[0][0]):
                expr.calls[index] = self.fstring_call(part, writer, context)
                continue
            lent = isinstance(part, S.Unary) and part.op in S.LENDS
            if isinstance(part, S.Unary) and part.op == "&mut":
                fail("an f-string lends what it formats shared: {&x}", part.pos)
            operand = part.operand if isinstance(part, S.Unary) and lent else part
            if lent and not self.is_place(operand):
                fail("{&x} in an f-string lends a place; write {e} to format a value", part.pos)
            value = self.place_type(operand, lend="&") if lent else self.expr(operand)
            self.wait(partial(ground, value), partial(self.placeholder, expr, index, value, writer, context, part.pos), part.pos)
        return writer

    def fstring_call(self, part: S.Path, writer: C.Type, context: C.Type) -> str:
        """The `{f}` part of an f-string that names a closure lent to this function, called `f(&cx, w)`: it
        takes the context lent shared and the writer, and returns the writer. The mode `f` lends its
        environment in."""
        name = part.segments[0][0]
        code = C.lent_code(zonk(self.place_type(part)))
        if code is None or len(code.params) != 3 or code.places - {0} != {1} or 1 not in code.shared:
            fail(f"{{{name}}} in an f-string is called {name}(&cx, out): it takes the context lent & and the writer, "
                 f"and returns the writer", part.pos)
        mode = "&" if 0 in code.shared else "&mut"
        self.place_type(part, lend=mode)
        self.unify(code.params[1], context, part.pos)
        self.unify(code.params[2], writer, part.pos)
        self.unify(code.ret, writer, part.pos)
        return mode

    def placeholder(self, expr: S.FStr, index: int, value: C.Type, writer: C.Type, context: C.Type,
                    pos: Optional[Position]) -> None:
        """The `{x}` part `index` of `expr`, once its type is known: written as text when it is a
        `Str['static]`, else through `Format`."""
        if equal(zonk(value), self.static_str(pos)):
            expr.static_parts.add(index)
        else:
            self.require(self.lang("Format", pos), [value, writer, context], pos)

    def static_str(self, pos: Optional[Position]) -> C.Type:
        """`Str['static]`, the type of a string literal."""
        return C.Named(self.lang("Str", pos), (C.Skolem("static"),))

    def fstring_body(self, expr: S.Call, string: S.FStr) -> C.Type:
        """The body of the closure an f-string argument is, `writef(&cx, f"...")` with the closure's
        parameters: the place `cx` is lent shared to each `{x}`'s `Format`, so each may read through it."""
        lent, out_expr = expr.args
        assert isinstance(lent, S.Unary)
        place = lent.operand
        context = self.place_type(place, lend="&")
        out = self.expr(out_expr)
        self.require(self.lang("Write", expr.pos), [out], expr.pos)
        self.record(string, self.expr_fstring(string, out, context))
        expr.call = FStringWrite(string, place)
        return out

    def expr_path(self, expr: S.Path) -> C.Type:
        ref = expr.ref
        match ref:
            case ("local", name):
                local = self.lookup(name, expr.pos)
                if local is None:
                    fail(f"unknown local {name}", expr.pos)
                if local.rest is not None:
                    fail(f"{name} is a ..rest bundle, not a value", expr.pos)
                if local.closure:
                    fail(LENT_CLOSURE_USE.format(name=name), expr.pos)
                expr.binder = local.id
                return local.type
            case ("decl", Decl(kind="const") as decl):
                if any(args for _, args in expr.segments):
                    fail("constant paths take no type arguments", expr.pos)
                expr.folded = self.sigs.const(decl)
                assert expr.folded[2] is not None
                return expr.folded[2]
            case ("decl", Decl(kind="fn" | "method" | "extern") as decl):
                return self.function_value(expr, self.sigs.sigs[decl])
            case ("variant", enum_decl, name):
                return self.variant(expr, enum_decl, name, None)
        fail(f"{'::'.join(expr.names)} is not a value", expr.pos)

    def function_value(self, expr: S.Path, sig: Sig) -> C.Type:
        """A named function keeps its declared parameter modes and result type. A function value
        quantifies nothing: every parameter, brands included, is instantiated at the occurrence, written
        or inferred from how the value is used."""
        sub = self.instantiate(sig.params, expr.names[-1], expr.pos)
        self.explicit_args(expr, sig, sub)
        expr.call = FnCall(sig, sub)
        self.require_signature(sig, sub, expr.pos)
        if any(C.lent_code(t) is not None for k, t in enumerate(sig.ptypes) if k in sig.places):
            fail(f"{expr.names[-1]} takes a lent closure, so it is called, not taken as a value", expr.pos)
        return C.Fn(tuple(subst(t, sub) for t in sig.ptypes), subst(sig.ret, sub), sig.unsafe, sig.places, sig.shared)

    def explicit_args(self, path: S.Path, sig: Sig, sub: dict[str, C.Type]) -> None:
        """Type arguments written on a callee path: on its last segment, the function's own and no others;
        on the type segment of `Type[A]::f`, its impl's."""
        segments, decl = path.segments, sig.decl
        own = segments[-1][1]
        for index, (_, args) in enumerate(segments[:-1]):
            if args and not (index == len(segments) - 2 and decl is not None and decl.kind == "method"):
                fail("function type arguments cannot appear on a namespace", path.pos)
        impl_params = len(decl.impl.forall.params + decl.impl.forall.determined) \
            if decl is not None and decl.kind == "method" and decl.impl is not None and decl.impl.forall else 0
        if own:
            # The function's own parameters only: an impl's are written on its type, `Type[A]::f`, and the
            # environments of its closure parameters, last, are never written.
            mine = sig.params[impl_params:len(sig.params) - sig.implicit]
            if len(mine) != len(own):
                fail(f"{segments[-1][0]} takes {counted(len(mine), 'type argument')}", path.pos)
            for p, a in zip(mine, own):
                if not isinstance(a, S.TIgnored) and p.name in sub:
                    self.unify(sub[p.name], self.type(a), path.pos)
        if path.qualifier is not None:
            assert decl is not None and decl.kind == "method" and decl.impl is not None
            self.through_alias(path, path.qualifier, decl, sub)
        elif len(segments) >= 2 and segments[-2][1] and decl is not None and decl.kind == "method":
            assert decl.impl is not None
            target = self.sigs.type(decl.impl.type, self.sigs.forall(decl.impl.forall, Scope())[2])
            if not isinstance(target, C.Named):
                fail("type arguments on a method path need a named impl target", path.pos)
            owner = self.r.lookup(self.module, path.names[:-1], path.pos)
            if not isinstance(owner, Decl) or self.sigs.name(owner) != target.name:
                fail("method type arguments belong on the impl type, not a namespace", path.pos)
            if len(segments[-2][1]) != len(target.args):
                fail(f"the impl type qualifier takes {counted(len(target.args), 'type argument')}", path.pos)
            # Each argument written, `_` where inference fills one in.
            instantiated = subst(target, sub)
            assert isinstance(instantiated, C.Named)
            for t, a in zip(instantiated.args, segments[-2][1]):
                if not isinstance(a, S.TIgnored):
                    self.unify(t, self.type(a), path.pos)

    def through_alias(self, path: S.Path, alias: Decl, decl: Decl, sub: dict[str, C.Type]) -> None:
        """A method named through the type alias `alias`, `Twins[u8]::make` or `Twins::make`: the alias's body,
        at the arguments written on it or at fresh ones, is the method's impl target."""
        assert decl.impl is not None
        params, body = self.sigs.alias(alias)
        written = path.segments[-2][1]
        if written and len(written) != len(params):
            fail(f"{alias.name} takes {counted(len(params), 'type argument')}, got {len(written)}", path.pos)
        args = self.instantiate(params, alias.name, path.pos)
        for p, a in zip(params, written):
            if not isinstance(a, S.TIgnored):
                self.unify(args[p.name], self.type(a), path.pos)
        head = decl.impl.type
        owner = self.r.lookup(decl.module, head.path) if isinstance(head, S.TName) and not head.args else None
        if isinstance(owner, Decl) and owner.kind in ("struct", "enum", "tuple") \
                and self.sigs.types[self.sigs.name(owner)].params:
            assert isinstance(head, S.TName)
            fail(f"{decl.name} is declared in an impl of the bare name {head.path[-1]}, which gives its type no "
                 f"arguments, so type alias {alias.name} cannot name it", path.pos)
        target = self.sigs.type(head, self.sigs.forall(decl.impl.forall, Scope())[2])
        self.unify(subst(target, sub), subst(body, args), path.pos)

    def path_arguments(self, path: S.Path, declaration: Decl, *, member: bool = False) -> tuple[S.Type, ...]:
        """Arguments belong on the declaration name, before a variant/method if present."""
        owner = len(path.segments) - (2 if member else 1)
        for index, (_, args) in enumerate(path.segments):
            if args and index != owner:
                fail(f"type arguments belong on {declaration.name}, not a namespace or member", path.pos)
        written = path.segments[owner][1] if owner >= 0 else ()
        if member and written and self.r.lookup(self.module, path.names[:-1], path.pos) is not declaration:
            fail(f"type arguments belong on {declaration.name}, not a namespace", path.pos)
        return written

    def construct(self, expr: S.Expr, decl: Decl, written: Sequence[S.Type]) -> tuple[C.TypeDecl, dict[str, C.Type], C.Named]:
        """The type a struct, tuple or enum is built at: its parameters instantiated, and any written ones applied."""
        td = self.sigs.types[self.sigs.name(decl)]
        self.require_visible_shape(C.Named(td.name), expr.pos)
        # None or all, `_` where inference fills one in.
        if written and len(written) != len(td.params):
            fail(f"{td.name} takes {counted(len(td.params), 'type argument')}, got {len(written)}", expr.pos)
        sub = self.instantiate(td.params, Surface((), {}, (td.name,)).name(td.name), expr.pos)
        for p, a in zip(td.params, written):
            if not isinstance(a, S.TIgnored):
                self.unify(sub[p.name], self.type(a), expr.pos)
        self.require_parameter_kinds(td.params, sub, expr.pos)
        return td, sub, C.Named(td.name, tuple(sub[p.name] for p in td.params))

    def variant(self, expr: S.Path, enum_decl: Decl, name: str, payload_args: Optional[tuple[S.Expr, ...]]) -> C.Type:
        enum, sub, result = self.construct(expr, enum_decl, self.path_arguments(expr, enum_decl, member=True))
        assert isinstance(enum.body, C.Enum)
        payload = subst(dict(enum.body.variants)[name], sub)
        expr.call = VariantCall(name)
        if payload_args is None:
            if payload != C.UNIT:
                fail(f"variant {name} carries a payload", expr.pos)
        elif len(payload_args) == 1:
            self.check(payload_args[0], payload)
        elif isinstance(payload, C.Tuple) and len(payload.elems) == len(payload_args):
            for a, t in zip(payload_args, payload.elems):
                self.check(a, t)
        else:
            fail(f"variant {name} takes one payload", expr.pos)
        return result

    def expr_tuple(self, expr: S.Tuple) -> C.Type:
        return C.Tuple(tuple(self.expr(x) for x in expr.elems))

    def expr_array(self, expr: S.Array) -> C.Type:
        if not expr.elems:
            fail("an array has at least one element", expr.pos)
        elem = Meta()
        for x in expr.elems:
            self.check(x, elem)
        if not expr.fill:
            return C.Array(elem, len(expr.elems))
        result = Meta()           # `[x, ..]` gets its length from the type it is used at

        def fill() -> None:
            want = self.shape(result, expr.pos)
            if not isinstance(want, C.Array):
                fail("an array literal with `..` needs its length from the expected type", expr.pos)
            self.unify(elem, want.elem, expr.pos)
        self.later(result, fill, expr.pos)
        return result

    def expr_foreach_lit(self, expr: S.ForeachLit) -> C.Type:
        """A value built at the `foreach` type written before it. Its rows must be fixed where the literal is:
        a source a type parameter decides has no components here."""
        ty = self.type(expr.type)
        if not isinstance(ty, C.Foreach):
            fail("a parenthesised type before `.{` or `.(` is a `foreach` type", expr.pos)
        if not self.types.rows_fixed(ty.source, ty.indirect, self.kinds):
            fail(f"the components of {self.infer.shown(ty)} are not known here: a type parameter decides its "
                 "source's shape", expr.pos)
        shape = self.types.shape(ty)
        if expr.elems is not None:
            if not isinstance(shape, C.Tuple):
                fail(f"{self.infer.shown(ty)} is not tuple-shaped; build it with `.{{ .. }}`", expr.pos)
            if len(shape.elems) != len(expr.elems):
                fail(f"{self.infer.shown(ty)} has {len(shape.elems)} components, given {len(expr.elems)}", expr.pos)
            for x, want in zip(expr.elems, shape.elems):
                self.check(x, want)
            return ty
        assert expr.fields is not None
        if not isinstance(shape, C.Struct):
            fail(f"{self.infer.shown(ty)} is not struct-shaped; build it with `.( .. )`", expr.pos)
        fields = dict(shape.fields)
        given: set[str] = set()
        expr.field_ids = {}
        for name, value in expr.fields:
            if name not in fields or name in given:
                fail(f"field {name} is unknown or given twice", expr.pos)
            given.add(name)
            if value is not None:
                self.check(value, fields[name])
                continue
            local = self.lookup(name, expr.pos)
            if local is None:
                fail(f"unknown local {name}", expr.pos)
            expr.field_ids[name] = local.id
            self.unify(local.type, fields[name], expr.pos)
        if given != set(fields):
            missing = sorted(set(fields) - given)
            fail(f"missing field{'s' if len(missing) > 1 else ''} {listed(missing)}", expr.pos)
        return ty

    def expr_struct_lit(self, expr: S.StructLit) -> C.Type:
        ref = expr.path.ref
        assert ref is not None and ref[0] == "decl"
        td, sub, result = self.construct(expr, ref[1], self.path_arguments(expr.path, ref[1]))
        assert isinstance(td.body, C.Struct)
        fields = {n: subst(t, sub) for n, t in td.body.fields}
        given: set[str] = set()
        expr.field_ids = {}
        for name, value in expr.fields:
            if name not in fields or name in given:
                fail(f"field {name} is unknown or given twice", expr.pos)
            given.add(name)
            if value is not None:
                self.check(value, fields[name])
                continue
            local = self.lookup(name, expr.pos)
            if local is None:
                fail(f"unknown local {name}", expr.pos)
            expr.field_ids[name] = local.id
            self.unify(local.type, fields[name], expr.pos)
        if expr.spread:
            rest = self.lookup(expr.spread, expr.pos)
            if rest is None or rest.rest is None:
                fail(f"{expr.spread} is not a ..rest bundle", expr.pos)
            expr.spread_id = rest.id
            bundle = rest.rest

            def spread() -> None:
                for name in [n for n in fields if n not in given]:
                    if name not in bundle.types:
                        fail(f"..{expr.spread} has no field {name}", expr.pos)
                    self.unify(bundle.types[name], fields[name], expr.pos)
            self.wait(lambda: bundle.filled, spread, expr.pos)
        elif given != set(fields):
            missing = sorted(set(fields) - given)
            fail(f"missing field{'s' if len(missing) > 1 else ''} {listed(missing)}", expr.pos)
        return result

    def expr_block(self, expr: S.Block) -> C.Type:
        return self.block(expr)

    def expr_for(self, expr: S.For) -> C.Type:
        iterator = expr.iterator
        if not (isinstance(iterator, S.Unary) and iterator.op == "&mut"):
            fail("a for loop lends its iterator: `for x in @it`", expr.pos)
        if not self.is_place(iterator.operand):
            fail("a for loop lends its iterator from a place: bind it, then `for x in @it`", expr.pos)
        it, item = self.place_type(iterator.operand, lend="&mut"), Meta()
        expr.next_call = TraitCall(self.lang("Iterate", expr.pos), "next", (it, item))
        self.require(expr.next_call.trait, expr.next_call.targs, expr.pos)
        expr.option = C.Named(self.lang("Option", expr.pos), (item,))
        self.require_visible_shape(expr.option, expr.pos)
        self.scopes.append(Level())
        expr.binder = self.bind(expr.name, item).id
        self.loops[-1] += 1
        self.check(expr.body, C.UNIT)
        self.loops[-1] -= 1
        self.scopes.pop()
        return C.UNIT

    def expr_return(self, expr: S.Return) -> C.Type:
        if expr.value is not None:
            self.check(expr.value, self.returns[-1])
        else:
            self.coerce(C.UNIT, self.returns[-1], expr.pos)
        return C.Never()

    def expr_match(self, expr: S.Match) -> C.Type:
        scrutinee = expr.scrutinee
        expr.lent = isinstance(scrutinee, S.Unary) and scrutinee.op in S.LENDS and self.is_place(scrutinee.operand)
        exclusive = expr.lent and isinstance(scrutinee, S.Unary) and scrutinee.op == "&mut"
        if expr.lent:
            assert isinstance(scrutinee, S.Unary)
            ty = self.place_type(scrutinee.operand, lend=scrutinee.op)
        else:
            ty = self.expr(scrutinee)
        self.later(ty, lambda: self.require_visible_shape(ty, expr.pos), expr.pos)
        if not expr.arms:
            return C.Never()
        result, arms = Meta(), []
        for arm in expr.arms:
            self.scopes.append(Level())
            for case in arm.cases:
                self.case(case, ty, expr.lent, len(arm.cases) == 1, expr.pos, exclusive)
            arm_ty = self.expr(arm.body)
            self.scopes.pop()
            self.fits(arm_ty, result, arm.pos, flip=True)
            arms.append(arm_ty)
        self.joined(arms, result)
        return result

    def case(self, case: S.Case, ty: C.Type, lent: bool, alone: bool, pos: Optional[Position],
             exclusive: bool = False) -> None:
        if case.kind == "wild":
            return
        if case.kind == "value":
            # A suffix types an endpoint as it types the literal in an expression: `999u8` is a u8, and
            # does not fit it.
            for end in (case.low, case.high):
                if end is not None and end.suffix:
                    at = end.pos or case.pos or pos
                    if end.suffix in INTS and not valid_literal(C.Prim(end.suffix), str(end.value)):
                        fail(f"literal {end.value} does not fit {end.suffix}", at)
                    self.unify(C.Prim(end.suffix), ty, at)

            def integer() -> None:
                s = self.shape(ty, pos)
                if not (isinstance(s, C.Prim) and s.name in INTS):
                    fail("value patterns need an integer scrutinee", pos)
            self.later(ty, integer, pos)
            return
        assert case.path is not None
        ref = case.path.ref
        if ref is None:                         # a bare label: a variant of the scrutinee's sum, once it is known
            name = case.path.names[0]
            payload: C.Type = Meta()

            def variant() -> None:
                shape = self.shape(ty, pos)
                variants = dict(shape.variants) if isinstance(shape, C.Enum) else {}
                if name not in variants:
                    fail(f"{self.infer.shown(zonk(ty))} has no variant {name}", case.pos or pos)
                self.unify(payload, variants[name], pos)
            self.later(ty, variant, pos, (payload,))
        else:
            assert ref[0] == "variant"
            _, enum_decl, name = ref
            enum, sub, scrutinee = self.construct(case.path, enum_decl, self.path_arguments(case.path, enum_decl, member=True))
            self.unify(scrutinee, ty, pos)
            assert isinstance(enum.body, C.Enum)
            payload = subst(dict(enum.body.variants)[name], sub)
        case.ty, case.label = payload, name
        self.recorded.append(case)
        case.binder_ids, binders = [], case.binders
        if binders is None:
            return
        if not alone:
            fail("a grouped arm binds no payload", pos)
        types = [payload] if len(binders) == 1 else [Meta() for _ in binders]
        if len(binders) > 1:                    # several binders: the payload's tuple, once it is known
            def elements() -> None:
                carried = self.shape(payload, pos)
                if not (isinstance(carried, C.Tuple) and len(carried.elems) == len(binders)):
                    fail(f"variant {name} does not carry {counted(len(binders), 'value')}", pos)
                for t, e in zip(types, carried.elems):
                    self.unify(t, e, pos)
            self.later(payload, elements, pos, types)
        case.binder_ids = [None if b == "_" else self.bind(b, t, mutable=exclusive).id for b, t in zip(binders, types)]

    def expr_closure(self, expr: S.Closure, lent: str = "") -> C.Type:
        params = [self.type(t) if t is not None else Meta() for _, _, t in expr.params]
        self.unwritten += [(ty, f"type of closure parameter {name}", expr.pos) for (_, name, t), ty in zip(expr.params, params) if t is None]
        ret = self.type(expr.ret) if expr.ret is not None else Meta()
        if expr.ret is None:
            self.unwritten.append((ret, "return type of the closure", expr.pos))
        places = frozenset(k + 1 for k, (lend, _, _) in enumerate(expr.params) if lend)
        shared = frozenset(k + 1 for k, (lend, _, _) in enumerate(expr.params) if lend == "&")
        frame = Frame(lent=lent)
        self.frames.append(frame)
        self.scopes.append(Level())
        expr.param_ids = [self.bind(name, ty, mutable=lend == "&mut", shared=lend == "&").id
                          for (lend, name, _), ty in zip(expr.params, params)]
        self.returns.append(ret)
        self.loops.append(0)
        self.check(expr.body, ret)
        self.loops.pop()
        self.returns.pop()
        self.scopes.pop()
        self.frames.pop()
        expr.captures = tuple(Capture(name, local.id, path) for name, local, _ in frame.locals
                              for path in (covering(frame.paths.get(local.id, set())) if lent else [()]))
        if frame.locals and not lent and not expr.argument:
            fail("a closure that captures is written where it is passed, as a call argument; "
                 "it cannot be bound, stored or returned", expr.pos)
        expr.changed = frozenset(frame.changed)
        if lent == "&mut":
            # Every capture is lent `&mut` with the environment, but a Copy one the body only reads: that
            # one goes in as a copy.
            for name, local, pos in frame.locals:
                if local.id not in frame.changed and not local.mutable:
                    self.mutable_capture(name, local, pos)
        env = C.Tuple(tuple(l.type for _, l, _ in frame.locals))
        closure = C.Struct((("env", env), ("code", C.Fn((env, *params), ret, places=places, shared=shared))))
        return C.lent_closure(closure, lent) if lent else closure

    def mutable_capture(self, name: str, local: Local, pos: Optional[Position]) -> None:
        """A capture of a closure lent `&mut` that is not Copy is lent `&mut` with the environment, so it
        is rooted at a `var` or an `@` place parameter."""
        def known() -> None:
            if not self.types.is_copy(zonk(local.type), self.kinds):
                if local.shared:
                    fail(f"{name} is lent shared (&) and cannot be captured by a closure lent @, which lends "
                         "what it captures @; lend the closure &, or pass it a place parameter", pos)
                fail(f"{name} is captured by a closure lent @, which lends it @; a place lent @ must be "
                     "a `var`", pos)
        self.wait(lambda: ground(local.type), known, pos)

    def expr_pack(self, expr: S.Pack) -> C.Type:
        names = tuple(b[1:] for b in expr.brands)
        scope = {p.name for p in self.sig.params if p.kind == C.BRAND} | {"static"} | set(self.brand_sub())
        for name in names:
            if name not in scope:
                fail(f"pack brand {name} is not in scope", expr.pos)
        witnesses = tuple(self.brand_sub().get(n, C.Skolem(n)) for n in names)
        expr.witnesses = witnesses
        labels = tuple(w.label for w in witnesses)
        value, result = self.expr(expr.value), Meta()

        def known() -> None:                      # the type it is used at says which brands are hidden
            want = self.shape(result, expr.pos)
            if not isinstance(want, C.Exists) or len(want.binders) != len(labels):
                fail("pack does not match the type it is used at", expr.pos)
            self.unify(value, subst(want.body, {b: C.Skolem(l) for b, l in zip(want.binders, labels)}), expr.pos)
        self.later(result, known, expr.pos)
        self.packs.append((result, expr.pos))
        return result

    def expr_foreach(self, expr: S.Foreach) -> C.Type:
        operand = self.expr(expr.source)
        # Each `foreach` binds a binder of its own, named after the one written, as `F#F12` for `F`.
        written = expr.binder or ""
        if written and (any(p.name == written for p in self.sig.params) or
                        any(made_from(b) == written for b in self.open_binders)):
            fail(f"foreach binder {written} shadows another type named {written}", expr.pos)
        binder = f"{written}#F{next(_ids)}"
        self.foreaches[binder] = (expr.name, expr.pos)
        self.kinds[binder] = C.ANY
        outer = self.open_binders
        # The item is bound now and related to the source once the source's type is known; so is the
        # result, once the body's is too.
        item, result = Meta(), Meta()
        form: list[tuple[bool, C.Type]] = []

        def known_item() -> None:
            # A value of a foreach type is mapped (the map form): the result has its source, binder and
            # pattern, and each item is a component of the value. Anything else is the source itself.
            value = zonk(operand)
            source = value.source if isinstance(value, C.Foreach) else value
            if isinstance(source, C.Foreach):
                fail(FOREACH_OF_FOREACH, expr.pos)
            if self.types.points_to_sum(source, self.kinds):
                fail(POINTER_TO_SUM, expr.pos)
            self.require("Exposed", (source,), expr.pos)
            if isinstance(value, C.Foreach):
                indirect, component = value.indirect, mapped_component(value, C.Named(binder))
            else:
                indirect = isinstance(self.shape(source, expr.pos), C.Ptr)
                component = C.Ptr(C.Named(binder)) if indirect else C.Named(binder)
            form.append((indirect, source))
            self.unify(item, component, expr.pos)
        self.later(operand, known_item, expr.pos, (item,))
        self.open_binders = (*outer, binder)
        frame = Frame()
        self.frames.append(frame)
        self.scopes.append(Level())
        expr.name_id = self.bind(expr.name, item).id
        self.loops.append(0)
        body = self.expr(expr.body)
        self.loops.pop()
        self.scopes.pop()
        self.frames.pop()
        self.open_binders = outer
        expr.captures = tuple(Capture(name, local.id) for name, local, _ in frame.locals)
        # The body runs once for each component, so what it captures is used as many times.
        self.capture_checks.extend((name, local.type, pos) for name, local, pos in frame.locals)

        def known_result() -> None:
            indirect, source = form[0]
            self.unify(result, C.Foreach(binder, indirect, source, zonk(body)), expr.pos)
        self.later(operand, known_result, expr.pos, (result,))
        return result

    def expr_cast(self, expr: S.Cast) -> C.Type:
        self.expr(expr.value)
        return self.type(expr.type)

    def expr_unary(self, expr: S.Unary) -> C.Type:                  # the other operators have rules; a lend here is misplaced
        kind = self.lend_kind(expr)
        if kind == "temporary":
            fail("a temporary `&e` is lent only as a call argument", expr.pos)
        lend = spelled(expr.op)
        fail(f"{lend} lends a place only as a call argument `f({lend}x)` or a match scrutinee `match {lend}x`; "
             f"a receiver is lent on the dot, `x.{lend}m()`", expr.pos)

    def lend_kind(self, lend: S.Unary) -> str:
        """What `&e` or `@e` lends: a `place` (`&x.f`, `&(p.0).1`), a raw pointer's target (`&*p`), or, for `&`,
        a `temporary` holding the value of any other expression (`&"text"`, `&f(x)`, `&x.m()`)."""
        target = lend.operand
        if isinstance(target, S.Unary) and target.op == "*":
            return "pointer"
        if self.is_place(target):
            return "place"
        if lend.op == "&mut":
            fail("a temporary is lent shared only: &e", lend.pos)
        return "temporary"

    def pointee(self, pointer: C.Type, pos: Optional[Position]) -> C.Type:
        """The type behind a pointer."""
        target = Meta()
        self.unify(pointer, C.Ptr(target), pos)
        return target

    def expr_field(self, expr: S.Field | S.Index) -> C.Type:
        return self.projection(expr)

    def expr_try(self, expr: S.Try) -> C.Type:
        """`x?` unwraps success or returns failure, from core's Option or Result."""
        operand, returned, result = self.expr(expr.value), self.returns[-1], Meta()
        self.wait(lambda: not isinstance(prune(operand), Meta) and not isinstance(prune(returned), Meta),
                  lambda: self.unify(result, self.resolve_try(expr, operand, returned)), expr.pos, (result,))
        return result

    def resolve_try(self, expr: S.Try, operand: C.Type, returned: C.Type) -> C.Type:
        operand, returned = zonk(operand), zonk(returned)
        family = self.family(operand)
        if family is None or self.family(returned) != family or not isinstance(operand, C.Named) or not isinstance(returned, C.Named) or operand.name != returned.name:
            fail("? needs the operand and the function result to be the same Option or Result of core::option", expr.pos)
        variants, other = self.variants_of(operand), self.variants_of(returned)
        ok, error = RESULT_VARIANTS if family == "result" else OPTION_VARIANTS
        self.unify(variants[error], other[error], expr.pos)
        expr.kind = family
        return variants[ok]

    def family(self, ty: C.Type) -> Optional[Literal["option", "result"]]:
        """`option` for core's Option and `result` for its Result, the types `?` takes apart; None for any other."""
        if isinstance(ty, C.Named) and ty.name == canonical("Option"):
            return "option"
        if isinstance(ty, C.Named) and ty.name == canonical("Result"):
            return "result"
        return None

    def variants_of(self, ty: C.Named) -> dict[str, C.Type]:
        td = self.types.program.types[ty.name]
        assert isinstance(td.body, C.Enum)
        return {n: subst(f, {p.name: a for p, a in zip(td.params, ty.args)}) for n, f in td.body.variants}

    # ---- places
    def place_type(self, expr: S.Expr, assign: bool = False, lend: str = "", *, projected: bool = False) -> C.Type:
        """The type of a place expression: a local, or fields and tuple elements of one. A place that is
        assigned or lent `@` is rooted at a `var`, an `@` place parameter or a binder of a case of a
        match lent `@`; one lent `&` may be rooted at any binding. Either is bound in the function, closure
        or foreach body it is written in: such a body holds its own value of what it captures, a copy or the
        value moved in."""
        match expr:
            case S.Path(ref=("local", name)):
                local = self.lookup(name, expr.pos)
                if local is None:
                    fail(f"unknown local {name}", expr.pos)
                if (assign or lend == "&mut") and not local.mutable:
                    if local.shared:
                        fail(f"{name} is lent shared (&) and cannot be {'lent @' if lend else 'assigned'}; "
                             f"take it `@{name}` to change it", expr.pos)
                    fail(f"{name} is not mutable; a place lent @ must be a `var`" if lend
                         else f"{name} is not mutable", expr.pos)
                if local.closure and (assign or projected):
                    fail(LENT_CLOSURE_USE.format(name=name), expr.pos)
                if (assign or lend) and local.depth != len(self.frames) - 1:
                    self.captured_place(name, local, "assign" if assign else "lend", lend, expr.pos)
                expr.binder = local.id
                if lend or projected:
                    self.infer.required_places.add(local.id)
                return self.record(expr, local.type)
            case S.Field() | S.Index():
                return self.projection(expr, assign, lend)
        if assign:
            fail("not an assignable place", expr.pos)
        return self.expr(expr)

    def projection(self, expr: S.Field | S.Index, assign: bool = False, lend: str = "") -> C.Type:
        """The type of `owner.name` or `owner.N`; an owner that is a place is typed as one, so that an
        assignment is checked down to its root local."""
        # The field path from a local, for a lent closure's captures (`lookup`), set by the outermost step.
        outermost = self.chain is None
        if outermost:
            steps: list[str] = []
            base: S.Expr = expr
            while isinstance(base, (S.Field, S.Index)):
                steps.append(base.name if isinstance(base, S.Field) else str(base.index))
                base = base.value
            if isinstance(base, S.Path) and len(base.segments) == 1:
                self.chain = tuple(reversed(steps))
        try:
            owner = self.place_type(expr.value, assign, lend, projected=True) if self.is_place(expr.value) else self.expr(expr.value)
        finally:
            if outermost:
                self.chain = None
        result = Meta()

        def component() -> None:
            self.require_visible_shape(owner, expr.pos)
            s = self.shape(owner, expr.pos)
            if isinstance(expr, S.Field) and isinstance(s, C.Struct) and expr.name in dict(s.fields):
                self.unify(result, dict(s.fields)[expr.name], expr.pos)
            elif isinstance(expr, S.Index) and isinstance(s, C.Tuple) and expr.index < len(s.elems):
                self.unify(result, s.elems[expr.index], expr.pos)
            else:
                fail(f"{self.infer.shown(zonk(owner))} has no component {expr.name if isinstance(expr, S.Field) else expr.index}", expr.pos)
        self.later(owner, component, expr.pos, (result,))
        return self.record(expr, result)

    def captured_place(self, name: str, local: Local, verb: str, lend: str, pos: Optional[Position]) -> None:
        """A body assigns or lends `local`, bound outside it. Only a closure lent to a call may: what it
        captures are places of its environment, which it may lend shared, and assign or lend `&mut` when
        it is lent `&mut` itself. Each such closure records that it changes the capture."""
        frames = self.frames[local.depth + 1:]
        if not all(f.lent for f in frames):
            fail(f"{name} is captured, and a body cannot {verb} what it captures; {verb} it outside, lend the "
                 "closure to the call, or give a closure a place parameter for it", pos)
        if verb == "assign" or lend == "&mut":
            if any(f.lent != "&mut" for f in frames):
                what = "assign" if verb == "assign" else "lend @"
                fail(f"{name} is captured by a closure lent shared (&), which cannot {what} it; lend the closure "
                     "@", pos)
            self.infer.required_places.add(local.id)
            for f in frames:
                f.changed.add(local.id)

    def is_place(self, expr: S.Expr) -> bool:
        return isinstance(expr, S.Path) and expr.ref is not None and expr.ref[0] == "local" or \
            isinstance(expr, (S.Field, S.Index)) and self.is_place(expr.value)

    # ---- calls
    def expr_call(self, expr: S.Call) -> C.Type:
        callee, lent_receiver = expr.callee, expr.lend_marked
        if isinstance(callee, S.Field):
            return self.method_call(expr, lent_receiver)
        if lent_receiver:
            fail(f"a lend on the dot is a method call's: `x.{spelled(lent_receiver)}method()`", expr.pos)
        if isinstance(callee, S.Path):
            match callee.ref:
                case ("variant", enum_decl, name):
                    ty = self.variant(callee, enum_decl, name, expr.args)
                    expr.call = callee.call
                    return self.record(callee, ty)
                case ("decl", Decl(kind="fn" | "method" | "extern") as decl):
                    sig = self.sigs.sigs[decl]
                    sub = self.instantiate(sig.params, callee.names[-1], expr.pos)
                    self.explicit_args(callee, sig, sub)
                    expr.call = FnCall(sig, sub)
                    return self.call_sig(expr, expr.call, self.operands(expr.args))
                case ("trait_method", trait_decl, method):
                    return self.trait_call(expr, callee, trait_decl, method)
                case ("decl", Decl(kind="tuple") as decl):
                    td, sub, result = self.construct(expr, decl, self.path_arguments(callee, decl))
                    assert isinstance(td.body, C.Tuple)
                    if len(expr.args) != len(td.body.elems):
                        fail(f"{td.name} has {counted(len(td.body.elems), 'element')}", expr.pos)
                    for a, t in zip(expr.args, td.body.elems):
                        self.check(a, subst(t, sub))
                    expr.call = TupleCall()
                    return self.record(callee, result)
                case ("builtin", name):
                    return self.builtin(expr, name)
                case ("assoc", param, name):
                    return self.assoc_call(expr, param, name)
        return self.call_value(expr)

    def call_value(self, expr: S.Call) -> C.Type:
        """A call of a value: a closure `{env, code}`, or a function pointer; or of a closure place whose code
        takes its environment as a place, which the call lends."""
        if self.is_place(expr.callee):
            s = zonk(self.place_type(expr.callee))
            code = dict(s.fields).get("code") if isinstance(s, C.Struct) else None
            if isinstance(code, C.Fn) and 0 in code.places:
                mode = "&" if 0 in code.shared else "&mut"
                self.place_type(expr.callee, lend=mode)
                expr.call = LentClosureCall(mode)
                got = self.operands(expr.args)
                self.bind_operands(expr, got, list(code.params[1:]), {k - 1 for k in code.places if k},
                                   {k - 1 for k in code.shared if k})
                return code.ret
        callee, got, result = self.expr(expr.callee), self.operands(expr.args), Meta()

        def known() -> None:
            ptypes: list[C.Type]
            places: Set[int]
            shared: Set[int]
            s = self.shape(callee, expr.pos)
            if isinstance(s, C.Struct) and dict(s.fields).get("code") is not None:
                self.require_visible_shape(callee, expr.pos)
                if tuple(name for name, _ in s.fields) != ("env", "code"):
                    fail("a closure must have exactly env and code fields, in that order", expr.pos)
                env, code_type = s.fields[0][1], s.fields[1][1]
                code = self.shape(code_type, expr.pos)
                if not isinstance(code, C.Fn):
                    fail("a closure code field must have a function type", expr.pos)
                if not code.params or 0 in code.places:
                    fail("a closure code function must take its environment by value first", expr.pos)
                self.unify(env, code.params[0], expr.pos)
                expr.call = ClosureCall()
                ptypes, ret = list(code.params[1:]), code.ret
                places, shared = {k - 1 for k in code.places}, {k - 1 for k in code.shared}
            elif isinstance(s, C.Fn):
                expr.call = ValueCall()
                ptypes, places, shared, ret = list(s.params), set(s.places), set(s.shared), s.ret
            else:
                fail(f"{self.infer.shown(zonk(callee))} is not callable", expr.pos)
            self.bind_operands(expr, got, ptypes, places, shared)
            self.unify(result, ret, expr.pos)
        self.later(callee, known, expr.pos, (result,))
        return result

    def operands(self, args: tuple[S.Expr, ...]) -> list[Operand]:
        """Type each argument now: (type, how it lends a place). Holding it to its parameter waits for the callee."""
        return [self.operand(a) for a in args]

    def operand(self, arg: S.Expr) -> Operand:
        match arg:
            case S.Unary(op="&" | "&mut", operand=S.Closure() as closure):
                return self.record(arg, self.record(closure, self.expr_closure(closure, lent=arg.op))), arg.op
            case S.Closure():
                arg.argument = True
            case S.Unary(op="unsafe", operand=S.Unary(op="&" | "&mut", operand=target) as lend) if not isinstance(target, S.Call):
                operand_ty, lends_place = self.operand(lend)
                return self.record(arg, operand_ty), lends_place
            case S.Unary(op="&" | "&mut", operand=S.Unary(op="*", operand=pointer)):       # `&*p`: a raw pointer's target
                return self.record(arg, self.pointee(self.expr(pointer), arg.pos)), arg.op
            case S.Unary(op="&" | "&mut", operand=target) if self.is_place(target):
                return self.record(arg, self.place_type(target, lend=arg.op)), arg.op
            case S.Unary(op="&" | "&mut", operand=target) if self.lend_kind(arg) == "temporary":
                value = self.expr(target)
                self.require_copy(value, arg.pos, "a temporary lent shared must be Copy; bind the value and lend the place")
                arg.temporary = True
                return self.record(arg, value), "&"
        return self.expr(arg), ""

    def bind_operands(self, expr: S.Call, got: Sequence[Optional[Operand]], ptypes: Sequence[C.Type], places: Set[int],
                      shared: Set[int]) -> None:
        """Hold the operands to the parameters: the count, the `&` and `&mut` modes, the types. A method's
        receiver is `None`."""
        if len(got) != len(ptypes):
            fail(f"expected {counted(len(ptypes), 'argument')}, got {len(got)}", expr.pos)
        for k, (operand, want) in enumerate(zip(got, ptypes)):
            if operand is not None:
                operand_ty, lend = operand
                if lend_mode(k, places, shared) != lend:
                    arg = expr.args[k - (len(got) - len(expr.args))] if k >= len(got) - len(expr.args) else None
                    if is_lent_fstring(arg):
                        fail("an f-string is a closure lent to the call, and this parameter takes none: "
                             "write it into a value, Buffer!::new().writef(f\"...\")", expr.pos)
                    fail(mode_mismatch(lend_mode(k, places, shared)), expr.pos)
                if lend and C.lent_code(zonk(operand_ty)) is not None and C.lent_code(zonk(want)) is None:
                    fail("a lent closure is lent only to a parameter that takes one, `&f: closure(...)` or "
                         "`@f: closure(...)`", expr.pos)
                self.coerce(operand_ty, want, expr.pos)   # an argument that diverges, `g(return x)`, fits any

    def require_signature(self, sig: Sig, sub: Mapping[str, C.Type], pos: Optional[Position]) -> None:
        self.require_parameter_kinds(sig.params, sub, pos)
        for premise in sig.premises:
            self.require(premise.trait, [subst(a, sub) for a in premise.args], pos)

    def call_sig(self, expr: S.Call, call: FnCall, got: Sequence[Optional[Operand]]) -> C.Type:
        sig, sub = call.sig, call.sub
        self.require_signature(sig, sub, expr.pos)
        self.bind_operands(expr, got, [subst(t, sub) for t in sig.ptypes], sig.places, sig.shared)
        return subst(sig.ret, sub)

    def trait_call(self, expr: S.Call, callee: S.Path, trait_decl: Decl, method: str) -> C.Type:
        trait = self.sigs.traits[self.sigs.name(trait_decl)]
        written = self.path_arguments(callee, trait_decl, member=True)   # none or all its inputs: resolution
        targs = [Meta("brand" if kind == C.BRAND else "type") for kind in trait.param_kinds]
        for t, a in zip(targs, written):
            if not isinstance(a, S.TIgnored):
                self.unify(t, self.type(a), expr.pos)
        return self.trait_method(expr, trait, method, targs, self.operands(expr.args), receiver=None)

    def trait_method(self, expr: S.Call, trait: C.Trait, method: str, targs: Sequence[C.Type],
                     got: Sequence[Optional[Operand]], receiver: Optional[Receiver]) -> C.Type:
        sig = next(m for m in trait.methods if m.name == method)
        # The method's own parameters, after the trait's, are instantiated afresh at each call.
        own = self.instantiate(sig.params, method, expr.pos)
        sub = dict(zip(trait.params, targs)) | own
        for kind, arg in zip(trait.param_kinds, targs):
            if kind == C.COPY:
                self.require_copy(arg, expr.pos)
        expr.call = TraitCall(trait.name, method, (*targs, *(own[p.name] for p in sig.params)), receiver)
        self.require(trait.name, targs, expr.pos)
        self.bind_operands(expr, got, [subst(t, sub) for t in sig.ptypes], sig.places, sig.shared)
        return subst(sig.ret, sub)

    def assoc_call(self, expr: S.Call, param: str, name: str) -> C.Type:
        """`T::name(args)` for a type parameter `T`: the one bound of `T` with that method."""
        assert isinstance(expr.callee, S.Path)
        if any(args for _, args in expr.callee.segments):
            fail("an associated parameter call takes its type arguments from its trait premise", expr.pos)
        found = [p for p in self.assumptions if p.trait in self.sigs.traits
                 and any(m.name == name for m in self.sigs.traits[p.trait].methods)
                 and p.args and p.args[0] == C.Named(param)]
        if len(found) != 1:
            fail(f"{param}::{name} needs exactly one bound of {param} with that method", expr.pos)
        return self.trait_method(expr, self.sigs.traits[found[0].trait], name, list(found[0].args), self.operands(expr.args),
                                 receiver=None)

    def builtin(self, expr: S.Call, name: str) -> C.Type:
        if name not in BUILTIN_ARITY:
            fail(f"unknown builtin {name}", expr.pos)
        if len(expr.args) != BUILTIN_ARITY[name]:
            if name == "fence":
                fail("fence takes one ordering argument", expr.pos)
            fail(f"{name} takes {counted(BUILTIN_ARITY[name], 'value argument')}", expr.pos)
        assert isinstance(expr.callee, S.Path)
        targs = expr.callee.segments[-1][1]
        if any(args for _, args in expr.callee.segments[:-1]):
            fail(f"type arguments belong on {name}, not a namespace", expr.pos)
        expected_types = 1 if name in ("alloca", "sizeof") else 0
        # A marker's type may be written, `ownership[T]()`, where nothing else decides it.
        if name in ("obligation", "ownership") and len(targs) > 1:
            fail(f"{name} takes at most one type argument", expr.pos)
        if name in ("obligation", "ownership") and len(targs) == 1:
            expected_types = 1
        if len(targs) != expected_types:
            fail(f"{name} takes {counted(expected_types, 'type argument')}", expr.pos)
        expr.call = BuiltinCall(name)
        match name:
            case "fresh":
                return C.Exists(("x",), C.Brand(C.Skolem("x")))
            case "static_brand":
                return C.Brand(C.Skolem("static"))
            case "obligation" | "ownership":
                # `_` is as if none were written.
                written = targs and not isinstance(targs[0], S.TIgnored)
                inner = self.type(targs[0]) if written else Meta()
                if not written:
                    self.unwritten.append((inner, f"type argument T of {name}; write {name}[T]()", expr.pos))
                return C.Obligation(inner) if name == "obligation" else C.Ownership(inner)
            case "trap":
                return C.Never()
            case "enum_variant":
                arg = expr.args[0]
                lent = isinstance(arg, S.Unary) and arg.op in S.LENDS
                if isinstance(arg, S.Unary) and arg.op in S.LENDS:
                    if not self.is_place(arg.operand):
                        fail("enum_variant(&place) requires a place", arg.pos)
                    operand = self.record(arg, self.place_type(arg.operand, lend=arg.op))
                else:
                    operand = self.expr(arg)

                def known_enum() -> None:
                    if diverges(operand):
                        return
                    self.require_visible_shape(operand, arg.pos)
                    if not isinstance(self.shape(operand, arg.pos), C.Enum):
                        fail("enum_variant requires an enum operand", arg.pos)

                self.later(operand, known_enum, arg.pos)
                return C.U32 if lent else C.Tuple((operand, C.U32))
            case "sizeof":
                target = self.type(targs[0])
                # The size of a foreach type needs its source's exposure, and of a pointer source that
                # mentions a parameter, as a traversal does.
                for source in self.types.size_sources(target):
                    self.require("Exposed", (source,), expr.pos)
                expr.call = TypedBuiltinCall(name, target)
                return C.USIZE
            case "alloca":
                target = self.type(targs[0])
                expr.call = TypedBuiltinCall(name, target)
                return C.Ptr(target)
            case "fence":
                self.check(expr.args[0], C.Named(self.lang("Ordering", expr.pos)))
                return C.UNIT
            case "load_volatile" | "store_volatile":
                pointer, rest = self.expr(expr.args[0]), [self.expr(a) for a in expr.args[1:]]
                return self.pointer_op(expr, name, pointer, rest)
            case _ if name in C.BIT_COUNTS:
                operand, pos = self.expr(expr.args[0]), expr.args[0].pos

                def integer() -> None:
                    s = self.shape(operand, pos)
                    if not (isinstance(s, C.Prim) and s.name in INTS):
                        fail(f"{name} needs an integer", pos)
                self.later(operand, integer, pos)
                return C.U32
            case _ if name in C.FLOAT_OPS:
                operand, pos = self.expr(expr.args[0]), expr.args[0].pos

                def floating() -> None:
                    s = self.shape(operand, pos)
                    if not (isinstance(s, C.Prim) and s.name in FLOATS):
                        fail(f"{name} needs a float", pos)
                self.later(operand, floating, pos)
                return operand
        fail(f"unknown builtin {name}", expr.pos)

    def method_call(self, expr: S.Call, lent_receiver: str) -> C.Type:
        assert isinstance(expr.callee, S.Field)
        receiver, name = expr.callee.value, expr.callee.name
        if isinstance(receiver, S.FStr):
            if name == "write" and is_fstring_body(expr):
                return self.fstring_body(expr, receiver)
            fail("an f-string is written by its writer: out.writef(f\"...\"), or out.writef_with(&cx, f\"...\") "
                 "with a context its parts read through", expr.pos)
        # `&` is a way to pass a place, never a value: `(&x).m()` and `(unsafe &*p).m()` lend nothing.
        lend = receiver.operand if isinstance(receiver, S.Unary) and receiver.op == "unsafe" else receiver
        if isinstance(lend, S.Unary) and lend.op in S.LENDS:
            fail("a lend in parentheses is no receiver: a local's or a field's is lent on the dot, `x.&m()`, and a raw pointer's target as an argument, `T::m(unsafe &*p)`", receiver.pos)
        if lent_receiver and not self.is_place(receiver):
            fail(f"{spelled(lent_receiver)} lends a local or a field of one", expr.pos)
        receiver_ty = self.place_type(receiver, lend=lent_receiver) if lent_receiver else self.expr(receiver)
        actual = Receiver(receiver, lent_receiver)
        got, result = [None] + self.operands(expr.args), Meta()
        self.later(receiver_ty, lambda: self.unify(result, self.resolve_method(expr, receiver_ty, name, actual, got), expr.pos), expr.pos,
                   (result,))
        return result

    def resolve_method(self, expr: S.Call, receiver_ty: C.Type, name: str, receiver: Receiver, got: Sequence[Optional[Operand]]) -> C.Type:
        """The method `name` of the receiver's type: its signature instantiated, and its result type."""
        match self.find_method(receiver_ty, name, expr.pos):
            case ("pointer",):
                expr.call = PointerCall(name, receiver.value)
                operand_types = []
                for operand in got[1:]:
                    if operand is not None:
                        operand_ty, _ = operand
                        operand_types.append(operand_ty)
                return self.pointer_op(expr, name, receiver_ty, operand_types)
            case ("trait", trait, targs):
                method = next(m for m in trait.methods if m.name == name)
                if lend_mode(0, method.places, method.shared) != receiver.lend:
                    fail(f"{name} takes its receiver {receiver_mode(lend_mode(0, method.places, method.shared))}", expr.pos)
                return self.trait_method(expr, trait, name, targs, got, receiver=receiver)
            case ("method", sig):
                if not sig.ptypes:
                    fail(f"{name} takes no receiver", expr.pos)
                if lend_mode(0, sig.places, sig.shared) != receiver.lend:
                    fail(f"{name} takes its receiver {receiver_mode(lend_mode(0, sig.places, sig.shared))}", expr.pos)
                sub = self.instantiate(sig.params, name, expr.pos)
                self.unify(subst(sig.ptypes[0], sub), receiver_ty, expr.pos)
                expr.call = FnCall(sig, sub, receiver)
                return self.call_sig(expr, expr.call, got)

    def find_method(self, receiver_ty: C.Type, name: str, pos: Optional[Position]) -> MethodLookup:
        """Method lookup by name: the receiver type's own method; for a type parameter, the one bound of it
        with that method, as `T::name(x)` finds; else the one trait (of a single input) or blanket impl
        method of that name visible in the calling module, a trait only where it may hold of the receiver
        (`may_hold`). A name that several of them share is written `Trait::name(x)`. Only the receiver
        type's head, and a type parameter's own bounds, decide it."""
        t = prune(receiver_ty)
        if isinstance(t, C.Ptr) and name in POINTER_METHODS:
            return ("pointer",)
        owner: Optional[Decl | str] = None
        if isinstance(t, C.Named):
            owner = self.infer.decl_of.get(t.name)
        elif isinstance(t, C.Prim):
            owner = t.name
        elif isinstance(t, C.NonNull):
            owner = "NonNull"
        # A method the calling module may not name is no candidate (`Resolver.exposed_to`); it is reported
        # only when nothing else is found.
        hidden: list[Decl] = []
        own = [d for d in self.r.attached.get((owner, name), []) if d.kind == "method"] if owner else []
        hidden.extend(d for d in own if not self.r.exposed_to(d, self.module))
        own = [d for d in own if d not in hidden]
        candidates: list[MethodLookup]
        bounds = [p for p in self.assumptions if p.trait in self.sigs.traits and p.args and equal(p.args[0], t)
                  and any(m.name == name for m in self.sigs.traits[p.trait].methods)] if self.is_type_param(t) else []
        if own:
            candidates = [("method", self.sigs.sigs[d]) for d in own]
        elif bounds:
            candidates = [("trait", self.sigs.traits[p.trait], list(p.args)) for p in bounds]
        else:
            visible = self.infer.visible_traits(self.module)
            candidates = [("trait", tr, [t] + [Meta("brand" if kind == C.BRAND else "type") for kind in tr.param_kinds[1:]]) for n, tr in self.sigs.traits.items()
                          if self.infer.inputs.get(n) == 1 and self.infer.decl_of[n] in visible and any(m.name == name for m in tr.methods)
                          and self.may_hold(n, t)]
            blanket = [d for d in self.r.attached.get((None, name), []) if d.kind == "method" and self.blanket_active(d, t)]
            hidden.extend(d for d in blanket if not self.r.exposed_to(d, self.module))
            candidates.extend(("method", self.sigs.sigs[d]) for d in blanket if d not in hidden)
        if len(candidates) > 1:
            fail(f"{self.infer.shown(zonk(t))} has several methods named {name}", pos)
        if not candidates:
            for d in hidden:
                self.r.require_exposed(d, self.module, pos)
            fail(f"{self.infer.shown(zonk(t))} has no method {name}{self.import_hint(name)}", pos)
        return candidates[0]

    def is_type_param(self, t: C.Type) -> bool:
        """Whether `t` names one of the body's type parameters."""
        return isinstance(t, C.Named) and not t.args and any(p.name == t.name and p.kind != C.BRAND for p in self.sig.params)

    def import_hint(self, name: str) -> str:
        """For a method nothing visible provides: the traits not visible in the calling module that would
        provide it, a trait of one input with the method, to import; else the modules declaring a blanket
        impl that has it and that the module may name, to import."""
        visible = self.infer.visible_traits(self.module)
        hidden = {self.infer.decl_of[n].name for n, tr in self.sigs.traits.items()
                  if self.infer.inputs.get(n) == 1 and self.infer.decl_of[n] not in visible and any(m.name == name for m in tr.methods)}
        names = sorted(hidden)
        if not names:
            modules = sorted({"::".join((self.sigs.package_names[d.module.package], *d.module.path))
                              for d in self.r.attached.get((None, name), [])
                              if d.kind == "method" and self.r.exposed_to(d, self.module) and self.blanket_bounds(d)
                              and not self.imports_module(d.module)})
            if modules:
                return f"; it is a method of a blanket impl in {listed(modules)}: import that module, or a name re-exporting it"
            return ""
        if len(names) == 1:
            return f"; the trait {names[0]} provides it, import it"
        return f"; the traits {listed(names)} provide it, import one"

    def may_hold(self, trait: str, t: C.Type) -> bool:
        """Whether `trait` may hold of the receiver type `t`, judged by heads alone, without solving: a premise
        of it, a declared instance or a blanket one has a first argument whose head `t`'s may match."""
        head = head_constructor(t)
        return any(p.trait == trait and p.args and head_constructor(p.args[0]) == head for p in self.assumptions) \
            or bool(self.candidates(trait, [t]))

    def blanket_active(self, method: Decl, t: C.Type) -> bool:
        """A blanket impl's method is found in the module that declares it and in a module that imports that
        module (`use m;`, or a name re-exporting it) or globs it (`use m::*;`), never through an import of a
        single member; and only for a receiver each trait bounding the impl's type parameter may hold of
        (`may_hold`)."""
        bounds = self.blanket_bounds(method)
        return bool(bounds) and self.imports_module(method.module) and all(self.may_hold(self.sigs.name(b), t) for b in bounds)

    def imports_module(self, target: C.ModuleId) -> bool:
        """Whether the calling module is `target`, or imports or globs it."""
        if self.module == target:
            return True
        scope = self.r.scopes[self.module]
        for path in [*((name,) for name in scope.imports), *scope.globs]:
            try:
                if self.r.lookup(self.module, path) == target:
                    return True
            except ResolveError:
                continue
        return False

    def blanket_bounds(self, method: Decl) -> list[Decl]:
        """The traits bounding the type parameter of a blanket impl's method, none when the calling
        module's package is not the impl's and does not depend on it."""
        if not self.depends_on(self.module.package, method.module.package):
            return []
        impl = method.impl
        assert impl is not None and impl.forall is not None and isinstance(impl.type, S.TName)
        param = impl.type.path[0]
        return bounding(impl.forall.premises, param)

    def depends_on(self, package: int, target: int) -> bool:
        """`package` is `target` or depends on it, directly or through other packages."""
        seen, pending = set(), [package]
        while pending:
            p = pending.pop()
            if p == target:
                return True
            if p not in seen:
                seen.add(p)
                pending.extend(self.r.packages[p].deps.values())
        return False

    def pointer_op(self, expr: S.Call, name: str, pointer: C.Type, operands: Sequence[C.Type]) -> C.Type:
        """A pointer operation: its operands held to their types, once the pointee is known."""
        params, result = POINTER_OPS[name]
        if len(operands) != len(params):
            fail(f"{name} takes {counted(len(params), 'argument')}", expr.pos)
        out = Meta()

        def known() -> None:
            p = self.shape(pointer, expr.pos)
            if not isinstance(p, C.Ptr):
                fail(f"{name} needs a pointer", expr.pos)
            types = {"T": p.inner, "O": C.Named(self.lang("Ordering", expr.pos)), "()": C.UNIT,
                     "(T, bool)": C.Tuple((p.inner, C.BOOL)), "usize": C.USIZE, "*T": p}
            for operand, want in zip(operands, params):
                self.unify(operand, types[want], expr.pos)
            self.unify(out, types[result], expr.pos)
        self.later(pointer, known, expr.pos, (out,))
        return out


def infer(resolver: Resolver, sigs: Signatures) -> None:
    Infer(resolver, sigs).run()


def bounding(premises: Sequence[tuple[S.NamePath, S.TypeArgs]], param: str) -> list[Decl]:
    """The traits of `premises` whose first argument is the type parameter `param`; a named premise's are
    those of its own premises on its first parameter."""
    out: list[Decl] = []
    for _, args in premises:
        if not (args.args and isinstance(args.args[0], S.TName) and args.args[0].path == (param,)
                and args.ref is not None and args.ref[0] == "decl"):
            continue
        decl = args.ref[1]
        if decl.kind != "premise":
            out.append(decl)
        elif isinstance(decl.node, S.PremiseDecl) and decl.node.forall is not None:
            out += bounding(decl.node.premises, decl.node.forall.params[0])
    return out


def written_pos(ty: S.Type) -> Optional[Position]:
    """Where the type `ty` is written: its own position, or the first of the types written in it."""
    parts: Sequence[S.Type]
    match ty:
        case S.TName(pos=pos) | S.TForeach(pos=pos) | S.TIgnored(pos=pos) if pos is not None:
            return pos
        case S.TPtr(inner=inner):
            parts = (inner,)
        case S.TTuple(elems=elems):
            parts = elems
        case S.TArray(elem=elem):
            parts = (elem,)
        case S.TFn(params=params, ret=ret):
            parts = (*(t for _, t in params), ret)
        case S.TClosure(env=env, params=params, ret=ret):
            parts = (*((env,) if env is not None else ()), *(t for _, t in params), ret)
        case S.TExists(body=body):
            parts = (body,)
        case _:
            parts = ()
    for part in parts:
        found = written_pos(part)
        if found is not None:
            return found
    return None
