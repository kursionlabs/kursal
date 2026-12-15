"""The typed KURS core. Its text serialization is read and written by kurs.py.

Types are frozen and compared structurally; language-level equality
(nominal declarations, alpha-renamed binders) lives in `types`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from collections.abc import Sequence, Set
from typing import Literal, Optional
from .sexpr import Form, Position

type Kind = Literal["brand", "copy", "any"]

# The fixed-width integer types, with their widths in bits.
WIDTHS = {"i8": 8, "i16": 16, "i32": 32, "i64": 64, "u8": 8, "u16": 16, "u32": 32, "u64": 64}
# `usize` and `isize` are pointer-sized: their width is the target's, which only the C compiler knows.
POINTER_SIZED = frozenset({"isize", "usize"})
INTEGERS = frozenset(WIDTHS) | POINTER_SIZED
# The range of an integer literal, in bits: its type's width, and 64 bits for `usize` and `isize`.
LITERAL_BITS = {**WIDTHS, "isize": 64, "usize": 64}
FLOATS = {"f32", "f64"}
# The bit counts of an integer, each a `u32`: its one bits, and its zero bits above the highest one bit
# and below the lowest, which are its width for 0.
BIT_COUNTS = ("count_ones", "leading_zeros", "trailing_zeros")
# The float builtins: an `f32` or `f64` to one of the same type, rounded correctly (IEEE 754).
FLOAT_OPS = ("sqrt",)
PRIMS = set(INTEGERS) | FLOATS | {"bool"}

# Kinds: a brand, a Copy value type, or any value type.
BRAND: Kind = "brand"
COPY: Kind = "copy"
ANY: Kind = "any"


class Type:
    pass


@dataclass(frozen=True)
class Prim(Type):
    name: str


@dataclass(frozen=True)
class Never(Type):
    pass


@dataclass(frozen=True)
class Named(Type):
    name: str
    args: tuple[Type, ...] = ()


@dataclass(frozen=True)
class Struct(Type):
    fields: tuple[tuple[str, Type], ...]  # ((name, Type), ...)


@dataclass(frozen=True)
class Enum(Type):
    variants: tuple[tuple[str, Type], ...]  # ((name, Type), ...), in tag order


@dataclass(frozen=True)
class Tuple(Type):
    elems: tuple[Type, ...]


@dataclass(frozen=True)
class Array(Type):
    elem: Type
    length: int


@dataclass(frozen=True)
class Ptr(Type):
    inner: Type


@dataclass(frozen=True)
class NonNull(Type):
    """`non_null T`: a pointer like `*T` that is never null. Its all-zero value is no value of the
    type, the niche an enum's layout may use (`Types.niche`)."""
    inner: Type


@dataclass(frozen=True)
class Skolem(Type):
    """A brand variable or identity; kind Brand, never a value type."""
    label: str


@dataclass(frozen=True)
class Brand(Type):
    """`brand $k`, the Copy witness type of brand `$k`."""
    brand: Type  # Skolem in checked IR; inference may use a brand metavariable.


@dataclass(frozen=True)
class Ownership(Type):
    """`ownership T`: no bytes and Copy; marks a value that owns a `T` held elsewhere (`Owned!`'s heap
    block). The ownership-cycle check (`layout.check_cycles`) follows it to the `T`."""
    inner: Type


@dataclass(frozen=True)
class Obligation(Type):
    """`obligation T`: no bytes and Copy; marks a value that is an obligation for a `T` held elsewhere
    (`Allocation!`'s, to free its block). The ownership-cycle check (`layout.check_cycles`) rejects a `T`
    that holds one: stored there, nothing could end it."""
    inner: Type


@dataclass(frozen=True)
class Exists(Type):
    binders: tuple[str, ...]  # brand labels
    body: Type


@dataclass(frozen=True)
class Param:
    name: str
    kind: Kind = ANY


def param_type(p: Param) -> Type:
    """The type that names parameter `p`: its brand, or the type variable."""
    return Skolem(p.name) if p.kind == BRAND else Named(p.name)


def method_renaming(method: Method, own: Sequence[Param]) -> Optional[dict[str, Type]]:
    """How an instance's method, whose own parameters are `own`, names the trait method's: each of the
    trait method's parameters as the one in the same position, or None when the two differ in number or
    kind."""
    if len(own) != len(method.params) or any(p.kind != q.kind for p, q in zip(method.params, own)):
        return None
    return {p.name: param_type(q) for p, q in zip(method.params, own)}


@dataclass(frozen=True)
class Premise:
    trait: str
    args: tuple[Type, ...]


@dataclass(frozen=True)
class Foreach(Type):
    binder: str
    indirect: bool  # the `(ptr F)` pattern
    source: Type
    body: Type


@dataclass(frozen=True)
class Fn(Type):
    params: tuple[Type, ...]
    ret: Type
    unsafe: bool = False
    places: frozenset[int] = frozenset()  # indices of place parameters
    shared: frozenset[int] = frozenset()  # the place parameters lent shared (read only); the rest are exclusive


UNIT = Tuple(())
BOOL = Prim("bool")
U32 = Prim("u32")
USIZE = Prim("usize")


@dataclass(frozen=True)
class ModuleId:
    package: int
    path: tuple[str, ...] = ()

    def child(self, name: str) -> ModuleId:
        return ModuleId(self.package, (*self.path, name))

    def within(self, scope: ModuleId) -> bool:
        return self.package == scope.package and self.path[:len(scope.path)] == scope.path


type Exposure = tuple[Literal["owner", "within"], ModuleId]


@dataclass
class TypeDecl:
    name: str              # a linear type's name ends with `!`
    params: tuple[Param, ...]
    premises: tuple[Premise, ...]
    body: Type
    module: Optional[ModuleId] = None
    exposure: Optional[Exposure] = None  # None: transparent; ("owner", m) or ("within", m)

    @property
    def linear(self) -> bool:
        return self.name.endswith("!")


# The atomic operations, each by its kind: one per atomic method of `*T` (`ptr_atomic_` and the kind,
# whatever the method's own name), and the fence, which takes no pointer. Each carries its ordering.
ATOMIC_OPS = {"ptr_atomic_" + kind: kind for kind in ("load", "store", "swap", "compare_exchange", "fetch_add",
                                                       "fetch_sub", "fetch_and", "fetch_or", "fetch_xor")}
ATOMIC_OPS["fence"] = "fence"
# The operations that need an unsafe context: the instruction's `(unsafe ...)` marker, or an unsafe function.
UNSAFE_OPS = frozenset({"cast", "alloca", "static_brand", "ptr_load", "ptr_store", "ptr_load_volatile",
                        "ptr_store_volatile", "ptr_offset", *ATOMIC_OPS})


# Place paths: a root and its fields, `.`-separated (`&b.h.n`).


def prefix(parent: str, other_path: str) -> bool:
    """`parent` is an ancestor of `other_path`, or the path itself: its segments begin `other_path`'s. A segment
    holds no `.`, so this compares characters without splitting."""
    return other_path.startswith(parent) and (len(other_path) == len(parent) or other_path[len(parent)] == ".")


def root_of(path: str) -> str:
    """The root a path starts at: its first segment."""
    return path.partition(".")[0]


def overlap(path: str, other_path: str) -> bool:
    return prefix(path, other_path) or prefix(other_path, path)


def strict_ancestor_in(paths: Set[str], path: str) -> bool:
    """Some path of `paths` is a proper ancestor of `path`: looked up by each ancestor, not by scanning `paths`."""
    dot = path.find(".")
    while dot >= 0:
        if path[:dot] in paths:
            return True
        dot = path.find(".", dot + 1)
    return False


def ancestor_in(paths: Set[str], path: str) -> bool:
    """Some path of `paths` is `path` or an ancestor of it: `any(prefix(z, path) for z in paths)`."""
    return path in paths or strict_ancestor_in(paths, path)


# A gather's shape: one entry per component of its structural type, `None` for a part that is one argument
# and a nested shape for a component that is itself a gather of parts.
type Shape = tuple[Optional[Shape], ...]


def shape_parts(shape: Shape) -> int:
    """How many arguments a gather of this shape takes: one per `None` leaf."""
    return sum(1 if s is None else shape_parts(s) for s in shape)


@dataclass(frozen=True)
class Gather:
    """Arguments of a call lent together as one place parameter: the arguments from `at` on, one per leaf of
    `shape`, are the parts of a value of the structural struct or tuple type `ty`. A part is a lent place's
    path, or a Copy value that goes into the gather and is not given back."""
    at: int
    ty: Type
    shape: Shape

    @property
    def parts(self) -> int:
        return shape_parts(self.shape)


def call_slots(args: Sequence[str], gathers: Sequence[Gather], fixed: int) -> list[tuple[Optional[Gather], tuple[str, ...]]]:
    """A call's arguments after its `fixed` leading ones (the callee), one entry per parameter: a plain
    argument, or a gather with its parts."""
    starts = {b.at: b for b in gathers}
    out: list[tuple[Optional[Gather], tuple[str, ...]]] = []
    k = fixed
    while k < len(args):
        b = starts.get(k)
        if b is None:
            out.append((None, (args[k],)))
            k += 1
        else:
            out.append((b, tuple(args[k:k + b.parts])))
            k += b.parts
    return out


def gather_leaves(ty: Type, shape: Shape) -> list[Type]:
    """The types of a gather's parts, in order: the leaves of the structural type `ty` along `shape`."""
    components = [t for _, t in ty.fields] if isinstance(ty, Struct) else list(ty.elems) if isinstance(ty, Tuple) else []
    out: list[Type] = []
    for t, s in zip(components, shape):
        out.extend([t] if s is None else gather_leaves(t, s))
    return out


def lent_closure(ty: Type, mode: str) -> Type:
    """The closure type `{env, code}` `ty` with its code taking the environment as a place lent in `mode`:
    the type of a closure parameter lent `&` or `&mut`, and of a closure literal lent to a call."""
    assert isinstance(ty, Struct) and len(ty.fields) == 2
    (_, env), (_, code) = ty.fields
    assert isinstance(code, Fn)
    shared = code.shared | {0} if mode == "&" else code.shared
    return Struct((("env", env), ("code", Fn(code.params, code.ret, code.unsafe, code.places | {0}, shared))))


def lent_code(ty: Type) -> Optional[Fn]:
    """The code of `ty` when it is a lent closure's type (`lent_closure`), whose code takes its environment
    as a place."""
    if isinstance(ty, Struct) and [n for n, _ in ty.fields] == ["env", "code"]:
        code = ty.fields[1][1]
        if isinstance(code, Fn) and 0 in code.places:
            return code
    return None


def split_lent(ptypes: Sequence[Type], places: Set[int], shared: Set[int]) \
        -> tuple[tuple[Type, ...], frozenset[int], frozenset[int]]:
    """Parameters as a function takes them: a lent closure parameter is two, its environment, a place
    lent as the closure is, and its code, a value. The code is never written, so passed by value it is
    one a C compiler can follow through calls."""
    out: list[Type] = []
    out_places: set[int] = set()
    out_shared: set[int] = set()
    for k, ty in enumerate(ptypes):
        if k in places:
            out_places.add(len(out))
            if k in shared:
                out_shared.add(len(out))
        code = lent_code(ty) if k in places else None
        if code is not None:
            assert isinstance(ty, Struct)
            out.extend((ty.fields[0][1], code))
        else:
            out.append(ty)
    return tuple(out), frozenset(out_places), frozenset(out_shared)


@dataclass
class Instr:
    lhs: tuple[str, ...]
    op: str
    args: tuple[str, ...] = ()
    ty: Optional[Type] = None        # the type operand
    tys: tuple[Type, ...] = ()        # type arguments
    lit: Optional[str] = None
    unsafe: bool = False   # the instruction's discharge marker
    binders: tuple[str, ...] = ()    # `open`'s brand binders
    pos: Optional[Position] = None
    gathers: tuple[Gather, ...] = ()  # a call's arguments lent together as one place


@dataclass
class Ret:
    value: str
    pos: Optional[Position] = None


@dataclass
class Edge:
    target: str
    args: tuple[str, ...] = ()
    tys: tuple[Type, ...] = ()


@dataclass
class Jmp:
    edge: Edge
    pos: Optional[Position] = None


@dataclass
class Jnz:
    cond: str
    then: Edge
    other: Edge
    pos: Optional[Position] = None


@dataclass
class Arm:
    variant: str
    edge: Edge


@dataclass
class Switch:
    scrutinee: str
    ty: Type
    arms: tuple[Arm, ...]
    pos: Optional[Position] = None


@dataclass
class Unreachable:
    pos: Optional[Position] = None


type Terminator = Ret | Jmp | Jnz | Switch | Unreachable


@dataclass
class Block:
    label: str
    params: tuple[tuple[str, Type], ...]          # ((name, Type), ...)
    instrs: tuple[Instr, ...]
    term: Terminator
    brands: tuple[str, ...] = ()     # brand labels
    empty: tuple[str, ...] = ()      # place paths declared empty
    known: tuple[tuple[str, str], ...] = ()      # ((path, variant), ...)
    opened: tuple[tuple[str, tuple[str, ...]], ...] = ()  # ((package path, view brands), ...)
    pos: Optional[Position] = None


@dataclass
class Fun:
    name: str
    params: tuple[Param, ...]          # forall Params
    premises: tuple[Premise, ...]
    ret: Type
    ptypes: tuple[Type, ...]          # a place parameter's type is the root type; see `places`
    blocks: tuple[Block, ...]
    locals: tuple[tuple[str, Type], ...] = ()     # (("&name", Type), ...)
    unsafe: bool = False
    module: Optional[ModuleId] = None
    pos: Optional[Position] = None
    shared: frozenset[int] = frozenset()  # the place parameters lent shared (read only); the rest are exclusive
    inline: Optional[str] = None  # `#[inline(never)]` or `#[inline(always)]`: "never" or "always"

    @property
    def places(self) -> frozenset[int]:
        """Indices of the place parameters, whose entry names start with `&`."""
        return frozenset(i for i, (name, _) in enumerate(self.blocks[0].params) if name.startswith("&"))


@dataclass
class Extern:
    name: str
    ret: Type
    ptypes: tuple[Type, ...]
    pos: Optional[Position] = None


@dataclass
class Method:
    name: str
    ret: Type
    ptypes: tuple[Type, ...]
    unsafe: bool = False
    places: frozenset[int] = frozenset()
    shared: frozenset[int] = frozenset()
    # The method's own parameters, after the trait's: a call gives their types after the trait's
    # arguments, and each instance's method declares as many, of the same kinds, as its own.
    params: tuple[Param, ...] = ()


@dataclass
class Trait:
    name: str
    params: tuple[str, ...]          # names
    methods: tuple[Method, ...]
    module: Optional[ModuleId] = None
    param_kinds: tuple[Kind, ...] = ()  # omitted kinds are Any, as in plain KURS headers


@dataclass
class Instance:
    trait: str
    params: tuple[Param, ...]
    premises: tuple[Premise, ...]
    head: tuple[Type, ...]            # types, one per trait parameter
    methods: tuple[Fun, ...]         # Funs with bare method names
    module: Optional[ModuleId] = None
    pos: Optional[Position] = None


@dataclass
class Data:
    name: str
    ty: Type
    init: Form           # the raw form
    module: Optional[ModuleId] = None


@dataclass
class Const:
    """A source constant whose value is known before the target: an integer or a bool, written as a
    `const` instruction's literal is. Code uses its value, not it; it is there for what outside the
    program needs the value, as a type header (`cgen.type_header`)."""
    name: str
    ty: Prim
    lit: str
    module: Optional[ModuleId] = None


@dataclass
class Program:
    types: dict[str, TypeDecl] = field(default_factory=dict)
    funs: dict[str, Fun] = field(default_factory=dict)
    externs: dict[str, Extern] = field(default_factory=dict)
    datas: dict[str, Data] = field(default_factory=dict)
    consts: dict[str, Const] = field(default_factory=dict)
    traits: dict[str, Trait] = field(default_factory=dict)
    instances: dict[str, list[Instance]] = field(default_factory=dict)  # trait -> [Instance]
