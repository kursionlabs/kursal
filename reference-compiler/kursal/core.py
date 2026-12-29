"""The typed KURS core. Its text serialization is read and written by kurs.py.

Types are frozen and compared structurally; language-level equality
(nominal declarations, alpha-renamed binders) lives in `types`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import enum
from collections.abc import Callable, Iterable, Sequence, Set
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


# One compilation is active per process at a time. The interned values (`Interned`) and the caches
# built on them (`compilation_cache`) belong to it: starting a compilation (`new_compilation`, at
# `resolve.resolve` and `kurs.parse_program`) drops the last one's, keeping only the module constants
# (`permanent`). A value from an earlier compilation stays correct, compared by its parts, but is no
# longer the one interned value, so it costs what an unshared tree costs to compare or walk: values
# of two compilations are not meant to meet. Compilations run concurrently, or with their phases
# interleaved, are not supported.
_MADE: dict[object, object] = {}
_PERMANENT: dict[object, object] = {}
_RESETS: list[Callable[[], None]] = []


def on_new_compilation(reset: Callable[[], None]) -> None:
    """Calls `reset` whenever a compilation starts: for module state that belongs to one compilation."""
    _RESETS.append(reset)


def compilation_cache[K, V](cache: dict[K, V]) -> dict[K, V]:
    """`cache`, emptied when a compilation starts: a cache keyed by interned values."""
    on_new_compilation(cache.clear)
    return cache


def permanent[V](value: V) -> V:
    """`value`, a module constant, interned in every compilation. Its parts are made permanent first."""
    _PERMANENT[value] = value
    return value


def new_compilation() -> None:
    """Starts a compilation: the last one's interned values, caches and other state go (`on_new_compilation`),
    the module constants stay."""
    _MADE.clear()
    _MADE.update(_PERMANENT)
    for reset in _RESETS:
        reset()


class Interned(type):
    """Each type value made once: making one equal to one already made gives that one back (hash-consing).
    A type's parts are made before it, so its parts are already shared, and the lookup compares parts by
    identity: equal types are then the same value, and a deep type whose parts repeat costs its distinct
    parts, not its paths, to make, hash, compare or walk."""
    def __call__(cls, *args: object, **kwargs: object) -> object:
        value: object = super().__call__(*args, **kwargs)
        return _MADE.setdefault(value, value)


class Type(metaclass=Interned):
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
    """`ownership T`: no bytes and Copy; marks a value that owns a `T` held elsewhere (`Box!`'s heap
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
class Premise(metaclass=Interned):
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


@dataclass(frozen=True)
class Closure(Type):
    """A closure: an environment and the code called with it first, laid out as a struct of the two.
    No struct is a closure: only a closure literal or a closure type makes one, and the source calls,
    passes and constrains it but neither destructures nor projects it. KURS makes and opens one with
    `construct` and `destruct` of its two members, `env` and `code` (`CLOSURE_MEMBERS`)."""
    env: Type
    code: Fn


CLOSURE_MEMBERS = ("env", "code")


def closure_fields(ty: Closure) -> tuple[tuple[str, Type], ...]:
    """A closure's members as a struct's fields, in layout order."""
    return (("env", ty.env), ("code", ty.code))


def _remember_hash(cls: type) -> None:
    """Give `cls` a hash computed once per value. A type shares its parts (`P[x, x]` holds one `x`), so
    the parts of a deep type are far fewer than its leaves: hashing it again at each lookup would walk
    every path through it, and with the hash kept each part is hashed once."""
    compute: Callable[[object], int] = getattr(cls, "__hash__")

    def __hash__(self: object) -> int:
        known: Optional[int] = getattr(self, "_hash", None)
        if known is None:
            known = compute(self)
            object.__setattr__(self, "_hash", known)
        return known
    setattr(cls, "__hash__", __hash__)


for _cls in (Prim, Never, Named, Struct, Enum, Tuple, Array, Ptr, NonNull, Skolem, Brand, Ownership, Obligation,
             Exists, Premise, Foreach, Fn, Closure):
    _remember_hash(_cls)


UNIT = permanent(Tuple(()))
BOOL = permanent(Prim("bool"))
U32 = permanent(Prim("u32"))
USIZE = permanent(Prim("usize"))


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


# The operation an instruction performs. The checker's typing rule (`check_instr`) and the C it is
# written as each dispatch on it; a family shares a typing rule and names its member. An operation
# KURS does not know stays an `UnknownOp`, so a program that names one still reads and prints, and
# the checker rejects it. Each one's `text` is how KURS writes it.
class Op(enum.Enum):
    CONST = "const"
    COPY = "copy"
    CONSTRUCT = "construct"
    DESTRUCT = "destruct"
    CONSTRUCT_VARIANT = "construct_variant"
    VARIANT_TAG = "variant_tag"
    INT_CAST = "int_cast"
    FLOAT_CAST = "float_cast"
    TO_PTR = "to_ptr"
    CAST = "cast"
    CALL = "call"
    TRAIT_CALL = "trait_call"
    FN = "fn"
    ALLOCA = "alloca"
    SIZEOF = "sizeof"
    DATA = "data"
    STATIC_BRAND = "static_brand"
    OBLIGATION = "obligation"
    OWNERSHIP = "ownership"
    FRESH = "fresh"
    TRAP = "trap"
    PACK = "pack"
    OPEN = "open"
    PTR_LOAD = "ptr_load"
    PTR_LOAD_VOLATILE = "ptr_load_volatile"
    PTR_STORE = "ptr_store"
    PTR_STORE_VOLATILE = "ptr_store_volatile"
    PTR_OFFSET = "ptr_offset"
    LOAD = "load"
    STORE = "store"
    FOREACH = "foreach"

    @property
    def text(self) -> str:
        return self.value


class ArithOp(enum.Enum):
    """The arithmetic."""
    ADD = "add"
    SUB = "sub"
    MUL = "mul"
    DIV = "div"
    MOD = "mod"

    @property
    def text(self) -> str:
        return self.value


class OrderOp(enum.Enum):
    """The orderings."""
    LT = "lt"
    LE = "le"
    GT = "gt"
    GE = "ge"

    @property
    def text(self) -> str:
        return self.value


class EqualityOp(enum.Enum):
    """The equalities."""
    EQ = "eq"
    NE = "ne"

    @property
    def text(self) -> str:
        return self.value


class BitsOp(enum.Enum):
    """The bit operations."""
    BIT_AND = "bit_and"
    BIT_OR = "bit_or"
    BIT_XOR = "bit_xor"
    SHL = "shl"
    SHR = "shr"

    @property
    def text(self) -> str:
        return self.value


class BitCountOp(enum.Enum):
    """The bit counts of an integer, each a `u32`."""
    COUNT_ONES = "count_ones"
    LEADING_ZEROS = "leading_zeros"
    TRAILING_ZEROS = "trailing_zeros"

    @property
    def text(self) -> str:
        return self.value


class FloatOp(enum.Enum):
    """The float operations: the builtin `sqrt`, and `fneg`, which a minus before a float lowers to."""
    SQRT = "sqrt"
    FNEG = "fneg"

    @property
    def text(self) -> str:
        return self.value


class AtomicOp(enum.Enum):
    """The atomics: one per atomic method of `*T`, written `ptr_atomic_` and the kind, and the fence."""
    LOAD = "ptr_atomic_load"
    STORE = "ptr_atomic_store"
    SWAP = "ptr_atomic_swap"
    COMPARE_EXCHANGE = "ptr_atomic_compare_exchange"
    FETCH_ADD = "ptr_atomic_fetch_add"
    FETCH_SUB = "ptr_atomic_fetch_sub"
    FETCH_AND = "ptr_atomic_fetch_and"
    FETCH_OR = "ptr_atomic_fetch_or"
    FETCH_XOR = "ptr_atomic_fetch_xor"
    FENCE = "fence"

    @property
    def text(self) -> str:
        return self.value

    @property
    def kind(self) -> str:
        """The atomic's kind as its ordering rules and messages name it: `load` for `ptr_atomic_load`."""
        return self.value.removeprefix("ptr_atomic_")


@dataclass(frozen=True)
class UnknownOp:
    text: str


Operation = Op | ArithOp | OrderOp | EqualityOp | BitsOp | BitCountOp | FloatOp | AtomicOp | UnknownOp
KNOWN_OPS: dict[str, Operation] = {m.text: m for family in (Op, ArithOp, OrderOp, EqualityOp, BitsOp, BitCountOp, FloatOp, AtomicOp)
                                   for m in family}


def op_of(text: str) -> Operation:
    """The operation written `text`."""
    return KNOWN_OPS.get(text) or UnknownOp(text)


# The operations that need an unsafe context: the instruction's `(unsafe ...)` marker, or an unsafe function.
UNSAFE_OPS: frozenset[Operation] = frozenset({Op.CAST, Op.ALLOCA, Op.STATIC_BRAND, Op.PTR_LOAD, Op.PTR_STORE, Op.PTR_LOAD_VOLATILE,
                                              Op.PTR_STORE_VOLATILE, Op.PTR_OFFSET}) | frozenset(AtomicOp)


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


def lent_closure(ty: Type, mode: str) -> Type:
    """The closure type `ty` with its code taking the environment as a place lent in `mode`: the type of a
    closure parameter lent `&` or `&mut`, and of a closure literal lent to a call."""
    assert isinstance(ty, Closure)
    code = ty.code
    shared = code.shared | {0} if mode == "&" else code.shared
    return Closure(ty.env, Fn(code.params, code.ret, code.unsafe, code.places | {0}, shared))


def lent_code(ty: Type) -> Optional[Fn]:
    """The code of `ty` when it is a lent closure's type (`lent_closure`), whose code takes its environment
    as a place."""
    if isinstance(ty, Closure) and 0 in ty.code.places:
        return ty.code
    return None


@dataclass(frozen=True, slots=True)
class Value:
    """A value operand, `%x`."""
    name: str

    @property
    def text(self) -> str:
        return self.name

    def __str__(self) -> str:
        return self.text


@dataclass(frozen=True, slots=True)
class Place:
    """A place operand, `&a.b`, holding its written path."""
    name: str

    @property
    def text(self) -> str:
        return self.name

    def __str__(self) -> str:
        return self.text


@dataclass(frozen=True, slots=True)
class RawTarget:
    """The target of a raw pointer, `&*%p`, holding the pointer's value."""
    name: str

    @property
    def text(self) -> str:
        return "&*" + self.name

    def __str__(self) -> str:
        return self.text


@dataclass(frozen=True, slots=True)
class Global:
    """A global name: a callee, trait, method, function or data."""
    name: str

    @property
    def text(self) -> str:
        return self.name

    def __str__(self) -> str:
        return self.text


type Operand = Value | Place | RawTarget | Global


def operand_of(text: str) -> Operand:
    """The operand spelled `text`."""
    if text.startswith("&*"):
        return RawTarget(text[2:])
    if text.startswith("&"):
        return Place(text)
    if text.startswith("%"):
        return Value(text)
    return Global(text)


def operands_of(texts: Iterable[str]) -> tuple[Operand, ...]:
    return tuple(operand_of(t) for t in texts)


def global_position(op: Operation, index: int) -> bool:
    """Whether operand `index` of an `op` instruction always names something global: the function of
    `fn`, the data of `data`, the trait and method of `trait_call` and the mapper of `foreach`, however
    they are spelled. `instr_operands` classifies a call's callee: a value when spelled `%f`, else a
    function."""
    return (op in (Op.FN, Op.DATA) and index == 0) or (op is Op.TRAIT_CALL and index < 2) or \
        (op is Op.FOREACH and index == 1)


def instr_operands(op: Operation, texts: Iterable[str]) -> tuple[Operand, ...]:
    """The operands `texts` of an `op` instruction."""
    return tuple(Global(t) if global_position(op, k) or (op is Op.CALL and k == 0 and not t.startswith("%"))
                 else operand_of(t) for k, t in enumerate(texts))


def operand_texts(args: Iterable[Operand]) -> tuple[str, ...]:
    return tuple(a.text for a in args)


def value_read(arg: Operand) -> Optional[str]:
    """The SSA value an operand reads: `%x`, or the pointer of a raw target `&*%x`; none for a place."""
    match arg:
        case Value(name) | RawTarget(name):
            return name
    return None


def is_lend(arg: Operand) -> bool:
    """A place or the target of a raw pointer: the old `&` spelling."""
    return isinstance(arg, (Place, RawTarget))


@dataclass
class Instr:
    lhs: tuple[str, ...]
    op: Operation
    args: tuple[Operand, ...] = ()
    ty: Optional[Type] = None        # the type operand
    tys: tuple[Type, ...] = ()        # type arguments
    lit: Optional[str] = None
    unsafe: bool = False   # the instruction's discharge marker
    binders: tuple[str, ...] = ()    # `open`'s brand binders
    pos: Optional[Position] = None


@dataclass
class Ret:
    value: Operand
    pos: Optional[Position] = None


@dataclass
class Edge:
    target: str
    args: tuple[Operand, ...] = ()
    tys: tuple[Type, ...] = ()


@dataclass
class Jmp:
    edge: Edge
    pos: Optional[Position] = None


@dataclass
class Jnz:
    cond: Operand
    then: Edge
    other: Edge
    pos: Optional[Position] = None


@dataclass
class Arm:
    variant: str
    edge: Edge


@dataclass
class Switch:
    scrutinee: Operand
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
    # Where a method may be called or named (`fn`) from: ("owner", its module), ("within", scope), or
    # anywhere (None), as its impl is exposed; every other function is called from anywhere.
    exposure: Optional[Exposure] = None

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
    unsafe: bool = False             # its instances take on its obligations, and are unsafe themselves


@dataclass
class Instance:
    trait: str
    params: tuple[Param, ...]
    premises: tuple[Premise, ...]
    head: tuple[Type, ...]            # types, one per trait parameter
    methods: tuple[Fun, ...]         # Funs with bare method names
    module: Optional[ModuleId] = None
    pos: Optional[Position] = None
    unsafe: bool = False             # an instance of an unsafe trait, as it must be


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


def reverse_postorder(entry: Block, successors: Callable[[Block], Iterable[Block]]) -> list[Block]:
    """The blocks `entry` reaches, in reverse postorder of a depth-first walk that takes each block's
    successors in order."""
    post: list[Block] = []
    seen = {entry.label}
    stack = [(entry, iter(successors(entry)))]
    while stack:
        block, targets = stack[-1]
        for target in targets:
            if target.label not in seen:
                seen.add(target.label)
                stack.append((target, iter(successors(target))))
                break
        else:
            stack.pop()
            post.append(block)
    return post[::-1]
