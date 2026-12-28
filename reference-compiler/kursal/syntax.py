"""The surface AST, and the entry points to the parser.

Parsing builds the written syntax. Resolution adds name references; signatures
translate declarations and cache constants separately. Inference annotates body
nodes in place for lowering. Comments beside annotation fields name their
producer and consumer; an annotation without a default is absent until filled.
Fields marked init=False are excluded from parsed-syntax equality and repr.
Lookup-only paths and subexpressions folded as constants need not have a ty.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Literal, Optional
from .sexpr import Position


if TYPE_CHECKING:
    from .resolve import Decl
    from . import core as C
    from .infer import Callee, Capture, FnCall, TraitCall, VariantCall
    from .sigs import ConstValue


class ResolvedName:
    """Resolution -> signatures/inference/lowering: what a name or trait premise denotes.

    None before resolution, or where no reference is needed (e.g. a builtin
    struct-literal path). Local references carry names; inference supplies IDs.
    """
    ref: Optional[NameRef] = None


@dataclass
class Inferred:
    """Inference -> lowering: the node's core type, normalized by FnInfer.finish.

    Filled on expressions and patterns visited by inference, and on variant
    cases (their payload type). It is absent on wildcard and value cases.
    """
    ty: C.Type = field(init=False, repr=False, compare=False)


# ------------------------------------------------------------------ types --

@dataclass
class TName(ResolvedName):
    path: NamePath            # name segments
    args: tuple[Type, ...] = ()
    determined: int = 0    # how many trailing args follow `->`
    pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its first segment


@dataclass
class TPtr:
    inner: Type


@dataclass
class TNever:
    pass


@dataclass
class TTuple:
    elems: tuple[Type, ...]


@dataclass
class TArray:
    elem: Type
    length: Expr         # an expression


LENDS = ("&", "&mut")  # the lend operators, shared `&` and exclusive `@`, as the tree spells them


@dataclass
class TFn:
    params: tuple[tuple[str, Type], ...]          # ((lend, type), ...); lend is "", "&" or "&mut"
    ret: Type
    unsafe: bool = False


@dataclass
class TClosure:
    env: Optional[Type]
    params: tuple[tuple[str, Type], ...]          # ((lend, type), ...); lend is "", "&" or "&mut"
    ret: Type


@dataclass
class TExists:
    brands: tuple[str, ...]
    body: Type
    brand_pos: tuple[Position, ...] = field(default=(), init=False, repr=False, compare=False)   # each binder's


@dataclass
class TForeach:
    binder: str
    indirect: bool
    source: Type
    body: Type
    pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its `foreach`



@dataclass
class TBrand:
    label: str


@dataclass
class TIgnored:
    pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its `_`


# ----------------------------------------------------------- expressions --

@dataclass
class Lit(Inferred):
    kind: Literal["int", "float", "str", "bool"]              # a byte literal is an int
    value: int | str | bool
    suffix: Optional[str] = None
    pos: Optional[Position] = None


# The names of the parameters of the closure an f-string argument is: no source name, so no `{x}` part
# can mean them.
FSTRING_CONTEXT, FSTRING_WRITER = "cx$", "out$"

# What a `_` parameter or loop binder binds, with its position after it: no source name, and a name
# lowering knows is bound to nothing.
UNNAMED = "_#"


@dataclass
class FStr(Inferred):
    parts: tuple[str | Expr, ...]           # str or expression, in order
    pos: Optional[Position] = None
    # Inference -> lowering: the indexes of the `{x}` parts of type `Str['static]`, written as text is.
    static_parts: set[int] = field(default_factory=set, init=False, repr=False, compare=False)
    # Inference -> lowering: the `{f}` parts that name a closure lent to the function, by index, and the
    # mode `f` lends its environment in: each is called `f(&cx, w)`, with `w` the writer so far.
    calls: dict[int, str] = field(default_factory=dict, init=False, repr=False, compare=False)


@dataclass
class Path(ResolvedName, Inferred):
    segments: tuple[tuple[str, tuple[Type, ...]], ...]        # ((name, type args), ...)
    pos: Optional[Position] = None
    determined: tuple[int, ...] = ()    # per segment: how many trailing type args follow `->`
    # Inference -> lowering: binding ID for a local, or folded value for a constant.
    binder: int = field(init=False, repr=False, compare=False)
    folded: Optional[ConstValue] = field(default=None, init=False, repr=False, compare=False)
    # Inference -> lowering: function value or variant constructor (including direct variant calls).
    call: Optional[FnCall | VariantCall] = field(default=None, init=False, repr=False, compare=False)
    # Resolution -> inference: the type alias a method is named through (`Count::make`), whose body the
    # method's impl target must agree with.
    qualifier: Optional[Decl] = field(default=None, init=False, repr=False, compare=False)

    @property
    def names(self) -> NamePath:
        return tuple(s[0] for s in self.segments)


@dataclass
class Tuple(Inferred):
    elems: tuple[Expr, ...]
    pos: Optional[Position] = None


@dataclass
class Array(Inferred):
    elems: tuple[Expr, ...]
    fill: bool = False     # a trailing `..` repeats the last element
    pos: Optional[Position] = None


@dataclass
class StructLit(Inferred):
    path: Path
    fields: tuple[tuple[str, Optional[Expr]], ...]          # ((name, expr or None for shorthand), ...)
    spread: Optional[str] = None
    pos: Optional[Position] = None
    # Inference -> lowering: shorthand fields' local IDs; spread_id only when spread is written.
    field_ids: dict[str, int] = field(init=False, repr=False, compare=False)
    spread_id: int = field(init=False, repr=False, compare=False)


@dataclass
class ForeachLit(Inferred):
    """`(foreach ... => ...).{ a: x, .. }` or `(foreach ... => ...).(x, ..)`: a value built at the `foreach`
    type written first, from one component per row of its source."""
    type: Type
    fields: Optional[tuple[tuple[str, Optional[Expr]], ...]]   # `.{ .. }`: as `StructLit`'s, or None
    elems: Optional[tuple[Expr, ...]]                          # `.( .. )`, or None
    pos: Optional[Position] = None
    # Inference -> lowering: shorthand fields' local IDs.
    field_ids: dict[str, int] = field(init=False, repr=False, compare=False)


@dataclass
class Block(Inferred):
    stmts: tuple[Statement, ...]
    tail: Optional[Expr] = None
    pos: Optional[Position] = None
    end: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its `}`


@dataclass
class If(Inferred):
    cond: Expr
    then: Block
    other: Optional[Block | If] = None   # Block, If, or None
    pos: Optional[Position] = None


@dataclass
class Case(Inferred):
    """An arm alternative; a variant case's inferred `ty` is its payload type."""
    kind: Literal["variant", "wild", "value"]              # variant wild value
    path: Optional[Path] = None
    binders: Optional[tuple[str, ...]] = None  # None: no parentheses written
    low: Optional[Lit] = None     # value cases: Lit
    high: Optional[Lit] = None
    pos: Optional[Position] = None
    # Inference -> lowering, variant cases only: payload binding IDs; None for each `_`.
    binder_ids: list[Optional[int]] = field(init=False, repr=False, compare=False)
    # Inference -> lowering, variant cases only: the variant, written bare or as a path.
    label: str = field(init=False, repr=False, compare=False)


@dataclass
class Arm:
    cases: tuple[Case, ...]
    body: Expr
    pos: Optional[Position] = None


@dataclass
class Match(Inferred):
    scrutinee: Expr      # a lent scrutinee is `match &x` (shared) or `match @x` (exclusive)
    arms: tuple[Arm, ...]
    pos: Optional[Position] = None
    # Inference -> lowering: scrutinee lends a place; payload bindings become place aliases.
    lent: bool = field(init=False, repr=False, compare=False)


@dataclass
class Closure(Inferred):
    params: tuple[tuple[str, str, Optional[Type]], ...]          # ((lend, name, type or None), ...); lend is "", "&" or "&mut"
    ret: Optional[Type]
    body: Expr
    pos: Optional[Position] = None
    # Inference -> lifted-function lowering: parameter IDs and captures in first-use order.
    param_ids: list[int] = field(init=False, repr=False, compare=False)
    captures: tuple[Capture, ...] = field(init=False, repr=False, compare=False)
    # Parsing -> inference: written as a call argument; a closure that captures is written nowhere else.
    argument: bool = field(default=False, init=False, repr=False, compare=False)
    # Inference -> lowering: the captures its body assigns or lends `@`.
    changed: frozenset[int] = field(default=frozenset(), init=False, repr=False, compare=False)


@dataclass
class Return(Inferred):
    value: Optional[Expr] = None
    pos: Optional[Position] = None


@dataclass
class Break(Inferred):
    """`break`: leaves the innermost loop of its function."""
    pos: Optional[Position] = None


@dataclass
class Continue(Inferred):
    """`continue`: starts the next pass of the innermost loop of its function."""
    pos: Optional[Position] = None


@dataclass
class Pack(Inferred):
    brands: tuple[str, ...]
    value: Expr
    pos: Optional[Position] = None
    witnesses: tuple[C.Type, ...] = field(init=False, repr=False, compare=False)


@dataclass
class Foreach(Inferred):
    name: str
    binder: Optional[str]
    source: Expr
    body: Block
    pos: Optional[Position] = None
    # Inference -> mapper lowering: item binding ID and captures in first-use order.
    name_id: int = field(init=False, repr=False, compare=False)
    captures: tuple[Capture, ...] = field(init=False, repr=False, compare=False)


@dataclass
class Binop(Inferred):
    op: str                # + - * / % & | ^ << >> == != < <= > >= && ||
    left: Expr
    right: Expr
    pos: Optional[Position] = None


@dataclass
class Unary(Inferred):
    op: str                # - ! * & unsafe
    operand: Expr
    pos: Optional[Position] = None
    # `&(e)...`, `-(e)...`: the parenthesized group right after the `&` or `-`, which `operand` starts with
    group: Optional[Expr] = field(default=None, init=False, repr=False, compare=False)
    # set by inference: the `&` lends a temporary holding the operand's value
    temporary: bool = field(default=False, init=False, repr=False, compare=False)


@dataclass
class Cast(Inferred):
    value: Expr
    type: Type
    pos: Optional[Position] = None


@dataclass
class UnsafeStore(Inferred):
    pointer: Expr
    value: Expr
    pos: Optional[Position] = None


@dataclass
class Field(Inferred):
    value: Expr
    name: str
    pos: Optional[Position] = None


@dataclass
class Index(Inferred):
    value: Expr
    index: int
    pos: Optional[Position] = None


@dataclass
class Call(Inferred):
    callee: Expr
    args: tuple[Expr, ...]
    construct: bool = False          # written `Name.(args)`: a tuple's or a variant's construction
    pos: Optional[Position] = None
    # Inference -> lowering: resolved call target; filled before FnInfer.finish succeeds.
    call: Optional[Callee] = field(default=None, init=False, repr=False, compare=False)
    # Parsed: `x.&m()` or `x.@m()` marks the call lending its receiver, in that mode ("&" or "&mut").
    lend_marked: str = field(default="", init=False, repr=False, compare=False)


@dataclass
class Try(Inferred):
    value: Expr
    pos: Optional[Position] = None
    # Inference -> lowering: validated enum family selects success/failure variants.
    kind: Literal["option", "result"] = field(init=False, repr=False, compare=False)


# ------------------------------------------------------- statements, patterns --

@dataclass
class Let:
    pattern: Pattern
    type: Optional[Type]
    value: Expr
    brands: tuple[str, ...] = ()     # `let exists 'a. ...`
    mutable: bool = False            # written `var`: every name the pattern binds may change
    pos: Optional[Position] = None
    opened_brands: tuple[str, ...] = field(init=False, repr=False, compare=False)


@dataclass
class Assign:
    target: Expr
    value: Expr
    pos: Optional[Position] = None


@dataclass
class ExprStmt:
    value: Expr
    pos: Optional[Position] = None


@dataclass
class While(Inferred):
    cond: Expr
    body: Block
    pos: Optional[Position] = None


@dataclass
class For(Inferred):
    name: str
    iterator: Expr
    body: Block
    pos: Optional[Position] = None
    # Inference -> lowering: item binding, next() result type, and explicit Iterate call.
    binder: int = field(init=False, repr=False, compare=False)
    option: C.Type = field(init=False, repr=False, compare=False)
    next_call: TraitCall = field(init=False, repr=False, compare=False)


@dataclass
class PBind(Inferred):
    name: str
    # Inference -> lowering: the binding introduced by this pattern.
    binder: int = field(init=False, repr=False, compare=False)


@dataclass
class PWild(Inferred):
    pass


@dataclass
class PTuple(Inferred):
    elems: tuple[Pattern, ...]


@dataclass
class PArray(Inferred):
    elems: tuple[Pattern, ...]


@dataclass
class PStruct(Inferred):
    fields: tuple[tuple[str, Pattern], ...]          # ((field name, pattern), ...)
    rest: Optional[str] = None
    # Inference -> lowering: rest-bundle binding ID, only when rest is written.
    rest_id: int = field(init=False, repr=False, compare=False)


# ------------------------------------------------------------------ items --

class Declaration:
    """A forall header may come before a type, function, extern, impl, trait or instance declaration,
    and before an impl's method."""
    forall: Optional[Forall] = None


@dataclass
class Attribute:
    """`#[NAME]` or `#[NAME(ARG, ...)]` before a declaration. The parser accepts only the attributes in
    `parser.ATTRIBUTES`, each where it applies."""
    name: str
    args: tuple[str, ...] = ()
    pos: Optional[Position] = None


@dataclass
class Forall:
    params: tuple[str, ...]          # names; brands keep their quote
    determined: tuple[str, ...] = () # params after `->`
    premises: tuple[tuple[NamePath, TypeArgs], ...] = ()   # ((trait path, type args), ...)


@dataclass
class Param:
    name: str
    type: Optional[Type] = None
    lend: str = ""         # "&" for `&name: T` or `&self` (shared), "&mut" for `@name: T` or `@self` (exclusive)
    pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class Use(Declaration):
    tree: UseTree            # (path, star, children, alias)
    export: bool = False
    pos: Optional[Position] = None


@dataclass
class Struct(Declaration):
    name: str              # a linear type's name ends with `!`
    fields: tuple[tuple[str, Type], ...]          # ((name, type), ...)
    exposed: Optional[Visibility] = None # None (restricted) or Visibility
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    name_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class TupleDecl(Declaration):
    name: str              # a linear type's name ends with `!`
    elems: tuple[Type, ...]
    exposed: Optional[Visibility] = None
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    name_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class EnumDecl(Declaration):
    name: str              # a linear type's name ends with `!`
    variants: tuple[tuple[str, tuple[Type, ...]], ...]        # ((name, payload types), ...)
    exposed: Optional[Visibility] = None
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    name_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class TypeAlias(Declaration):
    """`type Name = Type;`: another name for its body, which resolution and signatures put in its place
    wherever it is written."""
    name: str              # a linear type's name ends with `!`
    body: Type
    exposed: Optional[Visibility] = None    # never accepted: an alias has no representation of its own
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    name_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class PremiseDecl(Declaration):
    """`forall In -> Out. premise Name = Trait[In -> Out], ...;`: a name for its premises, which signatures
    put in its place wherever it is written as a premise."""
    name: str
    premises: tuple[tuple[NamePath, TypeArgs], ...]   # ((trait or named premise path, type args), ...)
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    name_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


@dataclass
class Fn(Declaration):
    name: str
    params: tuple[Param, ...]
    ret: Optional[Type]
    body: Optional[Block] = None     # None: a signature
    unsafe: bool = False
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    attributes: tuple[Attribute, ...] = ()
    # Inference -> lowering, functions with bodies only: IDs in parameter order.
    param_ids: list[int] = field(init=False, repr=False, compare=False)


@dataclass
class Extern(Declaration):
    abi: str
    name: str
    params: tuple[Param, ...]
    ret: Optional[Type]
    pos: Optional[Position] = None
    abi_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its string's
    ret_pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)   # its result type's


@dataclass
class Const(Declaration):
    name: str
    type: Type
    value: Expr
    pos: Optional[Position] = None
    # Local constants only: inference -> lowering, binding ID and folded value.
    # Declaration constants use Signatures.consts; these fields remain absent there.
    binder: int = field(init=False, repr=False, compare=False)
    folded: ConstValue = field(init=False, repr=False, compare=False)


@dataclass
class Impl(Declaration):
    type: Type
    items: tuple[Fn | Const, ...]
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    exposed: Optional[Visibility] = None  # None: its methods and consts are its module's own


@dataclass
class TraitDecl(Declaration):
    name: str
    methods: tuple[Fn, ...]
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    unsafe: bool = False             # an `unsafe trait`: its instances take on its obligations


@dataclass
class InstanceDecl(Declaration):
    type: Type
    methods: tuple[Fn, ...]
    forall: Optional[Forall] = None
    pos: Optional[Position] = None
    unsafe: bool = False             # an `unsafe instance`, of an unsafe trait


# The parser's categories are explicit unions, with no generic tagged nodes.
type NamePath = tuple[str, ...]
type Type = (
    TName | TPtr | TNever | TTuple | TArray | TFn | TClosure
    | TExists | TForeach | TBrand | TIgnored
)
type Expr = (
    Lit | FStr | Path | Tuple | Array | StructLit | ForeachLit | Block | If | Match
    | Closure | Return | Break | Continue | Pack | Foreach | Binop | Unary | Cast | UnsafeStore
    | Field | Index | Call | Try | While | For
)
type Pattern = PBind | PWild | PTuple | PArray | PStruct
type Statement = Let | Assign | ExprStmt | Const
type Item = (
    Use | Struct | TupleDecl | EnumDecl | TypeAlias | PremiseDecl | Fn | Extern
    | Const | Impl | TraitDecl | InstanceDecl
)
type UseTree = tuple[NamePath, bool, tuple[UseTree, ...], Optional[str], Position]   # (path, star, children, alias, where it starts)


# ----------------------------------------------------------------- tokens --

INT_SUFFIXES = ("isize", "usize", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64")


def split_suffix(text: str, suffixes: Iterable[str]) -> tuple[str, Optional[str]]:
    for s in suffixes:
        if text.endswith(s):
            return text[:-len(s)], s
    return text, None


@dataclass
class Visibility:
    scope: Optional[NamePath] = None  # None: exposed everywhere


@dataclass
class TypeArgs(ResolvedName):
    args: tuple[Type, ...]
    determined: int
    # a premise's: where its trait's path starts
    pos: Optional[Position] = field(default=None, init=False, repr=False, compare=False)


# ----------------------------------------------------------------- parsing --

def parse_expr(text: str) -> Expr:
    """One expression."""
    from .parser import parse_expr as parse_one
    return parse_one(text)


def parse(text: str, filename: str = "<input>",
          refuse: Optional[Callable[[str, Position], None]] = None) -> list[Item]:
    """The items of one source file; `refuse` is called with its first `unsafe` or `extern` token, if any."""
    from .parser import parse as parse_items
    return parse_items(text, filename, refuse)

# References keep their discriminants, so consumers can narrow their payloads.
type DeclRef = tuple[Literal["decl"], Decl]
type VariantRef = tuple[Literal["variant"], Decl, str]
type TraitMethodRef = tuple[Literal["trait_method"], Decl, str]
type BuiltinRef = tuple[Literal["builtin"], str]
type NameRef = (
    DeclRef | VariantRef | TraitMethodRef
    | tuple[Literal["assoc"], str, str]
    | tuple[Literal["param", "prim", "builtin", "local"], str]
)
