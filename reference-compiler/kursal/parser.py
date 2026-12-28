"""A hand-written recursive-descent parser for Kursal source, building the AST of `syntax.py`.

The current token decides every choice but one, `unsafe instance`, which looks at the next. The parser
never backtracks.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from typing import Never, Optional
from bisect import bisect_right

from . import syntax as S
from .core import LITERAL_BITS
from .sexpr import ESCAPES, KursError, Position

# The attributes a declaration may carry: each name, with the argument lists it takes. Every one goes
# before a function with a body.
ATTRIBUTES: dict[str, tuple[tuple[str, ...], ...]] = {
    "inline": (("never",), ("always",)),
}

KEYWORDS = frozenset(
    "use export struct tuple enum type premise fn extern impl trait instance const forall where as exposed unsafe "
    "closure exists foreach of in for while break continue if else match let var return pack true false self _".split())

SCAN = re.compile(r"""
  (?P<ws>[ \t\n\v\f\r]+|//[^\n]*|/\*(?:.|\n)*?\*/)
 |(?P<FSTRING_START>f")
 |(?P<BYTE>b'(?:\\x[0-9a-fA-F]{2}|\\.|[^'\\])')
 |(?P<STRING>"(?:\\.|[^"\\])*")
 |(?P<BRAND>'[A-Za-z0-9_]+)
 |(?P<FLOAT>[0-9][0-9_]*(?:\.[0-9][0-9_]*(?:[eE][+-]?[0-9][0-9_]*)?|[eE][+-]?[0-9][0-9_]*)(?:f32|f64)?
           |[0-9][0-9_]*(?:f32|f64))
 |(?P<INT>(?:0x[0-9a-fA-F_]+|0o[0-7_]+|0b[01_]+|[0-9][0-9_]*)(?:i8|i16|i32|i64|isize|u8|u16|u32|u64|usize)?)
 |(?P<TUPLE_INDEX>\.[0-9]+)
 |(?P<NAME>[A-Za-z_][A-Za-z0-9_]*(?:!(?!=))?)
 |(?P<OP>\#\[|\.\.=|\.\{|\.\(|\.\.|::|->|=>|==|!=|<=|>=|<<|>>|\|\||&&|[-+*/%&|^!<>=.,;:()\[\]{}?@])
""", re.VERBOSE)

# The tokens that are numbers, which end where a name could not continue them.
NUMBERS = frozenset(("INT", "FLOAT", "TUPLE_INDEX"))
NAME_CHAR = re.compile("[A-Za-z0-9_]")


def digits_value(digits: str, base: int) -> int:
    """The value of `digits` in `base`, or 2^64 for any past 64 bits. Past 64 significant digits no base's value
    fits, and Python converts only so many digits at once; leading zeros, however many, are none of them."""
    significant = digits.lstrip("0")
    return int(significant or "0", base) if len(significant) <= 64 else 1 << 64


def lent_fstring(arg: S.Expr) -> S.Expr:
    """An f-string argument is a closure lent shared to the call, `&|&cx, out| f"...".write(&cx, out)`: it
    writes into the writer it is given, its `{x}` parts read through the context it is lent."""
    if not isinstance(arg, S.FStr):
        return arg
    pos = arg.pos
    write = S.Call(S.Field(arg, "write", pos),
                   (S.Unary("&", S.Path(((S.FSTRING_CONTEXT, ()),), pos), pos), S.Path(((S.FSTRING_WRITER, ()),), pos)),
                   False, pos)
    return S.Unary("&", S.Closure((("&", S.FSTRING_CONTEXT, None), ("", S.FSTRING_WRITER, None)), None, write, pos), pos)


@dataclass(slots=True)
class Tok:
    kind: str
    text: str
    line: int
    col: int
    start: int
    end: int


# ------------------------------------------------------------------ lexer --

class Lexer:
    """Tokens of a whole file. After `f"` the text is scanned in a mode of its own: FSTRING_TEXT up to a `{`
    (FSTRING_OPEN; `{{` and `}}` stand for the brace), then ordinary tokens up to the matching `}`
    (FSTRING_CLOSE; braces nest, so an interpolation may hold braces and f-strings of its own), then
    more text, until the closing quote (FSTRING_END). A text token is always produced, possibly empty."""

    def __init__(self, text: str, filename: str) -> None:
        self.text, self.filename, self.i = text, filename, 0
        self.lines = [0] + [m.end() for m in re.finditer("\n", text)]

    def loc(self, offset: int) -> Position:
        line = bisect_right(self.lines, offset)
        return line, offset - self.lines[line - 1] + 1

    def tok(self, kind: str, text: str, start: int, end: int) -> Tok:
        return Tok(kind, text, *self.loc(start), start, end)

    def run(self) -> list[Tok]:
        out: list[Tok] = []
        self.expression(out, nested=False)
        out.append(self.tok("EOF", "", len(self.text), len(self.text)))
        return out

    def fail(self, offset: int) -> Never:
        line, col = self.loc(offset)
        if offset < len(self.text) and not self.text[offset].isascii():
            # Source is ASCII outside strings and comments: names, and the whitespace between tokens.
            raise KursError(f"{self.filename}:{line}:{col}: U+{ord(self.text[offset]):04X} is not ASCII, which source "
                            f"is outside strings and comments")
        raise KursError(f"{self.filename}:{line}:{col}: syntax error")

    def expression(self, out: list[Tok], nested: bool) -> Optional[tuple[int, int]]:
        """Tokens up to the end of the text; in an interpolation, up to its closing `}`, whose span is returned."""
        text, depth = self.text, 0
        while True:
            m = SCAN.match(text, self.i)
            if m is not None and m.lastgroup == "OP" and text.startswith("/*", self.i):
                line, col = self.loc(self.i)     # the block comment alternative found no `*/`
                raise KursError(f"{self.filename}:{line}:{col}: unterminated block comment")
            if m is None:
                if self.i < len(text):
                    self.fail(self.i)
                if nested:
                    raise KursError("unterminated f-string interpolation")
                return None
            start, self.i, kind = m.start(), m.end(), m.lastgroup
            assert kind is not None  # Every scanner alternative has a named group.
            if kind == "ws":
                continue
            word = m.group()
            if kind in NUMBERS and self.i < len(text) and NAME_CHAR.fullmatch(text[self.i]):
                line, col = self.loc(start)      # `1u32as`, `123abc`, `0x1g`: no name continues a number
                raise KursError(f"{self.filename}:{line}:{col}: a literal ends where a name may not continue it")
            if kind == "FSTRING_START":
                out.append(self.tok(kind, word, start, self.i))
                self.fstring(out)
                continue
            if kind == "NAME" and word.removesuffix("!") in KEYWORDS:
                if word.endswith("!"):             # a keyword never takes the `!`: `return!x` is `return !x`
                    word, self.i = word[:-1], self.i - 1
                kind = word
            elif kind == "OP":
                kind = word
                if nested and word in ("{", ".{"):
                    depth += 1
                elif nested and word == "}":
                    if depth == 0:
                        return start, self.i
                    depth -= 1
            out.append(self.tok(kind, word, start, self.i))

    def fstring(self, out: list[Tok]) -> None:
        text, i = self.text, self.i
        while True:
            chunk, begin = [], i
            while True:
                if i >= len(text):
                    raise KursError("unterminated f-string")
                ch = text[i]
                if ch == "\\":                                    # `\xHH`, or `\` and one character
                    width = 4 if text[i + 1:i + 2] == "x" and hex_digits(text[i + 2:i + 4]) else 2
                    chunk.append(text[i:i + width])
                    i += width
                elif ch in "{}" and text[i + 1:i + 2] == ch:
                    chunk.append(ch)
                    i += 2
                elif ch == "}":
                    line, col = self.loc(begin)
                    raise KursError(f"{line}:{col}: a lone '}}' in an f-string")
                elif ch in '{"':
                    break
                else:
                    chunk.append(ch)
                    i += 1
            out.append(self.tok("FSTRING_TEXT", "".join(chunk), begin, i))
            if text[i] == '"':
                out.append(self.tok("FSTRING_END", '"', i, i + 1))
                self.i = i + 1
                return
            out.append(self.tok("FSTRING_OPEN", "{", i, i + 1))
            self.i = i + 1
            closing = self.expression(out, nested=True)
            assert closing is not None  # A nested scan returns its closing brace or raises.
            start, end = closing
            out.append(self.tok("FSTRING_CLOSE", "}", start, end))
            i = self.i


# ----------------------------------------------------------------- parser --

BLOCK_LIKE = frozenset(("{", "if", "match", "while", "for", "foreach"))
EXPR_START = BLOCK_LIKE | frozenset((
    "INT", "FLOAT", "BYTE", "STRING", "FSTRING_START", "true", "false", "NAME", "self", "(", "[",
    "-", "!", "*", "&", "@", "unsafe", "|", "||", "return", "break", "continue", "pack"))
LEVELS = (("||",), ("&&",), ("==", "!=", "<=", ">=", "<", ">"), ("|",), ("^",), ("&",), ("<<", ">>"),
          ("+", "-"), ("*", "/", "%"))
COMPARE = 2
# The deepest a file nests expressions, blocks, types, patterns and `use` trees: every phase walks a
# nest by recursion, and this bounds the stack it takes. A chain of binary operators is not a nest.
NESTING = 128
STATEMENTS = (S.Let, S.Assign, S.ExprStmt, S.Const)


class Parser:
    def __init__(self, tokens: list[Tok], filename: str) -> None:
        self.t, self.i, self.filename, self.depth = tokens, 0, filename, 0

    # ---- tokens
    @property
    def k(self) -> str:
        return self.t[self.i].kind

    def pos(self) -> Position:
        t = self.t[self.i]
        return (t.line, t.col)

    def next(self) -> Tok:
        tok = self.t[self.i]
        if tok.kind != "EOF":
            self.i += 1
        return tok

    def eat(self, kind: str) -> Optional[Tok]:
        if self.k == kind:
            return self.next()
        return None

    def expect(self, kind: str) -> Tok:
        if self.k != kind:
            self.fail()
        return self.next()

    def fail(self, message: str = "syntax error") -> Never:
        t = self.t[self.i]
        raise KursError(f"{self.filename}:{t.line}:{t.col}: {message}")

    def enter(self) -> None:
        """One level of nesting more; `leave` ends it."""
        self.depth += 1
        if self.depth > NESTING:
            t = self.t[self.i]
            raise KursError(f"{self.filename}:{t.line}:{t.col}: nested too deeply (the limit is {NESTING} levels)")

    def leave(self, levels: int = 1) -> None:
        self.depth -= levels

    def list_until[T](self, close: str, item: Callable[[], T]) -> list[T]:
        """`item ("," item)* ","? close`, possibly empty."""
        out = []
        while self.k != close:
            out.append(item())
            if not self.eat(","):
                break
        self.expect(close)
        return out

    def name(self) -> str:
        """A name that is not a type's: it never ends with `!`."""
        if self.k == "NAME" and self.t[self.i].text.endswith("!"):
            t = self.t[self.i]
            raise KursError(f"{self.filename}:{t.line}:{t.col}: only a linear type's name ends with !")
        return self.expect("NAME").text

    def segment(self) -> str:
        """A segment of a path, which may name a linear type."""
        return self.expect("NAME").text

    # ---- items
    def file(self) -> list[S.Item]:
        items = []
        while self.k != "EOF":
            items.append(self.item())
        return items

    def item(self) -> S.Item:
        attributes = self.attributes()
        if self.k != "forall":
            return self.attach(attributes, self.item_body())
        forall = self.forall()
        if self.k in ("use", "export", "const"):
            self.error(self.t[self.i], "`forall` comes before a struct, tuple, enum, type alias, premise, function, impl, trait or instance")
        decl = self.item_body()
        decl.forall = forall
        return self.attach(attributes, decl)

    def attributes(self) -> list[tuple[Tok, S.Attribute]]:
        """`("#[" NAME ("(" NAME ("," NAME)* ","? ")")? "]")*`: each attribute, checked against `ATTRIBUTES`,
        with the token it starts at."""
        out: list[tuple[Tok, S.Attribute]] = []
        while self.k == "#[":
            tok = self.next()
            name = self.name()
            args: list[str] = []
            if self.eat("("):
                args = [self.name()]
                if self.eat(","):
                    args += self.list_until(")", self.name)
                else:
                    self.expect(")")
            self.expect("]")
            forms = ATTRIBUTES.get(name)
            if forms is None:
                self.error(tok, f"unknown attribute `{name}`")
            if tuple(args) not in forms:
                written = " or ".join(f"`{attribute_text(S.Attribute(name, form))}`" for form in forms)
                self.error(tok, f"the attribute `{name}` is written {written}")
            if any(other.name == name for _, other in out):
                self.error(tok, f"the attribute `{name}` is written twice")
            out.append((tok, S.Attribute(name, tuple(args), (tok.line, tok.col))))
        return out

    def attach[D](self, attributes: list[tuple[Tok, S.Attribute]], decl: D) -> D:
        """`decl` with `attributes`, each of which goes before a function with a body."""
        if not attributes:
            return decl
        if not isinstance(decl, S.Fn) or decl.body is None:
            tok, attribute = attributes[0]
            self.error(tok, f"`{attribute_text(attribute)}` goes before a function with a body")
        decl.attributes = tuple(attribute for _, attribute in attributes)
        return decl

    def brands(self) -> tuple[str, ...]:
        return self.positioned_brands()[0]

    def positioned_brands(self) -> tuple[tuple[str, ...], tuple[Position, ...]]:
        """`BRAND ("," BRAND)* ","? "."`: nonempty; the brands, and where each is."""
        positions = [self.pos()]
        brands = [self.expect("BRAND").text]
        while self.eat(",") and self.k != ".":
            positions.append(self.pos())
            brands.append(self.expect("BRAND").text)
        self.expect(".")
        return tuple(brands), tuple(positions)

    def forall_params(self) -> list[str]:
        """`PARAM ("," PARAM)* ","?`, its type parameters before its brands, as written types give them."""
        params: list[str] = []
        while not params or self.eat(",") and self.k != ".":
            if self.k == "NAME":
                if params and params[-1].startswith("'"):
                    self.fail("a type parameter comes before every brand")
                params.append(self.name())
            else:
                params.append(self.expect("BRAND").text)
        return params

    def forall(self) -> S.Forall:
        self.expect("forall")
        params, determined, premises = self.forall_params(), [], []
        if self.eat("->"):
            determined = self.forall_params()
        if self.eat("where"):
            premises = [self.premise()]
            while self.eat(",") and self.k != ".":
                premises.append(self.premise())
        self.expect(".")
        return S.Forall(tuple(params), tuple(determined), tuple(premises))

    def premise(self) -> tuple[S.NamePath, S.TypeArgs]:
        start = self.pos()
        path = self.path()
        self.expect("[")
        args = self.type_args()
        self.expect("]")
        args.pos = start
        return (path, args)

    def item_body(self) -> S.Item:
        k, start = self.k, self.pos()
        if k == "use" or k == "export":
            return self.use_decl(start)
        if k in ("exposed", "struct", "tuple", "enum", "type"):
            return self.aggregate()
        if k == "unsafe":
            self.next()
            if self.k == "trait":
                return self.trait_decl(start, unsafe=True)
            if self.k == "instance":
                return self.instance(start, unsafe=True)
            return self.fn_decl(start, unsafe=True)
        if k == "instance":
            return self.instance(start)
        if k == "premise":
            return self.premise_decl(start)
        if k == "fn":
            return self.fn_decl(start)
        if k == "extern":
            return self.extern()
        if k == "impl":
            return self.impl()
        if k == "trait":
            return self.trait_decl(start)
        if k == "const":
            return self.const_decl()
        self.fail()

    def use_tree(self) -> S.UseTree:
        start = self.pos()
        self.enter()
        names, star = [self.segment()], False
        children: tuple[S.UseTree, ...] = ()
        alias: Optional[str] = None
        while self.eat("::"):
            if self.k == "NAME":
                names.append(self.next().text)
            elif self.eat("*"):
                star = True
                break
            elif self.eat("{"):
                children = tuple(self.list_until("}", self.use_tree))
                break
            else:
                self.fail()
        if not star and not children and self.eat("as"):    # `as` after `::*` or `::{...}` renames nothing
            alias = self.segment()
        self.leave()
        return (tuple(names), star, children, alias, start)

    def path(self) -> S.NamePath:
        names = [self.segment()]
        while self.eat("::"):
            names.append(self.segment())
        return tuple(names)

    def use_decl(self, start: Position) -> S.Item:
        """`use tree;`, or `export tree;`, which also makes the names the module's."""
        export = self.k == "export"
        self.next()
        tree = self.use_tree()
        self.expect(";")
        return S.Use(tree, export, start)

    def trait_decl(self, start: Position, unsafe: bool = False) -> S.Item:
        """`trait Name { methods }`: each method with its attributes and quantifier; `start` and `unsafe`
        are given when the caller read an `unsafe`."""
        self.next()
        name = self.name()
        self.expect("{")
        methods = []
        while self.k != "}":
            attributes = self.attributes()
            forall = self.forall() if self.k == "forall" else None
            method = self.trait_method()
            method.forall = forall
            methods.append(self.attach(attributes, method))
        self.next()
        return S.TraitDecl(name, tuple(methods), None, start, unsafe)

    def aggregate(self) -> S.Struct | S.TupleDecl | S.EnumDecl | S.TypeAlias | S.Impl:
        start, exposed = self.pos(), None
        if self.eat("exposed"):
            scope = None
            if self.eat("("):
                scope = self.path()
                self.expect(")")
            exposed = S.Visibility(scope)
        kind = self.k
        if kind == "type":
            return self.type_alias(start, exposed)
        if kind == "impl":
            impl = self.impl()
            impl.pos, impl.exposed = start, exposed
            return impl
        if kind == "instance" or kind == "unsafe" and self.t[self.i + 1].kind == "instance":
            self.error(self.t[self.i], "an instance is not exposed; its methods are the trait's")
        if kind not in ("struct", "tuple", "enum"):
            self.fail()
        self.next()
        name_pos = self.pos()
        name = self.segment()
        decl: S.Struct | S.TupleDecl | S.EnumDecl
        if kind == "struct":
            self.expect("{")
            fields = self.list_until("}", self.field)
            decl = S.Struct(name, tuple(fields), exposed, None, start)
        elif kind == "tuple":
            self.expect("(")
            elems = self.list_until(")", self.type)
            self.expect(";")
            decl = S.TupleDecl(name, tuple(elems), exposed, None, start)
        else:
            self.expect("{")
            decl = S.EnumDecl(name, tuple(self.list_until("}", self.variant)), exposed, None, start)
        decl.name_pos = name_pos
        return decl

    def type_alias(self, start: Position, exposed: Optional[S.Visibility]) -> S.TypeAlias:
        """`type NAME = TYPE ;`, after an `exposed` that signatures reject."""
        self.expect("type")
        name_pos = self.pos()
        name = self.segment()
        self.expect("=")
        body = self.type()
        self.expect(";")
        alias = S.TypeAlias(name, body, exposed, None, start)
        alias.name_pos = name_pos
        return alias

    def premise_decl(self, start: Position) -> S.PremiseDecl:
        """`premise NAME = PREMISE ("," PREMISE)* ;`."""
        self.expect("premise")
        name_pos = self.pos()
        name = self.name()
        self.expect("=")
        premises = [self.premise()]
        while self.eat(",") and self.k != ";":
            premises.append(self.premise())
        self.expect(";")
        declared = S.PremiseDecl(name, tuple(premises), None, start)
        declared.name_pos = name_pos
        return declared

    def field(self) -> tuple[str, S.Type]:
        name = self.name()
        self.expect(":")
        return (name, self.type())

    def variant(self) -> tuple[str, tuple[S.Type, ...]]:
        name, payload = self.name(), []
        if self.eat("("):
            payload = [self.type()]
            while self.eat(","):
                if self.k == ")":
                    break
                payload.append(self.type())
            self.expect(")")
        return (name, tuple(payload))

    def lend_mode(self) -> str:
        """`&` (a shared lend), `@` (an exclusive one, "&mut"), or nothing: "", by value."""
        if self.eat("@"):
            return "&mut"
        return "&" if self.eat("&") else ""

    def params(self) -> list[S.Param]:
        out: list[S.Param] = []
        while self.k != ")":
            start = self.pos()
            lend = self.lend_mode()
            if not out and self.eat("self"):                 # `self` only first
                param = S.Param("self", self.type() if self.eat(":") else None, lend)
            else:
                name = self.value_binder(len(out))
                self.expect(":")
                param = S.Param(name, self.ptype(), lend)
            param.pos = start
            out.append(param)
            if not self.eat(","):
                break
        return out

    def fn_header(self) -> tuple[str, tuple[S.Param, ...], Optional[S.Type], Optional[Position]]:
        """`fn NAME "(" params? ")" ("->" type)?`, shared by definitions and externs; also where the
        result type is."""
        self.expect("fn")
        name = self.name()
        self.expect("(")
        params = tuple(self.params())
        self.expect(")")
        if not self.eat("->"):
            return name, params, None, None
        ret_pos = self.pos()
        return name, params, self.type(), ret_pos

    def fn_decl(self, start: Optional[Position] = None, unsafe: bool = False) -> S.Fn:
        """`"unsafe"? fn_header block`; `start` and `unsafe` are given when the caller read the `unsafe`."""
        if start is None:
            start, unsafe = self.pos(), bool(self.eat("unsafe"))
        name, params, ret, _ = self.fn_header()
        if self.k == ";":
            self.error(self.t[self.i], "a function needs a body; only a trait method or an extern is a signature")
        return S.Fn(name, params, ret, self.block(), unsafe, None, start)

    def trait_method(self) -> S.Fn:
        """`"unsafe"? fn_header ";"`: a signature, which each instance gives a body."""
        start, unsafe = self.pos(), bool(self.eat("unsafe"))
        name, params, ret, _ = self.fn_header()
        if self.k == "{":
            self.error(self.t[self.i], "a trait method is a signature; its body belongs in each instance")
        self.expect(";")
        return S.Fn(name, params, ret, None, unsafe, None, start)

    def extern(self) -> S.Extern:
        start = self.pos()
        self.expect("extern")
        tok = self.expect("STRING")
        abi = self.unescape(tok, tok.text[1:-1])
        name, params, ret, ret_pos = self.fn_header()
        self.expect(";")
        extern = S.Extern(abi, name, params, ret, start)
        extern.abi_pos, extern.ret_pos = (tok.line, tok.col), ret_pos
        return extern

    def const_decl(self) -> S.Const:
        start = self.pos()
        self.expect("const")
        name = self.name()
        self.expect(":")
        ty = self.type()
        self.expect("=")
        value = self.expr()
        self.expect(";")
        return S.Const(name, ty, value, start)

    def impl(self) -> S.Impl:
        start = self.pos()
        self.expect("impl")
        ty = self.type()
        self.expect("{")
        decls = []
        while self.k != "}":
            decl: S.Fn | S.Const
            attributes = self.attributes()
            if self.k == "const":
                decl = self.const_decl()
            else:
                forall = self.forall() if self.k == "forall" else None
                if self.k == "const":
                    self.error(self.t[self.i], "in an impl, `forall` comes before a method")
                decl = self.fn_decl()
                decl.forall = forall
            decls.append(self.attach(attributes, decl))
        self.next()
        return S.Impl(ty, tuple(decls), None, start)

    def instance(self, start: Position, unsafe: bool = False) -> S.InstanceDecl:
        """`instance Trait[args] { methods }`; `unsafe` is given when the caller read an `unsafe`."""
        self.expect("instance")
        ty = self.type()
        self.expect("{")
        methods = []
        while self.k != "}":
            attributes = self.attributes()
            forall = self.forall() if self.k == "forall" else None
            method = self.fn_decl()
            method.forall = forall
            methods.append(self.attach(attributes, method))
        self.next()
        return S.InstanceDecl(ty, tuple(methods), None, start, unsafe)

    # ---- types
    def type(self, parameter: bool = False) -> S.Type:
        """A type; with `parameter`, the type of a parameter, which may also be a `closure(...)` type whose
        environment is left unnamed."""
        self.enter()
        ty = self.type_form(parameter)
        self.leave()
        return ty

    def type_form(self, parameter: bool) -> S.Type:
        k = self.k
        if k == "NAME":
            return self.named_type()
        if k == "*":
            self.next()
            return S.TPtr(self.type())
        if k == "!":
            self.next()
            return S.TNever()
        if k == "(":
            return self.tuple_type()
        if k == "[":
            return self.array_type()
        if k == "unsafe" or k == "fn":
            return self.fn_type()
        if k == "closure":
            return self.closure_type(parameter)
        if k == "exists":
            return self.exists_type()
        if k == "foreach":
            return self.foreach_type()
        self.fail()

    def tuple_type(self) -> S.Type:
        """`()`, `(T)` (which is `T`), or `(T, U, ...)`."""
        self.next()
        if self.eat(")"):
            return S.TTuple(())
        first = self.type()
        if self.eat(")"):
            return first
        self.expect(",")
        return S.TTuple((first, *self.list_until(")", self.type)))

    def array_type(self) -> S.Type:
        """`[T; n]`."""
        self.next()
        elem = self.type()
        self.expect(";")
        length = self.expr()
        self.expect("]")
        return S.TArray(elem, length)

    def fn_type(self) -> S.Type:
        """`fn(params) -> R`, or `unsafe fn(params) -> R`."""
        unsafe = bool(self.eat("unsafe"))
        self.expect("fn")
        self.expect("(")
        params = self.fn_params()
        self.expect("->")
        return S.TFn(tuple(params), self.type(), unsafe)

    def closure_type(self, parameter: bool) -> S.Type:
        """`closure[E](params) -> R`; a parameter's may leave out its environment `[E]`."""
        self.next()
        env = None
        if self.eat("["):
            env = self.type()
            self.expect("]")
        elif not parameter:
            self.fail()
        return self.closure_rest(env)

    def exists_type(self) -> S.Type:
        """`exists 'a, 'b. T`."""
        self.next()
        brands, positions = self.positioned_brands()
        exists = S.TExists(brands, self.type())
        exists.brand_pos = positions
        return exists

    def foreach_type(self) -> S.Type:
        """`foreach x of S => T`, or `foreach *x of S => T`."""
        start = self.pos()
        self.next()
        indirect = bool(self.eat("*"))
        binder = self.name()
        self.expect("of")
        source = self.type()
        self.expect("=>")
        foreach = S.TForeach(binder, indirect, source, self.type())
        foreach.pos = start
        return foreach

    def closure_rest(self, env: Optional[S.Type]) -> S.TClosure:
        self.expect("(")
        params = self.fn_params()
        self.expect("->")
        return S.TClosure(env, tuple(params), self.type())

    def ptype(self) -> S.Type:
        return self.type(parameter=True)

    def fn_params(self) -> list[tuple[str, S.Type]]:
        """The slots of a `fn(...)` or `closure(...)` type, after its `(`; the `)` is consumed."""
        return self.list_until(")", self.fn_param)

    def fn_param(self) -> tuple[str, S.Type]:
        lend = self.lend_mode()
        if lend:
            if not self.eat("_"):
                self.name()
            self.expect(":")
            return (lend, self.type())
        return ("", self.ptype())

    def named_type(self) -> S.TName:
        start = self.pos()
        path = self.path()
        args = S.TypeArgs((), 0)
        if self.eat("["):
            args = self.type_args()
            self.expect("]")
        named = S.TName(path, args.args, args.determined)
        named.pos = start
        return named

    def type_arg(self) -> S.Type:
        if self.k == "BRAND":
            return S.TBrand(self.next().text)
        if self.k == "_":
            ignored = S.TIgnored()
            ignored.pos = self.pos()
            self.next()
            return ignored
        return self.type()

    def type_args(self) -> S.TypeArgs:
        """`a, b` or `a, b -> c`, with an optional trailing comma; ends before the `]`."""
        args, split = [self.type_arg()], None
        while True:
            if self.eat(","):
                if self.k == "]":
                    break
                args.append(self.type_arg())
            elif self.k == "->" and split is None:
                self.next()
                split = len(args)
                args.append(self.type_arg())
            else:
                break
        return S.TypeArgs(tuple(args), 0 if split is None else len(args) - split)

    # ---- statements
    def block(self) -> S.Block:
        start = self.pos()
        self.expect("{")
        self.enter()
        items: list[S.Statement] = []
        tail: Optional[S.Expr] = None
        while self.k != "}":
            item = self.statement()
            if isinstance(item, STATEMENTS):
                items.append(item)
            else:
                tail = item
        self.leave()
        end = self.pos()
        self.next()
        block = S.Block(tuple(items), tail, start)
        block.end = end
        return block

    def statement(self) -> S.Statement | S.Expr:
        """A statement; or, when the block ends right after it, a bare expression (its tail)."""
        k, start = self.k, self.pos()
        if k in ("let", "var"):
            return self.let_stmt()
        if k == "const":
            return self.const_decl()
        if k in BLOCK_LIKE:
            return self.block_statement(start)
        if k == "unsafe":
            return self.unsafe_statement(start)
        return self.expr_statement(start)

    def block_statement(self, start: Position) -> S.Statement | S.Expr:
        """A block-like expression, which needs no `;`; the tail when the block ends after it, unless it
        is a loop."""
        e = self.block_like()
        if not self.eat(";") and self.k == "}" and not isinstance(e, (S.While, S.For)):
            return e
        return S.ExprStmt(e, start)

    def unsafe_statement(self, start: Position) -> S.Statement | S.Expr:
        """A store through a raw pointer, `unsafe *p = v;`, or a statement of an `unsafe` expression."""
        self.next()
        star = self.pos()
        if self.eat("*"):
            target = self.unary()
            if self.eat("="):
                value = self.expr()
                self.expect(";")
                return S.ExprStmt(S.Unary("unsafe", S.UnsafeStore(target, value, start), start), start)
            operand: S.Expr = S.Unary("*", target, star)
        else:
            operand = self.unary()
        return self.statement_end(self.oexpr(S.Unary("unsafe", operand, start)), start)

    def expr_statement(self, start: Position) -> S.Statement | S.Expr:
        """A statement of an expression."""
        first = self.t[self.i]
        e = self.expr()
        if self.k == "=" and isinstance(e, S.Unary) and e.op == "*":
            self.error(first, "a store through a raw pointer is written `unsafe *p = v;`")
        return self.statement_end(e, start)

    def statement_end(self, e: S.Expr, start: Position) -> S.Statement | S.Expr:
        """What follows a statement's expression: an assignment to it, a `;`, or the block's end, when it
        is the block's tail."""
        if self.eat("="):
            if not assignable(e):
                self.fail()
            value = self.expr()
            self.expect(";")
            return S.Assign(e, value, start)
        if self.eat(";"):
            return S.ExprStmt(e, start)
        if self.k == "}" and isinstance(e, (S.Return, S.Break, S.Continue)):
            word = "return" if isinstance(e, S.Return) else "break" if isinstance(e, S.Break) else "continue"
            self.error(self.t[self.i], f"a `{word}` at the end of a block ends with `;`")
        if self.k == "}":
            return e
        self.fail()

    def let_stmt(self) -> S.Let:
        """`("let" | "var") ("exists" brands ".")? pattern (":" type)? "=" expr ";"`: a `var` binds names
        that may change."""
        start = self.pos()
        mutable = self.next().kind == "var"
        brands = self.brands() if self.eat("exists") else ()
        pattern = self.pattern()
        ty = self.type() if self.eat(":") else None
        self.expect("=")
        value = self.expr()
        self.expect(";")
        return S.Let(pattern, ty, value, brands, mutable, start)

    def pattern(self) -> S.Pattern:
        self.enter()
        p = self.pattern_form()
        self.leave()
        return p

    def pattern_form(self) -> S.Pattern:
        k = self.k
        if k == "NAME":
            return S.PBind(self.name())
        if k == "self":                    # `var self = self;`, as `var x = x;`
            self.next()
            return S.PBind("self")
        if k == "_":
            self.next()
            return S.PWild()
        if k == "(":
            return self.tuple_pattern()
        if k == "[":
            return self.array_pattern()
        if k == "{":
            return self.struct_pattern()
        self.fail()

    def tuple_pattern(self) -> S.Pattern:
        """`()`, or `(p, q, ...)`: one element needs its `,`."""
        self.next()
        if self.eat(")"):
            return S.PTuple(())
        first = self.pattern()
        if self.eat(")"):                   # `(p)` is `p`, as `(e)` is `e`
            return first
        self.expect(",")
        return S.PTuple((first, *self.list_until(")", self.pattern)))

    def array_pattern(self) -> S.Pattern:
        """`[p, q, ...]`."""
        self.next()
        first = self.pattern()
        elems = [first]
        while self.eat(","):
            if self.k == "]":
                break
            elems.append(self.pattern())
        self.expect("]")
        return S.PArray(tuple(elems))

    def struct_pattern(self) -> S.Pattern:
        """`{ field: p, ... }`, and `..` for the rest."""
        self.next()
        fields, rest = self.braced(self.field_pat)
        return S.PStruct(tuple(fields), rest)

    def field_pat(self) -> tuple[str, S.Pattern]:
        name = self.name()
        return (name, self.pattern() if self.eat(":") else S.PBind(name))

    def braced[T](self, item: Callable[[], T]) -> tuple[list[T], Optional[str]]:
        """After a `{`: `item ("," item)* ("," ..NAME)? ","?` or just `..NAME`, then `}`; (items, spread)."""
        items, spread = [], None
        if self.k == "..":
            spread = self.spread()
        elif self.k != "}":
            items.append(item())
            while self.eat(","):
                if self.k == "}":
                    break
                if self.k == "..":
                    spread = self.spread()
                    self.eat(",")
                    break
                items.append(item())
        self.expect("}")
        return items, spread

    def spread(self) -> str:
        self.expect("..")
        return self.name()

    # ---- expressions
    def expr(self) -> S.Expr:
        """A whole expression: an operator expression, or a block-like, closure, `return` or `pack` form."""
        self.enter()
        e = self.expr_form()
        self.leave()
        return e

    def expr_form(self) -> S.Expr:
        k = self.k
        if k in BLOCK_LIKE:
            return self.block_like()
        if k == "|" or k == "||":
            return self.closure()
        if k == "return":
            start = self.pos()
            self.next()
            return S.Return(self.expr() if self.k in EXPR_START else None, start)
        if k == "break" or k == "continue":
            start = self.pos()
            self.next()
            return S.Break(start) if k == "break" else S.Continue(start)
        if k == "pack":
            start = self.pos()
            self.next()
            return S.Pack(self.brands(), self.expr(), start)
        return self.oexpr()

    def block_like(self) -> S.Block | S.If | S.Match | S.While | S.For | S.Foreach:
        k, start = self.k, self.pos()
        if k == "{":
            return self.block()
        self.next()
        if k == "if":
            cond = self.oexpr()
            then = self.block()
            other: Optional[S.Block | S.If] = None
            if self.eat("else"):
                if self.k == "{":
                    other = self.block()
                elif self.k == "if":                         # an `else if` chain nests
                    self.enter()
                    nested = self.block_like()
                    self.leave()
                    assert isinstance(nested, S.If)
                    other = nested
                else:
                    self.fail()
            return S.If(cond, then, other, start)
        if k == "match":
            return self.match_rest(start)
        if k == "while":
            cond = self.oexpr()
            return S.While(cond, self.block(), start)
        if k == "for":
            name = self.value_binder(0)
            self.expect("in")
            iterator = self.oexpr()
            return S.For(name, iterator, self.block(), start)
        name = self.value_binder(0)                           # foreach
        binder = self.name() if self.eat(":") else None
        self.expect("of")
        source = self.oexpr()
        return S.Foreach(name, binder, source, self.block(), start)

    def match_rest(self, start: Position) -> S.Match:
        scrutinee = self.oexpr()
        self.expect("{")
        arms = []
        while self.k != "}":
            at = self.pos()
            if self.eat("_"):                                 # the wildcard arm is the last one
                self.expect("=>")
                body = self.expr()
                self.eat(",")
                arms.append(S.Arm((S.Case("wild", pos=at),), body, at))
                break
            cases = [self.case()]
            while self.eat("|"):
                cases.append(self.case())
            self.expect("=>")
            block_like = self.k in BLOCK_LIKE                 # its comma is optional; any other body needs one
            body = self.expr()                                # unless the arm is last (and is not a `return`)
            if not (self.eat(",") or block_like or
                    self.k == "}" and not isinstance(body, (S.Return, S.Break, S.Continue))):
                self.fail()
            arms.append(S.Arm(tuple(cases), body, at))
        self.expect("}")
        return S.Match(scrutinee, tuple(arms), start)

    def case(self) -> S.Case:
        start = self.pos()
        if self.k in ("INT", "BYTE", "-"):
            low = self.lit_value()
            high = self.lit_value() if self.eat("..=") else low
            return S.Case("value", None, None, low, high, start)
        path = self.expr_path()
        binders = None
        if self.eat("("):
            if self.k == ")":
                self.fail("a variant without a payload is matched without parentheses")
            binders = tuple(self.list_until(")", self.binder))
        return S.Case("variant", path, binders, pos=start)

    def value_binder(self, index: int) -> str:
        """A parameter's or a loop's binder: a name, or `_`, which binds `_#index`, a name no source writes,
        so that no two binders of one list share one."""
        if self.eat("_"):
            return f"{S.UNNAMED}{index}"
        return self.name()

    def binder(self) -> str:
        if self.k == "_":
            return self.next().text
        return self.name()

    def lit_value(self) -> S.Lit:
        negative = bool(self.eat("-"))
        if negative and self.k == "BYTE":
            self.fail("a byte literal takes no minus")
        if self.k not in ("INT", "BYTE"):
            self.fail()
        value = self.literal()
        if negative:
            assert isinstance(value.value, int)
            value.value = -value.value
        return value

    def closure(self) -> S.Closure:
        start = self.pos()
        params: list[tuple[str, str, Optional[S.Type]]] = []
        if not self.eat("||"):
            self.expect("|")
            while self.k != "|":
                lend = self.lend_mode()
                name = self.value_binder(len(params))
                params.append((lend, name, self.ptype() if self.eat(":") else None))
                if not self.eat(","):
                    break
            self.expect("|")
        if self.eat("->"):
            ret = self.type()
            return S.Closure(tuple(params), ret, self.block(), start)
        return S.Closure(tuple(params), None, self.expr(), start)

    def oexpr(self, first: Optional[S.Expr] = None) -> S.Expr:
        return self.level(0, first)

    def level(self, precedence: int, first: Optional[S.Expr] = None) -> S.Expr:
        if precedence == len(LEVELS):
            return self.cast(first)
        start = first.pos if first is not None else self.pos()
        left = self.level(precedence + 1, first)
        ops = LEVELS[precedence]
        while self.k in ops:
            op = self.next().text
            left = S.Binop(op, left, self.level(precedence + 1), start)
            if precedence == COMPARE:                                  # comparisons do not chain
                break
        return left

    def cast(self, first: Optional[S.Expr]) -> S.Expr:
        start = first.pos if first is not None else self.pos()
        left, casts = first if first is not None else self.unary(), 0
        while self.k == "as":                                 # each cast nests
            self.enter()
            self.next()
            left, casts = S.Cast(left, self.type(), start), casts + 1
        self.leave(casts)
        return left

    def unary(self) -> S.Expr:
        k, start = self.k, self.pos()
        if k in ("-", "!", "*", "&", "@", "unsafe"):
            self.enter()
            self.next()
            op = "&mut" if k == "@" else k
            if op in S.LENDS and self.k in ("|", "||"):
                # `&|x| e`, `@|| e`: a closure lent to the call it is an argument of
                e = S.Unary(op, self.closure(), start)
            elif op == "-" and self.k == "BYTE":
                self.fail("a byte literal takes no minus")
            elif op == "-" and self.k == "(":
                # `-(e)...`: the group is recorded, since a minus is part of a number literal only when written
                # right before it
                group = self.atom()
                e = S.Unary(op, self.postfix(group), start)
                e.group = group
            else:
                e = S.Unary(op, self.unary(), start)
            self.leave()
            return e
        return self.postfix()

    def postfix(self, first: Optional[S.Expr] = None) -> S.Expr:
        start = self.pos()
        e, after_index, ops = first if first is not None else self.atom(), False, 0
        lent = ""                       # `x.@m(...)`, `x.&m(...)`: the mode the next call lends its receiver in
        while True:
            k = self.k
            if k in (".", "(", "?") or k == "TUPLE_INDEX" and not after_index:   # each operation nests
                self.enter()
                ops += 1
            if k == ".":
                self.next()
                if self.k in ("@", "&"):
                    lent = "&mut" if self.next().kind == "@" else "&"
                    e = S.Field(e, self.name(), start)
                    if self.k != "(":
                        self.fail("a lend on the dot is a method call's: `x.@m()`, `x.&m()`")
                else:
                    e = S.Field(e, self.name(), start)
                after_index = False
            elif k == "(":
                self.next()
                call = S.Call(e, tuple(lent_fstring(a) for a in self.list_until(")", self.expr)), False, start)
                call.lend_marked, lent = lent, ""
                e, after_index = call, False
            elif k == "?":
                self.next()
                e, after_index = S.Try(e, start), False
            elif k == "TUPLE_INDEX" and not after_index:      # `p.0.1` is written `(p.0).1`
                index = digits_value(self.t[self.i].text[1:], 10)
                if index >= 1 << LITERAL_BITS["usize"]:  # past `usize::MAX`, which literals take as 64-bit
                    self.fail()
                self.next()
                e, after_index = S.Index(e, index, start), True
            else:
                self.leave(ops)
                return e

    def atom(self) -> S.Expr:
        k, start = self.k, self.pos()
        if k in ("INT", "FLOAT", "BYTE", "STRING", "true", "false"):
            return self.literal()
        if k == "FSTRING_START":
            return self.fstring_literal(start)
        if k == "(":
            return self.paren_expr(start)
        if k == "[":
            return self.array_literal(start)
        return self.path_expr(start)

    def fstring_literal(self, start: Position) -> S.Expr:
        """`f"text {expr} text"`: its texts and the expressions between them."""
        self.next()
        parts: list[str | S.Expr] = [self.fstring_text()]
        while self.eat("FSTRING_OPEN"):
            parts.append(self.expr())
            self.expect("FSTRING_CLOSE")
            parts.append(self.fstring_text())
        self.expect("FSTRING_END")
        return S.FStr(tuple(parts), start)

    def paren_expr(self, start: Position) -> S.Expr:
        """`()`, `(e)` (which is `e`), `(e, f, ...)`, or a foreach literal `(foreach ...)`."""
        self.next()
        if self.k == "foreach":
            return self.foreach_literal(start)
        if self.eat(")"):
            return S.Tuple((), start)
        first = self.expr()
        if self.eat(")"):
            return first
        self.expect(",")
        return S.Tuple((first, *self.list_until(")", self.expr)), start)

    def array_literal(self, start: Position) -> S.Expr:
        """`[a, b, ...]`, or `[a, b, ..]`, whose last element fills the rest."""
        self.next()
        elems, fill = [], False
        if self.k != "]":
            elems.append(self.expr())
            while self.eat(","):
                if self.k == "]":
                    break
                if self.eat(".."):
                    fill = True
                    self.eat(",")
                    break
                elems.append(self.expr())
        self.expect("]")
        return S.Array(tuple(elems), fill, start)

    def path_expr(self, start: Position) -> S.Expr:
        """A path; or a struct literal `P.{ fields }`, or a construction `P.(args)`, of the path."""
        path = self.expr_path()
        if self.eat(".{"):
            fields, spread = self.braced(self.field_init)
            return S.StructLit(path, tuple(fields), spread, start)
        if self.eat(".("):
            return S.Call(path, tuple(lent_fstring(a) for a in self.list_until(")", self.expr)), True, start)
        return path

    def foreach_literal(self, start: Position) -> S.ForeachLit:
        """`(foreach ... => ...).{ a: x, .. }` or `(foreach ... => ...).(x, ..)`, after its `(`. Inside
        parentheses `foreach` starts a type, never the value form, which a `let` binds when its result is
        wanted in parentheses."""
        ty = self.type()
        self.expect(")")
        if self.eat(".{"):
            fields, spread = self.braced(self.field_init)
            if spread is not None:
                self.fail()
            return S.ForeachLit(ty, tuple(fields), None, start)
        self.expect(".(")
        return S.ForeachLit(ty, None, tuple(self.list_until(")", self.expr)), start)

    def field_init(self) -> tuple[str, Optional[S.Expr]]:
        name = self.name()
        return (name, self.expr() if self.eat(":") else None)

    def expr_path(self) -> S.Path:
        start, segments, determined = self.pos(), [], []
        while True:
            if self.k not in ("NAME", "self"):
                self.fail()
            name = self.next().text
            args = S.TypeArgs((), 0)
            if self.eat("["):
                args = self.type_args()
                self.expect("]")
            segments.append((name, args.args))
            determined.append(args.determined)
            if not self.eat("::"):
                return S.Path(tuple(segments), start, tuple(determined) if any(determined) else ())

    def literal(self) -> S.Lit:
        if self.k not in ("INT", "FLOAT", "BYTE", "STRING", "true", "false"):
            self.fail()
        tok = self.next()
        k, text, p = tok.kind, tok.text, (tok.line, tok.col)
        if k == "INT":
            digits, suffix = S.split_suffix(text, S.INT_SUFFIXES)
            digits = digits.replace("_", "")
            base = {"0x": 16, "0o": 8, "0b": 2}.get(digits[:2], 10)
            body = digits[2:] if base != 10 else digits
            if not body:   # a radix and underscores alone: `0x_`
                raise KursError(f"{self.filename}:{tok.line}:{tok.col}: integer literal has no digits")
            value = digits_value(body, base)
            if value >= 1 << 64:   # no integer type holds it; its magnitude must fit 64 bits
                raise KursError(f"{self.filename}:{tok.line}:{tok.col}: integer literal out of range")
            return S.Lit("int", value, suffix, p)
        if k == "FLOAT":
            digits, suffix = S.split_suffix(text, ("f32", "f64"))
            return S.Lit("float", digits.replace("_", ""), suffix, p)
        if k == "BYTE":
            return S.Lit("int", ord(self.unescape(tok, text[2:-1], byte=True)), "u8", p)
        if k == "STRING":
            return S.Lit("str", self.unescape(tok, text[1:-1]), None, p)
        return S.Lit("bool", k == "true", None, p)

    def fstring_text(self) -> str:
        tok = self.expect("FSTRING_TEXT")
        return self.unescape(tok, tok.text)

    def unescape(self, tok: Tok, text: str, byte: bool = False) -> str:
        """What `text`, the inside of `tok`, stands for, with `\\n`, `\\t`, `\\r`, `\\0`, `\\\\`, `\\'`, `\\"` and
        `\\xHH`. A string is UTF-8, so its `\\xHH` is ASCII; a byte literal's is any byte, and its one
        character is ASCII."""
        out, i = [], 0
        while i < len(text):
            if text[i] != "\\":
                if byte and ord(text[i]) > 0x7f:
                    self.error(tok, "a byte literal's character is ASCII; write any other byte as \\xHH")
                out.append(text[i])
                i += 1
            elif text[i + 1] == "x":
                digits = text[i + 2:i + 4]
                if not hex_digits(digits):
                    self.error(tok, "invalid \\x escape: \\x takes two hex digits")
                if not byte and int(digits, 16) > 0x7f:
                    self.error(tok, f"\\x{digits} is not ASCII; a string's \\x escape is at most \\x7f")
                out.append(chr(int(digits, 16)))
                i += 4
            else:
                if text[i + 1] not in ESCAPES:
                    self.error(tok, f"unknown escape \\{text[i + 1]}")
                out.append(ESCAPES[text[i + 1]])
                i += 2
        return "".join(out)

    def error(self, tok: Tok, message: str) -> Never:
        raise KursError(f"{self.filename}:{tok.line}:{tok.col}: {message}")


def attribute_text(attribute: S.Attribute) -> str:
    """How `attribute` is written: `#[NAME]` or `#[NAME(ARG, ...)]`."""
    args = f"({', '.join(attribute.args)})" if attribute.args else ""
    return f"#[{attribute.name}{args}]"


def hex_digits(text: str) -> bool:
    """`text` is two hex digits."""
    return len(text) == 2 and all(c in "0123456789abcdefABCDEF" for c in text)


def assignable(e: S.Expr) -> bool:
    """The left side of `=`: a name, then fields and tuple elements (`x`, `self.n`, `(p.0).1`)."""
    if isinstance(e, S.Path):
        return len(e.segments) == 1 and not e.segments[0][1]
    return isinstance(e, (S.Field, S.Index)) and assignable(e.value)


# The tokens an untrusted package may not contain (`resolve.refusal`).
TRUST_TOKENS = ("unsafe", "extern")


def parse(text: str, filename: str = "<input>",
          refuse: Optional[Callable[[str, Position], None]] = None) -> list[S.Item]:
    """The items of one file. `refuse`, when given, is called with the first `unsafe` or `extern` token and
    its position: the file belongs to a package that may not contain one."""
    tokens = Lexer(text, filename).run()
    if refuse is not None:
        found = next((t for t in tokens if t.kind in TRUST_TOKENS), None)
        if found is not None:
            refuse(found.kind, (found.line, found.col))
    return Parser(tokens, filename).file()


def tokens(text: str, filename: str) -> list[Tok]:
    """The tokens of a whole file."""
    return Lexer(text, filename).run()


def parse_expr(text: str, filename: str = "<expression>") -> S.Expr:
    p = Parser(Lexer(text, filename).run(), filename)
    e = p.expr()
    p.expect("EOF")
    return e
