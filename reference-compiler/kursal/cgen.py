"""Checked KURS to C: one C local per SSA value the C needs, places as fixed C objects, edges as
assignments to the target's parameters.

Generic functions are specialized on demand by logical type arguments, up to their brands.
Representation erasure is separate from code-specialization identity.

A zero-size type (`Types.zero_size`: unit, brand witnesses, Never, products of zero-size components,
arrays of zero-size elements) has no C representation: its C type is `void` (`erased`),
and no struct member, parameter, local, argument or assignment has it. A function returning one
returns `void`; constructing, destructuring, copying, loading or storing one in a place writes nothing;
a pointer to one is a `void*`, and no raw load, store or `alloca` is at one (`Checker.raw_access`). The
one C object a zero-size type gets is a `data` of it, whose address the program observes: a `char`.

An enum is a tag and a union of its payloads, or, in the niche layout (`Types.niche_variant`), its one
payload with a niche, the other variant a null there (`niche_layout`, `tag`, `payload`, `set_variant`).

What a function's C leaves out (dead values, copies, forwarded places, return joins) and where it
reads values where they lie (residences, lend adapters in place) is decided by plan.py, after local
places that only hold what was moved out of another place are given its storage (`Plan.homes`). A value
parameter of more than four words is taken by pointer (`by_ref`, `by_address`, `thunk`). Beyond that
the backend makes calls in tail position jumps (`tail_call`), and qualifies place parameters
`restrict` unless the function's tail call to itself moves one (`head`)."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
import re
from typing import NoReturn, Optional

from .core import (ArithOp, BitCountOp, BitsOp, EqualityOp, FloatOp, Op, Operation, OrderOp, AtomicOp, BIT_COUNTS, FLOAT_OPS, FLOATS, INTEGERS, POINTER_SIZED, UNIT, WIDTHS, Array, Brand, Obligation, Ownership, Enum, Exists, Fn,
                   Foreach, Jmp, Jnz, Named, Never, NonNull, Param, Prim, Ptr, Ret, Skolem, Struct, Closure, closure_fields, Switch,
                   Tuple, Unreachable, Type, Program, Fun, Block, Const, Data, Instr, Edge, ModuleId, Terminator, overlap, root_of)
from .core import Global, Operand, Value, Place, RawTarget, operand_of, operands_of, operand_texts, is_lend
from .check import Checker, check_program
from .copies import propagate_copies
from .inline import bound_names, inline_calls
from .sexpr import Form, KursError, List, Position, Str, located
from .types import ForeachRow, Surface, Types, equal, map_children, mapped_component, mapped_operand, show, subst, walk
from .termination import check_mono_termination, source_node
from .mangle import argument_key, encode, mangle, path_segments, signature_key, type_key
from .plan import PURE, Adapter, Plan, instr_reads, is_place, term_edges, term_reads

PRELUDE = """#include <stddef.h>
#include <stdint.h>
#define KUR_TRAP() __builtin_trap()
/* A call the C compiler must make a tail call, where it can be told to: Clang's `musttail`. */
#if defined(__clang__) && defined(__has_attribute)
#if __has_attribute(musttail)
#define KUR_MUSTTAIL __attribute__((musttail))
#endif
#endif
#ifndef KUR_MUSTTAIL
#define KUR_MUSTTAIL
#endif
/* A function the C compiler must not inline (`#[inline(never)]`), or must inline wherever it is called
   (`#[inline(always)]`), where it can be told so. */
#if defined(__GNUC__)
#define KUR_NOINLINE __attribute__((noinline))
#define KUR_ALWAYS_INLINE inline __attribute__((always_inline))
#else
#define KUR_NOINLINE
#define KUR_ALWAYS_INLINE inline
#endif
/* A component's address by integer arithmetic: projection never dereferences, so it is defined for any
   pointer value, null and dangling included. The `__typeof__` operands are not evaluated. */
#define KUR_FIELD(p, m) ((__typeof__(&(p)->m))((uintptr_t)(p) + offsetof(__typeof__(*(p)), m)))
static inline int8_t kur_dec_i8(uint64_t b) { b &= 0xFF; return b < 0x80 ? (int8_t)b : (int8_t)((int64_t)b - 0x100); }
static inline int16_t kur_dec_i16(uint64_t b) { b &= 0xFFFF; return b < 0x8000 ? (int16_t)b : (int16_t)((int64_t)b - 0x10000); }
static inline int32_t kur_dec_i32(uint64_t b) { b &= 0xFFFFFFFF; return b < 0x80000000 ? (int32_t)b : (int32_t)((int64_t)b - 0x100000000); }
static inline int64_t kur_dec_i64(uint64_t b) { return b <= (uint64_t)INT64_MAX ? (int64_t)b : -INT64_C(1) - (int64_t)(UINT64_MAX - b); }
/* usize and isize are pointer-sized: uintptr_t and intptr_t, of KUR_PTR_BITS bits. */
#define KUR_PTR_BITS (8 * sizeof(uintptr_t))
static inline intptr_t kur_dec_isize(uintptr_t b) { return b <= (uintptr_t)INTPTR_MAX ? (intptr_t)b : -(intptr_t)1 - (intptr_t)(UINTPTR_MAX - b); }
/* The bit counts of an integer of `w` bits, zero-extended to 64: its one bits, and its zero bits above
   the highest one bit and below the lowest, `w` for 0. */
static inline uint32_t kur_count_ones(uint64_t b) { return (uint32_t)__builtin_popcountll(b); }
static inline uint32_t kur_leading_zeros(uint64_t b, uint32_t w) { return b ? (uint32_t)__builtin_clzll(b) - (64 - w) : w; }
static inline uint32_t kur_trailing_zeros(uint64_t b, uint32_t w) { return b ? (uint32_t)__builtin_ctzll(b) : w; }
"""

C_PRIMS = {"bool": "_Bool", "f32": "float", "f64": "double", "usize": "uintptr_t", "isize": "intptr_t",
           **{n: f"{'u' if n[0] == 'u' else ''}int{w}_t" for n, w in WIDTHS.items()}}
# The signed integer types, each with the suffix of its `kur_dec_i` decoder.
SIGNED = {n: n[1:] for n in INTEGERS if n[0] == "i"}
C_ORDER = {o: f"__ATOMIC_{o.upper()}" for o in ("relaxed", "acquire", "release", "acq_rel", "seq_cst")}
def lend_mode(k: int, places: frozenset[int], shared: frozenset[int]) -> str:
    """How parameter `k` is passed: "&" a shared place, "&mut" an exclusive one, "" a value."""
    return "" if k not in places else "&" if k in shared else "&mut"


def pointer_to(mode: str) -> str:
    """The pointer a place parameter is passed by: `T const*` for a shared place, which the callee only
    reads, `T*` for an exclusive one; nothing for a value."""
    return " const*" if mode == "&" else "*" if mode else ""


C_OPS: dict[Operation, str] = {
    ArithOp.ADD: "+", ArithOp.SUB: "-", ArithOp.MUL: "*", ArithOp.DIV: "/", ArithOp.MOD: "%", BitsOp.BIT_AND: "&",
    BitsOp.BIT_OR: "|", BitsOp.BIT_XOR: "^", EqualityOp.EQ: "==", EqualityOp.NE: "!=", OrderOp.LT: "<", OrderOp.LE: "<=",
    OrderOp.GT: ">", OrderOp.GE: ">="}


C_KEYWORDS = set("auto break case char const continue default do double else enum extern float for goto if "
                 "inline int long register restrict return short signed sizeof static struct switch typedef "
                 "union unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Complex _Generic "
                 "_Imaginary _Noreturn _Static_assert _Thread_local".split())
# The roles of a heap's functions (`resolve.HEAP_FUNCTIONS`), in the order their names are defined.
HEAP_FUNCTIONS = ("allocate", "reallocate", "free")
RUNTIME_NAMES = {"KUR_TRAP", "KUR_MUSTTAIL", "KUR_NOINLINE", "KUR_ALWAYS_INLINE", "KUR_FIELD", "KUR_PTR_BITS", *(f"kur_dec_i{n}" for n in SIGNED.values()),
                 *(f"kur_{name}" for name in BIT_COUNTS),
                 "SIZE_MAX", "PTRDIFF_MIN", "PTRDIFF_MAX", "SIG_ATOMIC_MIN", "SIG_ATOMIC_MAX",
                 "WCHAR_MIN", "WCHAR_MAX", "WINT_MIN", "WINT_MAX", *C_ORDER.values()}
for _stem in ("8", "16", "32", "64", "_LEAST8", "_LEAST16", "_LEAST32", "_LEAST64",
              "_FAST8", "_FAST16", "_FAST32", "_FAST64", "PTR", "MAX"):
    for _unsigned in ("", "U"):
        RUNTIME_NAMES.add(f"{_unsigned.lower()}int{_stem.lower()}_t")
        RUNTIME_NAMES.update(f"{_unsigned}INT{_stem}_{suffix}" for suffix in ("MIN", "MAX", "C", "WIDTH"))


def in_caller(arg: str, actual: Mapping[str, str]) -> str:
    """An argument of an adapter's inner call as its caller spells it: a parameter or local place the
    adapter names (`actual`) replaced, at the root of a path into it (`&src.part`) or under a raw
    target (`&*%p`) too, so that no name of the caller's own is read in its place."""
    if arg in actual:
        return actual[arg]
    if arg.startswith("&*"):
        return "&*" + actual[arg[2:]] if arg[2:] in actual else arg
    root = root_of(arg)
    return actual[root] + arg[len(root):] if arg.startswith("&") and root in actual else arg


class Names(set[str]):
    """C identifiers in use, with the last suffix `allocate` gave each base: a name is never released, so
    every earlier one is still taken and the next search starts there."""

    def __init__(self, names: Iterable[str] = ()) -> None:
        super().__init__(names)
        self.suffix: dict[str, int] = {}


def allocate(base: str, taken: Names) -> str:
    """Allocate a C identifier; the readable spelling is only a hint."""
    if base[0].isdigit():
        base = "k_" + base
    index = taken.suffix.get(base, 0)
    name = f"{base}_{index}" if index else base
    while name in taken:
        index += 1
        name = f"{base}_{index}"
    taken.suffix[base] = index
    taken.add(name)
    return name


def readable(name: str) -> str:
    """A name's segments, joined by `_`, made a C identifier."""
    return re.sub(r"[^A-Za-z0-9_]", "_", "_".join(name.split("::"))).strip("_") or "x"


def homed(fun: Fun, homes: Mapping[str, str]) -> Fun:
    """`fun` with each path under a local place of `homes` rewritten under the path it shares."""
    def path(arg: str) -> str:
        if arg.startswith("&") and not arg.startswith("&*") and root_of(arg) in homes:
            return homes[root_of(arg)] + arg[len(root_of(arg)):]
        return arg

    def rehomed(arg: Operand) -> Operand:
        """A place is rewritten; any other operand, a global name spelled like a place among them, stays."""
        return Place(path(arg.name)) if isinstance(arg, Place) else arg
    blocks = []
    for block in fun.blocks:
        term = block.term
        if isinstance(term, Switch):
            term = replace(term, scrutinee=rehomed(term.scrutinee))
        blocks.append(replace(block, instrs=tuple(replace(i, args=tuple(map(rehomed, i.args))) for i in block.instrs),
                              term=term))
    return replace(fun, blocks=tuple(blocks), locals=tuple((n, t) for n, t in fun.locals if n not in homes))


def erase(ty: Type, types: Types) -> Type:
    """The representation key: brands erased, packages unwrapped, transforms expanded. Each part is
    erased once, and parts the type shares stay shared."""
    found = types.erased.get(ty)
    if found is None:
        found = types.erased[ty] = _erase(ty, types)
    return found


def _erase(ty: Type, types: Types) -> Type:
    if isinstance(ty, Skolem):
        return Skolem("_")
    if isinstance(ty, (Brand, Obligation, Ownership)):
        return UNIT
    if isinstance(ty, Exists):
        return erase(ty.body, types)
    if isinstance(ty, Foreach):
        return erase(types.expand(ty), types)
    if isinstance(ty, Fn):
        return Fn(tuple(erase(p, types) for p in ty.params), erase(ty.ret, types), places=ty.places, shared=ty.shared)
    if isinstance(ty, Closure):
        # Represented as a struct of its two members, environment first.
        return Struct(tuple((n, erase(t, types)) for n, t in closure_fields(ty)))
    return map_children(ty, lambda child: erase(child, types))


def closure_members(ty: Optional[Type]) -> Optional[tuple[Type, Type]]:
    """The members of a closure's type, its environment and its code."""
    if not isinstance(ty, Closure):
        return None
    return ty.env, ty.code


def known_codes(fun: Fun) -> dict[str, tuple[Instr, bool]]:
    """The values of `fun` whose code is known, each with the `fn` instruction that made it and whether
    it is a closure (`{env, code}`) rather than a function value: a function value, a copy of one, a
    closure made with one, the code taken out of one, and a block parameter every edge to the block
    passes the same known code. Optimistically, as constant propagation does: a tracked name is unknown
    yet until it gets a state, its code or `None` once it is shown to hold no one code; any other name
    holds none. The checker scopes a name to its block, and the states here are by name, so a name
    bound in two blocks, which may hold two values, starts at `None`."""
    incoming: dict[str, list[list[str]]] = {}
    for block in fun.blocks:
        term = block.term
        edges: list[tuple[Edge, int]] = []
        if isinstance(term, Jmp):
            edges.append((term.edge, 0))
        elif isinstance(term, Jnz):
            edges += [(term.then, 0), (term.other, 0)]
        elif isinstance(term, Switch):
            skip = 0 if is_lend(term.scrutinee) else 1
            edges += [(arm.edge, skip) for arm in term.arms]
        for edge, skip in edges:
            incoming.setdefault(edge.target, []).append([""] * skip + list(operand_texts(edge.args)))
    tracked: set[str] = set()
    for b, block in enumerate(fun.blocks):
        if b > 0:
            tracked.update(name for name, _ in block.params)
        for instr in block.instrs:
            if instr.op is Op.FN or instr.op is Op.COPY and len(instr.lhs) == 1 or \
                    instr.op is Op.CONSTRUCT and closure_members(instr.ty) is not None:
                tracked.add(instr.lhs[0])
            elif instr.op is Op.DESTRUCT and len(instr.lhs) == 2 and closure_members(instr.ty) is not None:
                tracked.add(instr.lhs[1])
    UNKNOWN = "unknown"
    state: dict[str, Optional[tuple[Instr, bool]]] = {}
    bound: set[str] = set()
    for block in fun.blocks:
        for name in [name for name, _ in block.params] + [name for instr in block.instrs for name in instr.lhs]:
            if name in bound:
                state[name] = None
            bound.add(name)

    def code_state(name: str) -> object:
        if name in state:
            return state[name]
        return UNKNOWN if name in tracked else None

    def same_code(a: tuple[Instr, bool], b: tuple[Instr, bool]) -> bool:
        return a[1] == b[1] and a[0].args[0] == b[0].args[0] and a[0].tys == b[0].tys

    def meet(a: object, b: object) -> object:
        if a is UNKNOWN:
            return b
        if b is UNKNOWN:
            return a
        if a is None or b is None:
            return None
        assert isinstance(a, tuple) and isinstance(b, tuple)
        return a if same_code(a, b) else None

    def settle(name: str, to: object) -> bool:
        if to is UNKNOWN:
            return False
        assert to is None or isinstance(to, tuple)
        if name not in state:
            state[name] = to
            return True
        was = state[name]
        if was is None:
            return False
        if to is not None and same_code(was, to):
            return False
        state[name] = None
        return True

    changed = True
    while changed:
        changed = False
        for block in fun.blocks[1:]:
            lists = incoming.get(block.label, [])
            for p, (name, _) in enumerate(block.params):
                met: object = UNKNOWN
                for args in lists:
                    met = meet(met, code_state(args[p] if p < len(args) else ""))
                if not lists:
                    met = None
                changed |= settle(name, met)
        for block in fun.blocks:
            for instr in block.instrs:
                if instr.op is Op.FN:
                    changed |= settle(instr.lhs[0], (instr, False))
                elif instr.op is Op.COPY and len(instr.lhs) == 1:
                    changed |= settle(instr.lhs[0], code_state(instr.args[0].text))
                elif instr.op is Op.CONSTRUCT and closure_members(instr.ty) is not None:
                    found = code_state(instr.args[1].text) if len(instr.args) == 2 else None
                    if isinstance(found, tuple):
                        found = None if found[1] else (found[0], True)
                    changed |= settle(instr.lhs[0], found)
                elif instr.op is Op.DESTRUCT and len(instr.lhs) == 2 and closure_members(instr.ty) is not None:
                    found = code_state(instr.args[0].text)
                    if isinstance(found, tuple):
                        found = (found[0], False) if found[1] else None
                    changed |= settle(instr.lhs[1], found)
    return {name: code for name, code in state.items() if code is not None}



@dataclass
class FnContext:
    """The state of the function being written (`Backend.emit_function`): what it is, at which type
    arguments, and what its C so far names and holds. The rest of `Backend` is the program's."""
    fun: Fun
    sub: Mapping[str, Type]
    symbol: str
    # each type at `sub` (`substitute_type`)
    substituted: dict[Type, Type] = field(init=False)
    plan: Plan = field(init=False)
    # the values whose code is known (`known_codes`)
    codes: dict[str, tuple[Instr, bool]] = field(init=False)
    # the C expression of each place: a local, a parameter's pointee, or a parameter a local is read through
    place_c: dict[str, str] = field(init=False)
    # each place's type at `sub`
    roots: dict[str, Type] = field(init=False)
    # (block label, SSA name) -> the C variable of the value
    locals: dict[tuple[str, str], str] = field(init=False)
    # (block label, SSA name) -> the C variable a copy or a forwarded load reads
    aliases: dict[tuple[str, str], str] = field(init=False)
    # a forwarded place -> the C variable of the value stored there
    forwards: dict[str, str] = field(init=False)
    lines: list[str] = field(init=False)
    scratch: int = field(init=False)
    labels: dict[str, str] = field(init=False)
    # the declarations of the scratch locals of edges
    temps: list[str] = field(init=False)
    # the entry block's parameter names
    params: list[str] = field(init=False)
    # the parameters read through their pointer
    deref: set[str] = field(init=False)
    ret_type: Type = field(init=False)
    # (block, value, element) of each element of a returned value already in its out pointer's pointee
    at_out: set[tuple[str, str, int]] = field(init=False)
    # the local places read through a parameter's pointer -> the parameter (`read_through`)
    param_homes: dict[str, str] = field(init=False)
    typed: dict[tuple[str, str], Type] = field(init=False)
    blocks: dict[str, Block] = field(init=False)
    # the call being written is the one whose result its block returns (`emit_call`)
    returning: bool = field(init=False)
    # the place paths the call being written passes as out pointers (`by_address`)
    out_paths: list[str] = field(init=False)
    # the block and the index of the instruction being written
    label: str = field(init=False)
    index: int = field(init=False)

class Backend:
    def __init__(self, program: Program, checker: Checker,
                 fun_types: Optional[dict[int, dict[tuple[str, str], Type]]] = None) -> None:
        self.program, self.checker = program, checker
        # id(fun) -> {(block label, SSA name): type}: the checker's, or a later pass's (`propagate_copies`)
        self.fun_types = checker.typed if fun_types is None else fun_types
        self.types = checker.types
        self.keys: dict[Type, Type] = {}        # type -> its representation key (`erase`)
        self.word_counts: dict[Type, int] = {}  # representation key -> its size in words (`words`)
        self.names: dict[Type, str] = {}        # representation key -> C type name
        self.defined: dict[Type, str] = {}      # type -> its C type, defined (`ctype`)
        self.represented: dict[Type, Type] = {}   # an enum in the niche layout -> its payload's key
        self.sized: set[Type] = set()   # the instantiated types whose size is checked
        self.pending: dict[Type, Tuple | Struct | Array | Enum] = {}      # named but not yet defined aggregates
        self.forward: list[str] = []
        self.defs: list[str] = []
        self.symbols: dict[int, dict[tuple[str, ...], str]] = {}  # function -> its specializations' unbranded arguments' `type_key`s -> C symbol
        self.queue: list[tuple[Fun, Mapping[str, Type], str]] = []
        # (a specialization's symbol, the closure codes it is called with) -> the copy of it that knows
        # those codes (`specialize`), and each copy, kept so that its id stays its own
        self.special: dict[tuple[str, tuple[tuple[int, bool, str], ...]], str] = {}
        self.copies: list[Fun] = []
        # Each function in order: its symbol, when its head waits for its body (`looping`), else its head;
        # its body.
        self.emitted: list[tuple[Optional[str], str, str]] = []
        # symbol -> its C result, whether it never returns, and its parameters: (C type, C name, whether a
        # place); a parameter of a zero-size type has the C type `void` and no name, and is not written
        self.heads: dict[str, tuple[str, bool, list[tuple[str, str, str]]]] = {}  # (C type, C name, lend mode)
        self.inline: dict[str, str] = {}  # the symbols of `#[inline(...)]` functions, and each one's word
        self.loops: dict[str, bool] = {}     # whether each function has a loop (`has_loop`)
        self.looping: set[str] = set()     # functions whose tail call to themselves moves a place parameter
        self.adapters: dict[str, Optional[tuple[Adapter, Fun]]] = {}  # lend adapters by name (`adapter`)
        # symbol -> for each of its parameters, whether it takes an aggregate by pointer (`by_ref`)
        self.by_ref: dict[str, tuple[bool, ...]] = {}
        # symbol of a function whose address is taken -> its by-value entry (`thunk`)
        self.thunks: dict[str, str] = {}
        # symbol -> the elements of its tuple result it writes through out pointers (`request`)
        self.outs: dict[str, tuple[int, ...]] = {}
        # symbol -> the C type and name of each out pointer's pointee, in element order
        self.out_params: dict[str, list[tuple[str, str]]] = {}
        self.results: dict[str, Type] = {}     # symbol with out pointers -> its whole result type
        self.datas: dict[str, tuple[str, Data]] = {}
        # One conservative pool for ordinary identifiers, including function
        # locals: later global declarations must not be shadowed by earlier locals.
        self.taken = Names(C_KEYWORDS | RUNTIME_NAMES | {"main"} | {e.name for e in program.externs.values()})
        self.component_names: dict[tuple[str, str], str] = {}
        self.component_taken = Names()
        # Where each specialization was first requested: the instruction's position and module, or none for
        # one the backend starts from; and the instruction being written (`instr`). An error found only at a
        # specialization's type arguments is reported at the call that chose them.
        self.requested_at: dict[str, tuple[Optional[Position], Optional[ModuleId]]] = {}
        self.at: tuple[Optional[Position], Optional[ModuleId]] = (None, None)
        self.files: Optional[Callable[[ModuleId], object]] = None
        self.instance_params: dict[int, tuple[Param, ...]] = {}
        self.function_ids = {id(f): (path_segments(f.name), encode(("function", f.name)))
                             for f in program.funs.values()}
        for instances in program.instances.values():
            for inst in instances:
                scope = tuple(p.name for p in inst.params)
                head = encode(tuple(type_key(t, scope) for t in inst.head))
                for fun in inst.methods:
                    self.instance_params[id(fun)] = inst.params + fun.params
                    self.function_ids[id(fun)] = (
                        (*path_segments(inst.trait), "impl", *path_segments(fun.name)),
                        encode(("instance", inst.trait, head, fun.name)))

    # ------------------------------------------------- representations --

    def fresh_name(self, hint: str) -> str:
        return allocate(f"K_{readable(hint)[-48:]}", self.taken)

    def ctype(self, ty: Type, defined: bool = True) -> str:
        """The C type of `ty`; through a pointer, an aggregate needs only its name. Once a type is defined,
        asking again changes nothing."""
        if not defined:
            return self.c_type(ty, False)
        if ty not in self.defined:
            self.defined[ty] = self.c_type(ty, True)
        return self.defined[ty]

    def c_type(self, ty: Type, defined: bool) -> str:
        ty = self.erase(ty)
        if isinstance(ty, Prim):
            return C_PRIMS[ty.name]
        if isinstance(ty, Never):
            return "void"
        if isinstance(ty, (Ptr, NonNull)):
            inner = self.erase(ty.inner)
            return self.ctype(inner, False) + "*"
        if ty not in self.names:
            self.register(ty)
        key = self.represented.get(ty, ty)
        if defined and key in self.pending:
            self.define(key)
        return self.names[ty]

    def register(self, ty: Type) -> None:
        if self.types.zero_size(ty):
            self.names[ty] = "void"
            return
        s = self.types.shape(ty) if isinstance(ty, Named) else ty
        match s:
            case Fn(params=params, ret=ret, places=places, shared=shared):
                name = self.names[ty] = self.fresh_name("fn")
                # Function declarations may name forward-declared aggregates.
                # Define their fields after this typedef, which they may use.
                result = self.ctype(ret, False)
                cparams = [(self.ctype(p, False), lend_mode(k, places, shared)) for k, p in enumerate(params)]
                plist = ", ".join(ct + pointer_to(mode) for ct, mode in cparams if ct != "void") or "void"
                self.defs.append(f"typedef {result} (*{name})({plist});")
            case Enum(variants=variants) if (niche := self.types.niche_variant(variants)) is not None:
                # The niche layout: the payload's C type, the other variant a null at the niche.
                payload = self.erase(variants[niche][1])
                self.names[ty] = self.ctype(payload, False)
                self.represented[ty] = payload
            case Tuple() | Struct() | Array() | Enum():
                name = self.names[ty] = self.fresh_name(ty.name if isinstance(ty, Named) else type(s).__name__.lower())
                self.forward.append(f"typedef struct {name} {name};")
                self.pending[ty] = s
            case _:
                self.names[ty] = self.ctype(s)

    def define(self, ty: Type) -> None:
        s = self.pending.pop(ty)
        match s:
            case Array(elem=elem, length=length):
                body = f"{self.ctype(elem)} items[{length}];"
            case Enum(variants=variants):
                members = " ".join(f"{self.ctype(f)} {self.variant(n)};" for n, f in variants if not self.erased(f))
                body = f"uint32_t tag; union {{ {members} }} payload;" if members else "uint32_t tag;"
            case _:
                body = " ".join(f"{self.ctype(f)} {m};" for m, f in self.members(s) if not self.erased(f))
        self.defs.append(f"struct {self.names[ty]} {{ {body} }};")

    def members(self, shape: Type) -> list[tuple[str, Type]]:
        """(C member, component type) of a struct or tuple shape, in order."""
        if isinstance(shape, Tuple):
            return [(f"e{i}", e) for i, e in enumerate(shape.elems)]
        assert isinstance(shape, Struct)
        return [(self.component(n, "f"), f) for n, f in shape.fields]

    def member_of(self, shape: Type, label: str) -> tuple[str, Type]:
        """(C member, component type) of the component `label` (a field name or a tuple index) of a
        struct or tuple shape."""
        assert isinstance(shape, (Struct, Tuple))
        names = [n for n, _ in shape.fields] if isinstance(shape, Struct) else [str(i) for i in range(len(shape.elems))]
        return dict(zip(names, self.members(shape)))[label]

    def component(self, name: str, prefix: str) -> str:
        key = (prefix, name)
        if key not in self.component_names:
            self.component_names[key] = allocate(f"{prefix}_{readable(name)}", self.component_taken)
        return self.component_names[key]

    def variant(self, name: str) -> str:
        return self.component(name, "v")

    def erase(self, ty: Type) -> Type:
        if ty not in self.keys:
            self.keys[ty] = erase(ty, self.types)
        return self.keys[ty]

    def shape(self, ty: Type) -> Type:
        """The shape of `ty`'s representation: a package a name unfolds to opened, as `erase` opens one
        written in place (`type Packed = exists 'k. (NonNull[u8], Brand['k])`)."""
        found = self.types.shape(self.erase(ty))
        while isinstance(found, Exists):
            found = self.types.shape(self.erase(found.body))
        return found

    def element(self, ty: Type, k: int) -> Type:
        """Element `k` of a tuple type."""
        shape = self.shape(ty)
        if not isinstance(shape, Tuple):
            raise KursError(f"backend: {ty} is not a tuple")
        return shape.elems[k]

    # ------------------------------------------------------- enum layouts --

    def niche_layout(self, ty: Type) -> Optional[tuple[int, str]]:
        """For an enum in the niche layout (`Types.niche_variant`): the index of the variant it is
        represented as, and the C access from a value of it to the niche's pointer (`""` when the
        payload is that pointer)."""
        variants = self.types.variants(self.erase(ty))
        k = self.types.niche_variant(variants)
        if k is None:
            return None
        payload = variants[k][1]
        path = self.types.niche(payload)
        assert path is not None
        access = ""
        for label in path:
            s = self.shape(payload)
            if isinstance(s, Array):
                access, payload = access + ".items[0]", s.elem
            else:
                member, payload = self.member_of(s, label)
                access += "." + member
        return k, access

    def tag(self, source: str, ty: Type) -> str:
        """The index of the variant a value of the enum `ty` holds, as C."""
        layout = self.niche_layout(ty)
        if layout is None:
            return f"{source}.tag"
        k, access = layout
        return f"({source}{access} == 0 ? {1 - k} : {k})"

    def payload(self, source: str, ty: Type, variant: str) -> str:
        """The C object of one variant's payload within a value or place of the enum `ty`."""
        return source if self.niche_layout(ty) is not None else f"{source}.payload.{self.variant(variant)}"

    def set_variant(self, dst: str, ty: Type, variant: str, value: Optional[str]) -> list[str]:
        """C that makes `dst` hold `variant` of the enum `ty`, with the payload `value` (None for a payload
        of a zero-size type). In the niche layout, the payload variant is its payload; the other is
        the null at the niche, and the rest of the object is not written."""
        names = [n for n, _ in self.types.variants(self.erase(ty))]
        index = names.index(variant)
        layout = self.niche_layout(ty)
        if layout is not None:
            k, access = layout
            return [f"{dst} = {value};" if index == k else f"{dst}{access} = 0;"]
        if value is None:
            return [f"{dst}.tag = {index};"]
        at = f"{dst}.payload.{self.variant(variant)}"
        return [*self.copy_parts(at, self.types.variants(self.erase(ty))[index][1], value), f"{dst}.tag = {index};"]

    def copy_parts(self, path: str, ty: Type, value: str) -> list[str]:
        """C that copies the value named `value` of type `ty` to the place `path`. An enum in the tag and
        union layout is copied a part at a time: copied whole into another enum's payload, it is one
        wide store overlapping the narrower store of the outer tag, and clang keeps both in memory, so
        an outer enum returned or switched on is loaded straight after the stores it spans."""
        shape = self.shape(ty)
        if isinstance(shape, Enum) and self.niche_layout(ty) is None and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", value):
            parts = ["tag", "payload"] if any(not self.erased(t) for _, t in shape.variants) else ["tag"]
            return [f"{path}.{part} = {value}.{part};" for part in parts]
        return [f"{path} = {value};"]

    def erased(self, ty: Type) -> bool:
        """`ty` has no C representation: it is zero-size (Never included)."""
        return self.ctype(ty) == "void"

    def erased_arg(self, arg: str) -> bool:
        """A call argument passes nothing: a value, a lent place or a raw target of a zero-size type."""
        if arg.startswith("&*"):
            pointer = self.type_of(arg[2:])
            assert isinstance(pointer, Ptr)
            return self.erased(pointer.inner)
        if arg.startswith("&"):
            return self.erased(self.place(arg)[1])
        return self.erased(self.type_of(arg))

    # ---------------------------------------------------- specialization --

    def request(self, fun: Fun, sub: Mapping[str, Type]) -> str:
        params = self.instance_params.get(id(fun), fun.params)
        if set(sub) != {p.name for p in params}:
            raise KursError(f"specialization arguments disagree for {fun.name}")
        # One specialization for type arguments that differ only in brands, made for the first
        # request's. Otherwise logical alpha-equivalence, not representation equality: capture-avoiding
        # substitution may freshen bound names on recursive requests, and `type_key` names bound names
        # by their binders.
        keys = tuple(argument_key(sub[p.name]) for p in params)
        made = self.symbols.setdefault(id(fun), {})
        if keys in made:
            return made[keys]
        path, function_id = self.function_ids[id(fun)]
        signature = signature_key(params, Fn(fun.ptypes, fun.ret, fun.unsafe, fun.places, fun.shared))
        symbol = made[keys] = self.function_name(path, encode((function_id, signature, *keys)))
        self.requested_at[symbol] = self.at
        self.queue.append((fun, dict(sub), symbol))
        self.by_ref[symbol] = tuple(not name.startswith("&") and self.by_pointer(subst(ty, sub))
                                    for name, ty in fun.blocks[0].params)
        result = self.shape(subst(fun.ret, sub))
        self.outs[symbol] = tuple(k for k, e in enumerate(result.elems) if self.by_pointer(e)) \
            if isinstance(result, Tuple) else ()
        return symbol

    def reduced(self, ret: Type, outs: Sequence[int]) -> Type:
        """The C result of a function writing the elements `outs` of its tuple result `ret` through out
        pointers: a tuple of the other elements."""
        result = self.shape(ret)
        assert isinstance(result, Tuple)
        return Tuple(tuple(e for k, e in enumerate(result.elems) if k not in outs))

    def by_pointer(self, ty: Type) -> bool:
        """A value of `ty` is passed by pointer: its C representation is more than four words. Up to four
        words the C compiler copies it in as many moves, while a pointer costs the callee a load per read
        and the inliner a higher estimate: `Interp::cons` of `examples/lisp`, taking two four-word values,
        is not inlined into the interpreter's loop when it takes them by pointer."""
        return self.words(ty) > 4

    def words(self, ty: Type) -> int:
        """The size of `ty`'s C representation in 8-byte words, as estimated from its structure: a
        scalar is a word, an enum its tag and its largest payload (in the niche layout, its payload)."""
        t = self.erase(ty)
        if t not in self.word_counts:
            self.word_counts[t] = self.count_words(t)
        return self.word_counts[t]

    def count_words(self, t: Type) -> int:
        if self.types.zero_size(t):
            return 0
        s = self.types.shape(t)
        if isinstance(s, Struct):
            return sum(self.words(f) for _, f in s.fields)
        if isinstance(s, Tuple):
            return sum(self.words(e) for e in s.elems)
        if isinstance(s, Array):
            return s.length * self.words(s.elem)
        if isinstance(s, Enum):
            k = self.types.niche_variant(s.variants)
            if k is not None:
                return self.words(s.variants[k][1])
            return 1 + max((self.words(payload) for _, payload in s.variants), default=0)
        return 1

    def function_name(self, path: tuple[str, ...], identity: str) -> str:
        salt = 0
        symbol = mangle(path, identity)
        while symbol in self.taken:
            salt += 1
            symbol = mangle(path, identity, salt)
        self.taken.add(symbol)
        return symbol

    def known_code(self, arg: str) -> Optional[tuple[Instr, bool]]:
        """The code a value of the current function is known to hold (`known_codes`): the `fn`
        instruction, its type arguments substituted, and whether the value is a closure."""
        found = self.f.codes.get(arg)
        if found is None:
            return None
        code, wrapped = found
        if code.args[0].text in self.program.externs:
            return None
        return replace(code, tys=tuple(self.substitute_type(t) for t in code.tys)), wrapped

    def specialize(self, fun: Fun, sub: Mapping[str, Type], symbol: str, args: Sequence[str], adapter: bool) -> str:
        """The specialization `symbol` of `fun` for a call with `args`, or, when some of those arguments
        are functions or closures whose code is known (`known_code`), a copy of it that knows that code:
        its entry makes those parameters again from the known function, so the C compiler sees each call
        of them as a direct call before it decides what to import across files (ThinLTO imports what a
        function calls, not what it is handed)."""
        entry = fun.blocks[0]
        if len(entry.params) != len(args) or adapter:
            return symbol
        known: list[tuple[int, Instr, bool]] = []
        identity: list[tuple[int, bool, str]] = []
        for i, arg in enumerate(args):
            found = self.known_code(arg)
            if found is not None:
                code, wrapped = found
                # A closure is taken apart by its members, read from the parameter's type as this call
                # instantiates it (a generic `T` is the closure's type here); one whose members are not
                # known is passed as it is.
                if wrapped and closure_members(subst(entry.params[i][1], sub)) is None:
                    continue
                identity.append((i, wrapped, self.function_address(code)))
                known.append((i, code, wrapped))
        if not known:
            return symbol
        key = (symbol, tuple(identity))
        if key in self.special:
            return self.special[key]
        special = self.special[key] = allocate(f"{symbol}_known", self.taken)
        # The copy's own types: another copy of `fun` makes the same names at other types.
        typed = dict(self.fun_types[id(fun)])
        params = list(entry.params)
        made: list[Instr] = []
        # The names the copy makes are none the function binds: `NAME#in`, `#fn`, `#env` and `#old`, with a
        # count after them when one of those is taken.
        taken = set(bound_names(fun))
        for at, code, wrapped in known:
            name, ty = entry.params[at]
            count = 0
            while any(f"{name}#{part}{count or ''}" in taken for part in ("in", "fn", "env", "old")):
                count += 1
            incoming, function, env, old = (f"{name}#{part}{count or ''}" for part in ("in", "fn", "env", "old"))
            taken.update((incoming, function, env, old))
            params[at] = (incoming, ty)
            typed[entry.label, incoming] = ty
            members = closure_members(ty) or closure_members(subst(ty, sub))
            code_ty = members[1] if members is not None else ty
            typed[entry.label, function] = code_ty
            made.append(replace(code, lhs=(function,), binders=()))
            if wrapped:
                assert members is not None
                typed[entry.label, env] = members[0]
                typed[entry.label, old] = code_ty
                made.append(Instr((env, old), Op.DESTRUCT, operands_of((incoming,)), ty, pos=code.pos))
                made.append(Instr((name,), Op.CONSTRUCT, operands_of((env, function)), ty, pos=code.pos))
            else:
                made.append(Instr((name,), Op.COPY, operands_of((function,)), pos=code.pos))
        copy = replace(fun, blocks=(replace(entry, params=tuple(params), instrs=(*made, *entry.instrs)), *fun.blocks[1:]))
        self.copies.append(copy)
        self.fun_types[id(copy)] = typed
        if id(fun) in self.instance_params:
            self.instance_params[id(copy)] = self.instance_params[id(fun)]
        self.function_ids[id(copy)] = self.function_ids[id(fun)]
        self.queue.append((copy, dict(sub), special))
        self.requested_at[special] = self.requested_at[symbol]
        self.by_ref[special] = self.by_ref[symbol]
        self.outs[special] = self.outs[symbol]
        return special

    def function_address(self, instr: Instr) -> str:
        name = instr.args[0]
        if name.text in self.program.externs:
            return name.text
        fun = self.program.funs[name.text]
        sub = {p.name: self.substitute_type(t) for p, t in zip(fun.params, instr.tys)}
        symbol = self.request(fun, sub)
        if not any(self.by_ref[symbol]) and not self.outs[symbol]:
            return symbol
        # A function value calls with the plain convention: through an entry taking every value as is.
        if symbol not in self.thunks:
            self.thunks[symbol] = allocate(f"{symbol}_value", self.taken)
        return self.thunks[symbol]

    def resolve_trait(self, trait_name: str, method: str, tys: tuple[Type, ...]) -> tuple[Fun, dict[str, Type]]:
        # Checking already discharged authority at the use site. Specialization
        # selects its coherent head; the callee's module need not own that shape.
        # The trait's arguments pick the instance; the method's own parameters take the types after them.
        n = len(self.program.traits[trait_name].params)
        found = self.checker.matching_instance(trait_name, tys[:n])
        if found is None:
            raise KursError(f"no instance of {trait_name} for these types")
        inst, sub = found
        # The checker's instance, at its place among the trait's in the program written (`propagate_copies`).
        place = next(k for k, i in enumerate(self.checker.program.instances[trait_name]) if i is inst)
        inst = self.program.instances[trait_name][place]
        fun = next(m for m in inst.methods if m.name == method)
        return fun, sub | {p.name: t for p, t in zip(fun.params, tys[n:])}

    # ------------------------------------------------------------ program --

    def emit_program(self, entry: Optional[str] = None, runtime: Optional[dict[str, str]] = None,
                     files: Optional[Callable[[ModuleId], object]] = None) -> str:
        """The C of the program, with C's `main` calling `entry` if one is given. `runtime` names the C
        functions of the hooks the build's runtime supplies (`resolve.RUNTIME_HOOKS`): an executable's
        `main` calls them, and its `trap` reports through `trap`. With none, as for a freestanding target,
        `main` returns its status and a trap is the trap instruction alone. The steps keep this order,
        which names the C types and symbols they make."""
        self.files = files
        hooks, heap = self.runtime_hooks(entry, runtime)
        externs = self.declare_externs(entry, hooks)
        main = self.request_roots(entry)
        self.emit_queued()
        self.emit_thunks()
        datas = self.emit_datas()
        self.define_pending()
        protos, bodies = self.function_texts()
        out = [self.program_prelude(hooks, heap), *self.forward, *self.defs, *externs, *datas, *protos, *bodies]
        if entry is not None:
            assert main is not None
            out.append(self.entry_wrapper(self.program.funs[entry], main, hooks))
        return "\n".join(out) + "\n"

    def runtime_hooks(self, entry: Optional[str], runtime: Optional[dict[str, str]]) -> tuple[dict[str, str], dict[str, str]]:
        """The runtime's hooks an executable calls, and apart from them the heap's functions, which may be
        declared as externs too: `alloc::heap` calls them through its own names."""
        hooks = dict(runtime or {}) if entry is not None else {}
        # A manifest names each as a C identifier (`resolve._runtime`, `resolve._heap`); a keyword would
        # make the C mean something else (`free = "sizeof"`).
        for role, name in hooks.items():
            if name in C_KEYWORDS:
                raise KursError(f"backend: the runtime's {role} is {name}, a C keyword")
        self.taken.update(hooks.values())
        heap = {role: hooks.pop(role) for role in HEAP_FUNCTIONS if role in hooks}
        return hooks, heap

    def declare_externs(self, entry: Optional[str], hooks: dict[str, str]) -> list[str]:
        """The C declaration of each foreign function, whose name must be a C identifier the prelude, the
        entry wrapper and the runtime's hooks leave free."""
        externs = []
        for ext in self.program.externs.values():
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ext.name) or ext.name in C_KEYWORDS:
                raise KursError(f"backend: foreign symbol {ext.name} is not a C identifier", ext.pos)
            if ext.name in RUNTIME_NAMES or ext.name.startswith(("__builtin_", "__atomic_")) or \
                    ext.name == "main" and entry is not None or \
                    ext.name in [name for hook, name in hooks.items() if hook != "exit"]:
                raise KursError(f"backend: foreign symbol {ext.name} conflicts with the C runtime prelude or entry wrapper", ext.pos)
            ret = self.ctype(ext.ret)
            noreturn = "_Noreturn " if isinstance(ext.ret, Never) else ""
            params = ", ".join(self.ctype(p) for p in ext.ptypes) or "void"
            externs.append(f"{noreturn}{ret} {ext.name}({params});")
        return externs

    def request_roots(self, entry: Optional[str]) -> Optional[str]:
        """The functions the program starts from: the entry, whose symbol C's `main` calls, or without one
        the functions with nothing left to choose or discharge. One with premises gets code only when a
        checked call, which discharged them, requests it."""
        if entry is not None:
            fun = self.program.funs.get(entry)
            if fun is None or fun.params or fun.premises or fun.unsafe or fun.places or not equal(fun.ret, Prim("i32")) or \
                    not (fun.ptypes == () or len(fun.ptypes) == 2 and equal(fun.ptypes[0], Prim("usize"))
                         and equal(fun.ptypes[1], Ptr(Ptr(Prim("u8"))))):
                raise KursError(f"backend: the entry {entry} must be `fn() -> i32` or `fn(usize, *(*u8)) -> i32`, "
                                "safe, not generic and without premises (a source entry is wrapped in one, "
                                "`entry.entry_wrapper`)")
            return self.request(fun, {})
        for fun in self.program.funs.values():
            if not fun.params and not fun.premises:
                self.request(fun, {})
        return None

    def emit_queued(self) -> None:
        """Each function requested, in the order requested; writing one may request more."""
        while self.queue:
            self.emit_function(*self.queue.pop(0))

    def emit_thunks(self) -> None:
        """The by-value entry of each function whose address is taken (`thunk`)."""
        for symbol, thunk in self.thunks.items():
            self.emitted.append((None, *self.thunk(symbol, thunk)))

    def emit_datas(self) -> list[str]:
        """The C object of each data the functions read."""
        return [self.emit_data(d) for d in self.datas.values()]

    def define_pending(self) -> None:
        """Each aggregate named but not yet defined; defining one may name more."""
        while self.pending:
            self.define(next(iter(self.pending)))

    def function_texts(self) -> tuple[list[str], list[str]]:
        """Each function's prototype and its definition, in the order written; a head that waits for its
        body (`looping`) is read now."""
        protos, bodies = [], []
        for owner, head, body in self.emitted:
            if owner is not None:
                head = self.head(owner)
            protos.append(head + ";")
            bodies.append(head + body)
        return protos, bodies

    def program_prelude(self, hooks: dict[str, str], heap: dict[str, str]) -> str:
        """The C prelude, its trap reporting through the runtime's `trap` hook if there is one, and the
        names `alloc::heap` allocates through."""
        prelude = PRELUDE
        if "trap" in hooks:
            # A trap stops the program through the runtime, which says where.
            prelude = PRELUDE.replace("#define KUR_TRAP() __builtin_trap()",
                                      f"_Noreturn void {hooks['trap']}(const char *);\n#define KUR_TRAP() {hooks['trap']}(__func__)")
        # `alloc::heap` allocates through `kur_heap_allocate`, `kur_heap_reallocate` and `kur_heap_free`:
        # the functions of the build's heap, under those names.
        return prelude + "".join(f"#define kur_heap_{role} {name}\n" for role, name in heap.items())

    def entry_wrapper(self, fun: Fun, symbol: str, hooks: dict[str, str]) -> str:
        """C's `main`: it calls the entry `fun`, whose C is `symbol`, with `argc` and `argv` if it takes them,
        and makes its result the exit status. It calls the runtime's `start` first, if it has one, and ends
        through its `exit` rather than by returning (libc's never runs C's `exit` beside a thread in
        `std::process::exit`); without one, as for a freestanding target whose start-up code of its own
        enters `main`, it returns its status."""
        if fun.ptypes:
            head = "int main(int argc, char **argv)"
            call = f"{symbol}(({self.ctype(fun.ptypes[0])})argc, ({self.ctype(fun.ptypes[1])})argv)"
        else:
            head, call = "int main(void)", f"{symbol}()"
        declare, start = "", ""
        if "start" in hooks:
            declare, start = f"void {hooks['start']}(void);\n", f"{hooks['start']}(); "
        if "exit" in hooks:
            declare += f"_Noreturn void {hooks['exit']}(int32_t);\n"
            return f"{declare}{head} {{ {start}{hooks['exit']}((int32_t){call}); }}"
        return f"{declare}{head} {{ {start}return (int){call}; }}"

    # -------------------------------------------------------------- data --

    def data_symbol(self, name: str) -> str:
        if name not in self.datas:
            self.datas[name] = (allocate(f"d{len(self.datas)}_{readable(name)[-40:]}", self.taken), self.program.datas[name])
        return self.datas[name][0]

    def emit_data(self, entry: tuple[str, Data]) -> str:
        """A data's C object, read-only as the static image is; one of a zero-size type is a `char`, for the
        address the program sees."""
        symbol, data = entry
        if self.erased(data.ty):
            return f"static const char {symbol};"
        return f"static const {self.ctype(data.ty)} {symbol} = {self.initializer(data.ty, data.init)};"

    def initializer(self, ty: Type, form: Form) -> str:
        s = self.shape(ty)
        if isinstance(s, Prim):
            return self.literal(s, str(form))
        assert isinstance(form, List)
        if isinstance(s, Array):
            values: list[str] = []
            for part in form:
                if s.elem == Prim("u8") and isinstance(part, Str):
                    values.extend(str(b) for b in part.encode())
                else:
                    values.append(self.initializer(s.elem, part))
            return "{ { " + ", ".join(values) + " } }"
        return "{ " + ", ".join(self.initializer(f, part) for (_, f), part in zip(self.members(s), form)
                                if not self.erased(f)) + " }"

    def literal(self, ty: Prim, lit: str) -> str:
        if ty.name == "bool":
            return "1" if lit == "true" else "0"   # `true` or `false`: the checker (`valid_literal`)
        if ty.name in FLOATS:
            text = lit if any(c in lit for c in ".eE") else lit + ".0"
            return text + ("f" if ty.name == "f32" else "")
        if ty.name in SIGNED:
            return "(-INT64_C(9223372036854775807) - 1)" if int(lit) == -(1 << 63) else f"INT64_C({int(lit)})"
        return f"UINT64_C({int(lit)})"

    # ---------------------------------------------------------- functions --

    def emit_function(self, fun: Fun, sub: Mapping[str, Type], symbol: str) -> None:
        """A function's C, at the type arguments `sub`, as `symbol`: its plan, its head, its declarations,
        then its blocks. The steps keep this order, which names the C variables they make."""
        self.begin_function(fun, sub, symbol)
        typed = self.fun_types[id(fun)]
        fun = self.plan_function(fun, typed)
        self.start_body(fun)
        decls: list[str] = []
        cparams, prologue = self.declare_params(fun, symbol, decls)
        self.declare_head(fun, symbol, cparams)
        self.declare_places(fun, decls)
        self.declare_values(fun, sub, typed, decls)
        self.emit_blocks(prologue)
        self.emitted.append((symbol, "", " {\n" + "".join(f"  {d}\n" for d in decls + self.f.temps) +
                             "".join(f"  {line}\n" for line in self.f.lines) + "}\n"))

    def begin_function(self, fun: Fun, sub: Mapping[str, Type], symbol: str) -> None:
        """A new record for the function (`FnContext`), and its inlining mark."""
        self.f = FnContext(fun, sub, symbol)
        self.at = (None, None)
        self.f.substituted = {}
        if fun.inline is not None:
            self.inline[symbol] = fun.inline

    def plan_parts(self, fun: Fun, typed: dict[tuple[str, str], Type]) -> tuple[
            dict[tuple[str, int], tuple[str, ...]], dict[str, Adapter], dict[tuple[str, int], Type], frozenset[tuple[str, int]]]:
        """What the plan is made from: the component labels and erased shapes of each `construct` and
        `destruct` of a struct or tuple, the adapter of each function called through one, and the
        `pack`s and `open`s that read their value's C variable, whose C type is their result's."""
        components: dict[tuple[str, int], tuple[str, ...]] = {}
        shapes: dict[tuple[str, int], Type] = {}
        adapters: dict[str, Adapter] = {}
        for block in fun.blocks:
            for i, instr in enumerate(block.instrs):
                if instr.op in (Op.DESTRUCT, Op.CONSTRUCT):
                    ty = self.type_operand(instr)
                    labels = self.labels_of(ty)
                    if labels is not None:
                        components[block.label, i] = labels
                        shapes[block.label, i] = self.erase(ty)
                elif instr.op is Op.CALL and isinstance(instr.args[0], Global) and instr.args[0].text in self.program.funs:
                    adapter = self.adapter(instr.args[0].text)
                    if adapter is not None:
                        adapters[instr.args[0].text] = adapter[0]
        renames = frozenset((block.label, i) for block in fun.blocks for i, instr in enumerate(block.instrs)
                            if instr.op in (Op.PACK, Op.OPEN) and isinstance(instr.args[0], Value) and
                            self.erase(self.substitute_type(typed[block.label, instr.args[0].text])) ==
                            self.erase(self.substitute_type(typed[block.label, instr.lhs[0]])))
        return components, adapters, shapes, renames

    def plan_function(self, fun: Fun, typed: dict[tuple[str, str], Type]) -> Fun:
        """The function's plan (`Plan`); where local places share a place path's storage (`homes`), the
        function with their paths rewritten, and its plan."""
        components, adapters, shapes, renames = self.plan_parts(fun, typed)
        self.f.plan = Plan(fun, components, adapters, shapes, renames)
        substitute_type = self.substitute_type
        self.f.place_c = {}
        self.f.roots = {**{n: substitute_type(t) for n, t in fun.blocks[0].params if n.startswith("&")},
                        **{n: substitute_type(t) for n, t in fun.locals}}
        kinds = {p.name: p.kind for p in self.instance_params.get(id(fun), fun.params)}
        homes = self.f.plan.homes(components, typed, lambda t: self.types.is_copy(t, kinds),
                                  lambda local, path: not self.erased(self.f.roots[local]) and
                                  self.erase(self.f.roots[local]) == self.erase(self.place(path)[1]))
        if homes:
            fun = homed(fun, homes)
            self.f.fun = fun
            self.f.plan = Plan(fun, components, adapters, shapes, renames)
        return fun

    def start_body(self, fun: Fun) -> None:
        """The body's state before its first line: the codes its values are known to hold, no variables
        yet, and a label for each block."""
        self.f.codes = known_codes(fun)
        self.f.locals = {}
        self.f.aliases = {}
        self.f.forwards = {}
        self.f.lines = []
        self.f.scratch = 0
        label_taken = Names()
        self.f.labels = {b.label: allocate(f"L_{readable(b.label)}", label_taken) for b in fun.blocks}
        self.f.temps = []
        self.f.params = [name for name, _ in fun.blocks[0].params]
        self.f.place_c = {}

    def declare_params(self, fun: Fun, symbol: str, decls: list[str]) -> tuple[list[tuple[str, str, str]], list[str]]:
        """The C parameters, and the prologue that copies some of them. The parameters taken by pointer
        are read through it, or copied into the parameter's variable where the function writes that (a
        call of itself in tail position, or a lend in place)."""
        entry = fun.blocks[0]
        cparams = []
        written = self.written_params(fun)
        self.f.deref = set()
        prologue: list[str] = []
        for k, (name, ty) in enumerate(entry.params):
            ctype = self.ctype(self.substitute_type(ty))
            mode = lend_mode(k, fun.places, fun.shared)
            if ctype == "void":
                cparams.append((ctype, "", mode))
                continue
            cname = self.cname(entry.label, name)
            if name.startswith("&"):
                self.f.place_c[name] = f"(*{cname})"
            elif self.by_ref[symbol][k] and name in written:
                pointer = allocate(f"{cname}_ref", self.taken)
                decls.append(f"{ctype} {cname};")
                prologue.append(f"{cname} = *{pointer};")
                cname = pointer
            elif self.by_ref[symbol][k]:
                self.f.deref.add(name)
            cparams.append((ctype, cname, mode))
        return cparams, prologue

    def declare_head(self, fun: Fun, symbol: str, cparams: list[tuple[str, str, str]]) -> None:
        """The function's head: its C result, or the out pointers that its tuple result's elements are
        written through and the rest of the result, and its parameters."""
        ret_type = self.substitute_type(fun.ret)
        self.f.ret_type = ret_type
        outs = self.outs[symbol]
        if outs:
            result = self.shape(ret_type)
            assert isinstance(result, Tuple)
            self.out_params[symbol] = [(self.ctype(result.elems[k]), allocate(f"out_{k}", self.taken)) for k in outs]
            self.results[symbol] = ret_type
            self.heads[symbol] = (self.ctype(self.reduced(ret_type, outs)), False, cparams)
        else:
            self.heads[symbol] = (self.ctype(ret_type), isinstance(ret_type, Never), cparams)

    def declare_places(self, fun: Fun, decls: list[str]) -> None:
        """The C of each local place: a parameter's pointee it is read through (`read_through`), or a
        variable of its own, unless it is forwarded or of a zero-size type."""
        substitute_type = self.substitute_type
        entry = fun.blocks[0]
        self.f.at_out = set()
        self.f.param_homes = self.read_through(fun)
        for local, param in self.f.param_homes.items():
            self.f.place_c[local] = f"(*{self.cname(entry.label, param)})"
        for name, ty in fun.locals:
            if name in self.f.plan.forwarded or name in self.f.param_homes or self.erased(substitute_type(ty)):
                continue
            cname = allocate("p_" + readable(name), self.taken)
            self.f.place_c[name] = cname
            decls.append(f"{self.ctype(substitute_type(ty))} {cname};")
        self.f.roots = {**{n: substitute_type(t) for n, t in entry.params if n.startswith("&")},
                        **{n: substitute_type(t) for n, t in fun.locals}}

    def declare_values(self, fun: Fun, sub: Mapping[str, Type], typed: dict[tuple[str, str], Type], decls: list[str]) -> None:
        """A C variable for each value the plan keeps in one, and what each value read from a parameter
        reads (`param_origins`)."""
        entry = fun.blocks[0]
        self.f.typed = typed
        for key, ty in typed.items():
            needed = key in self.f.plan.variables
            if not needed and not sub:
                continue
            label, name = key
            if label == entry.label and name in self.f.params:
                continue
            # Validate generic value types even when their definitions are left out of C.
            ty = self.substitute_type(ty)
            if needed:
                ctype = self.ctype(ty)
                if ctype != "void":
                    decls.append(f"{ctype} {self.cname(label, name)};")
        for key, (label, name) in self.f.plan.param_origins.items():
            var = self.cname(label, name)
            self.f.aliases[key] = f"(*{var})" if label == entry.label and name in self.f.deref else var

    def emit_blocks(self, prologue: list[str]) -> None:
        """The prologue, then each block the plan emits, in its order: its label, its instructions, and its
        terminator, or the tail call that ends it."""
        self.f.blocks = self.f.plan.blocks
        self.f.returning = False
        self.f.out_paths = []
        self.f.lines.extend(prologue)
        for block in self.f.plan.emitted:
            self.f.label = block.label
            self.line(f"{self.f.labels[block.label]}: ;")
            call = self.f.plan.tail_call(block)
            for self.f.index, instr in enumerate(block.instrs):
                if instr is not call:
                    self.instr(instr)
            if call is None or not self.tail_call(call):
                if call is not None:
                    self.f.returning = True
                    self.instr(call)
                    self.f.returning = False
                self.term(block.term)

    def labels_of(self, ty: Type) -> Optional[tuple[str, ...]]:
        """The labels of a struct's or tuple's components in a place path; none for other types."""
        s = self.shape(ty)
        if isinstance(s, Struct):
            return tuple(n for n, _ in s.fields)
        if isinstance(s, Tuple):
            return tuple(str(k) for k in range(len(s.elems)))
        return None

    def adapter(self, name: str) -> Optional[tuple[Adapter, Fun]]:
        """The lend adapter `name` is, by its shape alone: one block that stores some of its value
        parameters into its local places, one apiece, makes one call lending each place, and returns the
        places reloaded and the call's result as a tuple, or never returns. A `#[inline(never)]` function
        is never one, since a call of an adapter is made in place of it."""
        if name not in self.adapters:
            self.adapters[name] = None
            fun = self.program.funs[name]
            block = fun.blocks[0]
            names = [n for n, _ in block.params]
            k = len(fun.locals)
            instrs = block.instrs
            if len(fun.blocks) != 1 or k == 0 or len(instrs) < k + 1 or fun.inline == "never":
                return None
            slots = [n for n, _ in fun.locals]
            stores = instrs[:k]
            call = instrs[k]
            if not all(s.op is Op.STORE and s.args[0].text == slot and s.args[1].text in names and isinstance(s.args[1], Value)
                       for s, slot in zip(stores, slots)) or call.op not in (Op.CALL, Op.TRAIT_CALL) or len(call.lhs) != 1:
                return None
            if not all(sum(arg.text == slot for arg in call.args) == 1 for slot in slots):
                return None
            borrowed = tuple(names.index(s.args[1].text) for s in stores)
            rest, term = instrs[k + 1:], block.term
            if isinstance(term, Unreachable) and not rest:
                self.adapters[name] = (Adapter(borrowed, False), fun)
            elif isinstance(term, Ret) and len(rest) == k + 1 and \
                    all(r.op is Op.LOAD and operand_texts(r.args) == (slot,) for r, slot in zip(rest, slots)) and \
                    rest[k].op is Op.CONSTRUCT and operand_texts(rest[k].args) == (*(r.lhs[0] for r in rest[:k]), call.lhs[0]) and \
                    term.value.text == rest[k].lhs[0]:
                self.adapters[name] = (Adapter(borrowed, True), fun)
        return self.adapters[name]

    def read_through(self, fun: Fun) -> dict[str, str]:
        """The local places read through the pointer of a value parameter (local -> parameter): a local
        whose one store is of a parameter taken by pointer and read through it (`deref`), in the entry
        block, and which nothing but loads and switches names otherwise. The parameter's pointee is not
        written while the function runs, as reading the parameter through it already needs, and the
        local is never written again, so the two hold the same value wherever the local is read."""
        entry = fun.blocks[0].label
        stores: dict[str, list[tuple[str, int, str]]] = {}
        named: set[str] = set()
        for block in fun.blocks:
            for i, instr in enumerate(block.instrs):
                for k, arg in enumerate(instr.args):
                    if not is_place(arg.text):
                        continue
                    local = root_of(arg.text)
                    if instr.op is Op.STORE and k == 0 and arg.text == local:
                        stores.setdefault(local, []).append((block.label, i, instr.args[1].text))
                    elif instr.op is not Op.LOAD:
                        named.add(local)
        out: dict[str, str] = {}
        params = dict(fun.blocks[0].params)
        for local, ty in fun.locals:
            found = stores.get(local, [])
            if len(found) != 1 or local in named or local in self.f.plan.forwarded:
                continue
            label, _, value = found[0]
            if label != entry or value not in self.f.deref or (label, value) in self.f.plan.resident or \
                    (label, value) in self.f.plan.shared or \
                    self.ctype(self.substitute_type(ty)) != self.ctype(self.substitute_type(params[value])):
                continue
            out[local] = value
        return out

    def written_params(self, fun: Fun) -> set[str]:
        """The value parameters the function being written assigns: every one where it may call itself
        in tail position (the call assigns the parameters and runs the entry block again), and those
        whose variable holds a path a lend in place lends: the value lent may lie there itself, or be a
        payload read where its scrutinee lies (`Plan.variable`), in any block."""
        plan = self.f.plan
        entry = fun.blocks[0].label
        for block in plan.emitted:
            call = plan.tail_call(block)
            if call is not None and (call.op is Op.TRAIT_CALL or call.args[0].text == fun.name):
                return {name for name, _ in fun.blocks[0].params}
        homes = {plan.variable(label, root_of(path)) for (label, _), paths in plan.in_place.items() for path in paths
                 if path.startswith("%")}
        return {name for home in homes if home is not None for label, name in (home,) if label == entry}

    def thunk(self, symbol: str, thunk: str) -> tuple[str, str]:
        """The head and body of `thunk`, the by-value entry of `symbol` that function values call: it
        takes each aggregate `symbol` takes by pointer as a value, and passes its address."""
        ret, noreturn, cparams = self.heads[symbol]
        params, args = [], []
        for k, (ctype, cname, place) in enumerate(cparams):
            if ctype == "void":
                continue
            params.append(f"{ctype}{pointer_to(place)} {cname}")
            args.append(f"&{cname}" if self.by_ref[symbol][k] else cname)
        outs = self.out_params.get(symbol, [])
        if not outs:
            call = f"{symbol}({', '.join(args)});"
            body = f" {{\n  {call}\n}}\n" if ret == "void" else f" {{\n  return {call}\n}}\n"
            return f"{'_Noreturn ' if noreturn else ''}static {ret} {thunk}({', '.join(params) or 'void'})", body
        # It takes the result's elements written through out pointers into locals, and returns the whole.
        whole, ks = self.results[symbol], self.outs[symbol]
        members = self.members(self.shape(whole))
        lines = [f"{ctype} {cname};" for ctype, cname in outs]
        call = f"{symbol}({', '.join(args + ['&' + cname for _, cname in outs])})"
        rest = iter(self.members(self.shape(self.reduced(whole, ks))))
        parts = []
        for k, (member, t) in enumerate(members):
            source = f"{outs[ks.index(k)][1]}" if k in ks else f"reduced.{next(rest)[0]}"
            if not self.erased(t):
                parts.append(f".{member} = {source}")
        lines.append(f"{call};" if ret == "void" else f"{ret} reduced = {call};")
        lines.append(f"return ({self.ctype(whole)}){{ {', '.join(parts)} }};")
        body = " {\n" + "".join(f"  {line}\n" for line in lines) + "}\n"
        return f"static {self.ctype(whole)} {thunk}({', '.join(params) or 'void'})", body

    def head(self, symbol: str) -> str:
        """A function's head. Its place parameters are `restrict` unless its tail call to itself moves one
        (`looping`), as compiler/README.md, "Why `restrict` is sound where it is written", argues."""
        ret, noreturn, cparams = self.heads[symbol]
        params = []
        for k, (ctype, cname, place) in enumerate(cparams):
            if ctype == "void":
                continue
            if place:
                ctype += pointer_to(place) + ("" if symbol in self.looping else " restrict")
            elif self.by_ref[symbol][k]:
                ctype += " const*"
            params.append(f"{ctype} {cname}")
        params.extend(f"{ctype}* {cname}" for ctype, cname in self.out_params.get(symbol, ()))
        inline = {"never": "KUR_NOINLINE ", "always": "KUR_ALWAYS_INLINE "}.get(self.inline.get(symbol, ""), "")
        return f"{inline}{'_Noreturn ' if noreturn else ''}static {ret} {symbol}({', '.join(params) or 'void'})"

    def substitute_type(self, ty: Type) -> Type:
        """`ty` at the specialization's type arguments. A type that mentions a parameter is checked again
        here, at each instantiation, for a size below 2^64, as formation checks a closed one."""
        if ty not in self.f.substituted:
            self.f.substituted[ty] = self.instantiate(ty)
        return self.f.substituted[ty]

    def instantiate(self, ty: Type) -> Type:
        out = subst(ty, self.f.sub)
        if self.f.sub and out not in self.sized:
            self.sized.add(out)
            for part in walk(out):
                if self.types.closed(part) and self.types.layout(part) is None:
                    self.too_large(part)
        return out

    def too_large(self, part: Type) -> NoReturn:
        """`part`, a type of the specialization being written, has no size below 2^64: reported at the call
        that requested the specialization, as source writes the type, for a program lowered from source."""
        pos, module = self.requested_at.get(self.f.symbol, (None, None))
        if self.files is None:
            raise KursError(f"backend: {show(part)} is too large: its size is not below 2^64 bytes, "
                            f"in a specialization of {self.f.fun.name}")
        error = KursError(f"{Surface((part,), {}).show(part)} is too large: its size is not below 2^64 bytes, in the "
                          f"specialization of {source_node(self.program, (self.f.fun.name,))} this call requests", pos)
        raise located(error, self.files(module), None) if module is not None and pos is not None else error

    def cname(self, label: str, name: str) -> str:
        key = (label, name)
        if key not in self.f.locals:
            base = f"{readable(label)}_{readable(name)}"
            self.f.locals[key] = allocate(base, self.taken)
        return self.f.locals[key]

    def value_name(self, name: str) -> str:
        """The C variable holding a value of the current block: its own, the one it reads, or the place it
        lies in (`Plan`)."""
        key = (self.f.label, name)
        if key in self.f.plan.resident:
            return self.place(self.f.plan.resident[key])[0]
        if self.f.label == self.f.fun.blocks[0].label and name in self.f.deref:
            return f"(*{self.cname(self.f.label, name)})"
        if key in self.f.plan.shared:
            return self.cname(*self.f.plan.shared[key])
        if key in self.f.plan.arrived:
            block, scrutinee, variant = self.f.plan.arrived[key]
            here, self.f.label = self.f.label, block
            source, ty = self.value_name(scrutinee), self.type_of(scrutinee)
            self.f.label = here
            return self.payload(source, ty, variant)
        return self.f.aliases[key] if key in self.f.aliases else self.cname(self.f.label, name)

    def value_base(self, name: str) -> str:
        """The C variable an assignment from `name` reads: for a value lying in a place under a place
        parameter, the parameter's pointer, which a self tail call may assign. A value that lies in
        another, copies one or arrived from a scrutinee reads what that one reads, as `Plan.variable`
        follows them."""
        key = (self.f.label, name)
        if key in self.f.plan.resident:
            path = self.f.plan.resident[key]
            if path.startswith("%"):
                key = (self.f.label, root_of(path))
                # A value lying in another, which may itself lie in a place, copy one or have arrived
                # from a scrutinee: the variable that one is read from.
                if key in self.f.plan.resident or key in self.f.plan.copied or key in self.f.plan.arrived:
                    return self.value_base(key[1])
                return self.cname(*self.f.plan.param_origins.get(key, key))
            return self.cname(self.f.fun.blocks[0].label, root_of(path)) if root_of(path) in self.f.params else self.f.place_c[root_of(path)]
        if key in self.f.plan.copied:
            return self.value_base(self.f.plan.copied[key])
        if key in self.f.plan.arrived:
            block, scrutinee, _ = self.f.plan.arrived[key]
            here, self.f.label = self.f.label, block
            base = self.value_base(scrutinee)
            self.f.label = here
            return base
        return self.value_name(name)

    def is_live(self, name: str) -> bool:
        return self.f.plan.is_live(self.f.label, name)

    def type_of(self, name: str) -> Type:
        return self.substitute_type(self.f.typed[self.f.label, name])

    def line(self, text: str) -> None:
        self.f.lines.append(text)

    # -------------------------------------------------------------- places --

    def place(self, path: str) -> tuple[str, Type]:
        """The C lvalue and type of a place path."""
        parts = path.split(".")
        if parts[0].lstrip("&").startswith("%"):
            # A path in the C variable of a value of the current block (`Plan.residences`).
            value = parts[0].lstrip("&")
            expr, ty = self.value_name(value), self.type_of(value)
        else:
            expr, ty = self.f.place_c.get(parts[0], ""), self.f.roots[parts[0]]
        for seg in parts[1:]:
            ty = self.view(ty)
            s = self.shape(ty)
            if isinstance(s, Enum):
                expr, ty = self.payload(expr, ty, seg), dict(s.variants)[seg]
            else:
                member, ty = self.member_of(s, seg)
                expr = f"{expr}.{member}"
        return expr, ty

    def view(self, ty: Type) -> Type:
        """Opened views share the package's representation."""
        return ty.body if isinstance(ty, Exists) else ty

    def operand(self, arg: str) -> str:
        """A call argument: a value, a lent place's address, or a raw target."""
        if arg.startswith("&*"):
            return self.value_name(arg[2:])
        if arg.startswith("&"):
            return f"&{self.place(arg)[0]}"
        return self.value_name(arg)

    # -------------------------------------------------------- instructions --

    def instr(self, instr: Instr) -> None:
        """Writes the C of an instruction: nothing where the plan realizes it otherwise (a dead pure
        result, a lend in place, a fused or resident value, a copy, a forwarded load), else its
        operation's rule in `EMITTERS`."""
        self.at = (instr.pos, self.f.fun.module)
        op, a = instr.op, instr.args
        # A pure instruction is written when the C reads one of its results: one that is live and not of a
        # zero-size type (so never `static_brand`, `fresh`, nor `pack` and `open` of a place).
        if op in PURE and not any(self.is_live(name) and not self.erased(self.type_of(name)) for name in instr.lhs):
            return
        here, plan = (self.f.label, self.f.index), self.f.plan
        if here in plan.in_place:
            self.lend_in_place(instr, plan.in_place[here])
            return
        if here in plan.fused or op in (Op.LOAD, Op.OPEN, Op.PACK, Op.CONSTRUCT) and (self.f.label, instr.lhs[0]) in plan.resident:
            return
        if op is Op.DESTRUCT:
            if (self.f.label, self.f.index - 1) in plan.in_place:
                self.handed_back(instr, plan.in_place[self.f.label, self.f.index - 1])
            else:
                self.destruct(instr)
            return
        if here in plan.unwritten or op is Op.STORE and a[0].text in self.f.param_homes:
            return
        if op is Op.STORE and (self.f.label, self.f.index - 1) in plan.fused:
            self.store_in_place(a[0].text, self.f.blocks[self.f.label].instrs[self.f.index - 1])
            return
        if plan.is_copy(self.f.label, self.f.index, instr):
            self.f.aliases[self.f.label, instr.lhs[0]] = self.value_name(a[0].text)
            return
        if op is Op.LOAD and a[0].text in plan.forwarded:
            self.f.aliases[self.f.label, instr.lhs[0]] = self.f.forwards[a[0].text]
            return
        emit = EMITTERS.get(op)
        if emit is None:
            raise KursError(f"no C recipe for {op.text}")
        emit(self, instr)

    # The C of each operation (`EMITTERS`), for an instruction `instr` leaves to it.

    def destination(self, instr: Instr) -> Optional[str]:
        """The C variable the instruction's one result is assigned to; None where the C holds no result:
        for several results, or one of a zero-size type."""
        if len(instr.lhs) == 1 and not self.erased(self.type_of(instr.lhs[0])):
            return self.value_name(instr.lhs[0])
        return None

    def emit_const(self, instr: Instr) -> None:
        assert isinstance(instr.ty, Prim) and instr.lit is not None
        self.line(f"{self.destination(instr)} = {self.literal(instr.ty, instr.lit)};")

    def emit_construct(self, instr: Instr) -> None:
        dst = self.destination(instr)
        assert dst is not None
        self.construct(dst, self.type_operand(instr), operand_texts(instr.args), self.away(instr.lhs[0]))

    def emit_construct_variant(self, instr: Instr) -> None:
        dst = self.destination(instr)
        assert instr.lit is not None and dst is not None
        ty = self.type_operand(instr)
        payload = dict(self.types.variants(self.erase(ty)))[instr.lit]
        value = None if self.erased(payload) else self.value_name(instr.args[0].text)
        for statement in self.set_variant(dst, ty, instr.lit, value):
            self.line(statement)

    def emit_variant_tag(self, instr: Instr) -> None:
        dst, a = self.destination(instr), instr.args
        source = self.place(a[0].text)[0] if is_lend(a[0]) else self.value_name(a[0].text)
        self.line(f"{dst} = {self.tag(source, self.type_operand(instr))};")

    def emit_unchanged(self, instr: Instr) -> None:
        """`to_ptr`, `pack` and `open`: the operand's C value as it is."""
        dst = self.destination(instr)
        self.line(f"{dst} = {self.value_name(instr.args[0].text)};")

    def emit_int_cast(self, instr: Instr) -> None:
        dst = self.destination(instr)
        self.line(f"{dst} = {self.convert(self.value_name(instr.args[0].text), self.type_operand(instr))};")

    def emit_float_cast(self, instr: Instr) -> None:
        dst, a = self.destination(instr), instr.args
        self.line(f"{dst} = {self.float_convert(self.value_name(a[0].text), self.type_of(a[0].text), self.type_operand(instr))};")

    def emit_cast(self, instr: Instr) -> None:
        dst, a = self.destination(instr), instr.args
        assert dst is not None
        self.cast(dst, self.value_name(a[0].text), self.type_of(a[0].text), self.type_operand(instr))

    def emit_primitive(self, instr: Instr) -> None:
        dst = self.destination(instr)
        assert dst is not None
        self.primitive(dst, instr.op, operand_texts(instr.args))

    def emit_fn(self, instr: Instr) -> None:
        self.line(f"{self.destination(instr)} = {self.function_address(instr)};")

    def emit_alloca(self, instr: Instr) -> None:
        dst, ct = self.destination(instr), self.ctype(self.type_operand(instr))
        self.line(f"{dst} = ({ct}*)__builtin_alloca(sizeof({ct}));")

    def emit_sizeof(self, instr: Instr) -> None:
        dst, ct = self.destination(instr), self.ctype(self.type_operand(instr))
        self.line(f"{dst} = UINT64_C(0);" if ct == "void" else f"{dst} = (uintptr_t)sizeof({ct});")

    def emit_data_address(self, instr: Instr) -> None:
        # The program's pointer is not `const`: no write reaches the static image (CONTRACTS.md).
        dst, a = self.destination(instr), instr.args
        self.line(f"{dst} = ({self.ctype(self.program.datas[a[0].text].ty)}*)&{self.data_symbol(a[0].text)};")

    def emit_trap(self, instr: Instr) -> None:
        self.line("KUR_TRAP();")

    def emit_bit_count(self, instr: Instr) -> None:
        dst = self.destination(instr)
        assert dst is not None
        self.bit_count(dst, instr.op, instr.args[0].text)

    def emit_sqrt(self, instr: Instr) -> None:
        # The C compiler's own square root, one instruction where the target has one: the C runs with
        # -fno-math-errno, so nothing calls libm to set errno for a negative operand.
        dst, a = self.destination(instr), instr.args
        suffix = "f" if self.shape(self.type_of(a[0].text)) == Prim("f32") else ""
        self.line(f"{dst} = __builtin_sqrt{suffix}({self.value_name(a[0].text)});")

    def emit_fneg(self, instr: Instr) -> None:
        """IEEE negation: the sign flipped, a NaN's and a zero's too."""
        self.line(f"{self.destination(instr)} = -{self.value_name(instr.args[0].text)};")

    def emit_ptr_load(self, instr: Instr) -> None:
        self.line(f"{self.destination(instr)} = *{self.value_name(instr.args[0].text)};")

    def emit_ptr_load_volatile(self, instr: Instr) -> None:
        dst, a = self.destination(instr), instr.args
        self.line(f"{dst} = *({self.ctype(self.pointee(a[0].text))} volatile*){self.value_name(a[0].text)};")

    def emit_ptr_offset(self, instr: Instr) -> None:
        # Pointer arithmetic, not arithmetic on the address as an integer, which the C compiler cannot
        # follow (no vectorizing): `count` elements of the pointee past the base. A zero-size pointee is
        # `void`, and stays where it is.
        dst, a = self.destination(instr), instr.args
        base = self.value_name(a[0].text)
        self.line(f"{dst} = {base};" if self.ctype(self.pointee(a[0].text)) == "void"
                  else f"{dst} = {base} + {self.value_name(a[1].text)};")

    def emit_ptr_store(self, instr: Instr) -> None:
        """`ptr_store` and `ptr_store_volatile`."""
        a = instr.args
        qual = f"({self.ctype(self.pointee(a[0].text))} volatile*)" if instr.op in (Op.PTR_LOAD_VOLATILE, Op.PTR_STORE_VOLATILE) else ""
        self.line(f"*{qual}{self.value_name(a[0].text)} = {self.value_name(a[1].text)};")

    def emit_atomic(self, instr: Instr) -> None:
        self.atomic(instr, self.destination(instr))

    def emit_load(self, instr: Instr) -> None:
        self.line(f"{self.destination(instr)} = {self.place(instr.args[0].text)[0]};")

    def emit_store(self, instr: Instr) -> None:
        """A store to a forwarded place is no C: the loads after it read the stored value."""
        a = instr.args
        if a[0].text in self.f.plan.forwarded:
            if not self.erased(self.type_of(a[1].text)):
                self.f.forwards[a[0].text] = self.value_name(a[1].text)
            return
        path, ty = self.place(a[0].text)
        if not self.erased(ty):
            self.store(path, ty, a[1].text)

    def emit_foreach(self, instr: Instr) -> None:
        self.foreach(instr, self.destination(instr))

    def pointee(self, pointer: str) -> Type:
        """The type the pointer value `pointer` points at."""
        ty = self.type_of(pointer)
        assert isinstance(ty, Ptr)
        return ty.inner

    def type_operand(self, instr: Instr) -> Type:
        assert instr.ty is not None
        return self.substitute_type(instr.ty)

    def construct(self, dst: str, ty: Type, args: Sequence[str], away: Optional[dict[int, str]] = None) -> None:
        """Assigns each component to its member of `dst`, but the components `away` sends elsewhere: to a
        place path where a homed component ends up, or through an out pointer (`*out`), after the others."""
        s = self.shape(ty)
        if isinstance(s, Array):
            for k in range(s.length):
                self.line(f"{dst}.items[{k}] = {self.value_name(args[min(k, len(args) - 1)])};")
            return
        away = away or {}
        for k, ((member, t), arg) in enumerate(zip(self.members(s), args)):
            if not self.erased(t) and k not in away:
                self.line(f"{dst}.{member} = {self.value_name(arg)};")
        for k, target in away.items():
            if target.startswith("*"):
                self.line(f"{target} = {self.value_name(args[k])};")
            else:
                self.write_home(target, self.value_name(args[k]), "")

    def away(self, name: str) -> dict[int, str]:
        """Where the components of the value `name` that a construction or a call makes go instead of its
        variable: the homed ones of a value shared into a homed parameter (`Plan.home_params`) to their
        place paths; when the function writes elements of its result through out pointers, and the value
        is returned and read nothing else, those elements to `*out` (then marked as there)."""
        key = (self.f.label, name)
        if key in self.f.plan.made_home:
            return dict(self.f.plan.homed[self.f.plan.shared[key]])
        outs = self.out_params.get(self.f.symbol)
        if not outs or not self.returned_alone(name):
            return {}
        for k in self.outs[self.f.symbol]:
            self.f.at_out.add((self.f.label, name, k))
        return {k: f"*{cname}" for k, (_, cname) in zip(self.outs[self.f.symbol], outs)}

    def returned_alone(self, name: str) -> bool:
        """The value `name` of the current block is what it returns, directly or through return joins, and
        the block reads it nowhere else."""
        block = self.f.blocks[self.f.label]
        term = block.term
        if isinstance(term, Ret):
            returned = term.value
        elif isinstance(term, Jmp) and term.edge.target in self.f.plan.return_index:
            returned = term.edge.args[self.f.plan.return_index[term.edge.target]]
        else:
            return False
        reads = [n for instr in block.instrs for n in instr_reads(instr)] + term_reads(term) + \
            [n for edge, _ in term_edges(term) for n in operand_texts(edge.args)]
        return returned.text == name and reads.count(name) == 1

    def destruct(self, instr: Instr) -> None:
        arg = instr.args[0]
        if is_lend(arg):
            source, ty = self.place(arg.text)
        else:
            source, ty = self.value_name(arg.text), self.type_of(arg.text)
        representation = self.erase(ty)
        pointer = isinstance(representation, Ptr)
        component_type = representation.inner if isinstance(representation, Ptr) else ty
        s = self.shape(component_type)
        if isinstance(s, Array):
            access = [(f"items[{k}]", s.elem) for k in range(s.length)]
        else:
            access = self.members(s)
        for name, (member, t) in zip(instr.lhs, access):
            if not self.is_live(name) or self.erased(self.type_of(name)) or (self.f.label, name) in self.f.plan.resident:
                continue
            # A pointer to a zero-size component is the pointer to the whole: they may share an address.
            if pointer:
                self.line(f"{self.value_name(name)} = (void*){source};" if self.erased(t)
                          else f"{self.value_name(name)} = KUR_FIELD({source}, {member});")
            else:
                self.line(f"{self.value_name(name)} = {source}.{member};")

    def convert(self, expr: str, dst: Type) -> str:
        """Integer conversion by truncation or sign extension."""
        assert isinstance(dst, Prim)
        wide = "uintptr_t" if dst.name in POINTER_SIZED else "uint64_t"
        if dst.name in SIGNED:
            return f"kur_dec_i{SIGNED[dst.name]}(({wide})({expr}))"
        return f"({C_PRIMS[dst.name]})(({wide})({expr}))"

    def float_convert(self, expr: str, src: Type, dst: Type) -> str:
        """Conversion by value with a float on one side. To a float, C's conversion: the nearest value,
        ties to even, and past the largest to an infinity. To an integer, toward zero, saturating at the
        integer's bounds, NaN to 0: C's conversion is undefined outside the range, so it is used only in
        it. The bounds are powers of two, exact in either float type."""
        s, d = self.shape(src), self.shape(dst)
        assert isinstance(s, Prim) and isinstance(d, Prim)
        if d.name in FLOATS:
            return f"({C_PRIMS[d.name]}){expr}"
        if d.name in POINTER_SIZED:
            # -2^(N-1), for the target's pointer width N.
            low = f"({C_PRIMS[s.name]})INTPTR_MIN"
            high = f"-{low}" if d.name in SIGNED else f"-2 * {low}"
            limits = "INTPTR" if d.name in SIGNED else "UINTPTR"
        else:
            suffix, bits = "f" if s.name == "f32" else "", WIDTHS[d.name]
            high = f"0x1p{bits - 1}{suffix}" if d.name in SIGNED else f"0x1p{bits}{suffix}"
            low, limits = f"-0x1p{bits - 1}{suffix}", C_PRIMS[d.name][:-2].upper()
        if d.name not in SIGNED:
            return f"{expr} > -1 && {expr} < {high} ? ({C_PRIMS[d.name]}){expr} : {expr} > 0 ? {limits}_MAX : 0"
        return (f"{expr} >= {low} && {expr} < {high} ? ({C_PRIMS[d.name]}){expr} : "
                f"{expr} > 0 ? {limits}_MAX : {expr} < 0 ? {limits}_MIN : 0")

    def cast(self, dst: str, expr: str, src: Type, dst_ty: Type) -> None:
        s, d = self.shape(src), self.shape(dst_ty)
        cd = self.ctype(dst_ty)
        if isinstance(s, (Ptr, NonNull)) and isinstance(d, (Ptr, NonNull)):
            self.line(f"{dst} = ({cd}){expr};")
            if isinstance(d, NonNull) and not isinstance(s, NonNull):
                # The cast's obligation: the pointer is not null. Telling the C compiler lets it fold
                # the niche checks of an enum made from it.
                self.line(f"if ({dst} == 0) __builtin_unreachable();")
        elif isinstance(s, Ptr) or isinstance(d, Ptr):
            # The other side is an integer: the checker casts a pointer to or from nothing else
            # (`pointer_cast_fits`), and a `NonNull` only to or from a pointer.
            value = f"(uintptr_t){expr}"
            converted = self.convert(value, d) if isinstance(d, Prim) else f"({cd}){value}"
            self.line(f"{dst} = {converted};")
        elif isinstance(s, Prim) and isinstance(d, Prim):
            # A bool to its byte, `u8` or `i8`: the checker casts nothing else to or from a bool, and leaves a
            # number to a number to `int_cast` and `float_cast`.
            self.line(f"{dst} = ({cd}){expr};")
        else:
            # Layout belongs to C. Never silently truncate a source or leave a
            # destination tail uninitialized; exact size is a target obligation.
            self.reinterpret(dst, expr)

    def reinterpret(self, dst: str, expr: str) -> None:
        self.line(f'_Static_assert(sizeof({dst}) == sizeof({expr}), "KURS cast requires equal representation sizes");')
        self.line(f"__builtin_memcpy(&{dst}, &{expr}, sizeof({dst}));")

    def bit_count(self, dst: str, op: Operation, arg: str) -> None:
        t = self.shape(self.type_of(arg))
        assert isinstance(t, Prim)
        x = self.value_name(arg)
        if t.name in POINTER_SIZED:
            bits, extended = "KUR_PTR_BITS", f"(uint64_t)(uintptr_t)({x})"
        else:
            bits, extended = str(WIDTHS[t.name]), f"(uint64_t)(uint{WIDTHS[t.name]}_t)({x})"
        self.line(f"{dst} = kur_count_ones({extended});" if op is BitCountOp.COUNT_ONES else f"{dst} = kur_{op.text}({extended}, {bits});")

    def primitive(self, dst: str, op: Operation, args: tuple[str, ...]) -> None:
        x, y = (self.value_name(a) for a in args)
        t = self.shape(self.type_of(args[0]))
        if isinstance(t, (Ptr, NonNull)):
            self.line(f"{dst} = ((uintptr_t){x} {C_OPS[op]} (uintptr_t){y});")
            return
        assert isinstance(t, Prim)
        name = t.name
        if name not in INTEGERS or op in (EqualityOp.EQ, EqualityOp.NE, OrderOp.LT, OrderOp.LE, OrderOp.GT, OrderOp.GE):
            self.line(f"{dst} = ({x} {C_OPS[op]} {y});")
            return
        ct = C_PRIMS[name]
        signed = name in SIGNED
        # The arithmetic is done unsigned, in `wide`, of `bits` bits: 64, or a pointer's width for
        # `usize` and `isize`.
        if name in POINTER_SIZED:
            wide, wide_max, bits, mask = "uintptr_t", "UINTPTR_MAX", "KUR_PTR_BITS", "(KUR_PTR_BITS - 1)"
            bits_of = f"(uintptr_t)({x})"
        else:
            width = WIDTHS[name]
            wide, wide_max, bits, mask = "uint64_t", "UINT64_MAX", str(width), str(width - 1)
            bits_of = f"(uint64_t)(uint{width}_t)({x})" if width < 64 or signed else f"(uint64_t)({x})"
        def wrap(expr: str) -> str:
            return f"kur_dec_i{SIGNED[name]}({expr})" if signed else f"({ct})({expr})"
        if op in (ArithOp.DIV, ArithOp.MOD):
            self.line(f"if ({y} == 0) KUR_TRAP();")
            if signed:
                minus = wrap(f"({wide})0 - ({wide})({x})") if op is ArithOp.DIV else "0"
                self.line(f"{dst} = ({y} == -1) ? {minus} : ({ct})({x} {C_OPS[op]} {y});")
            else:
                self.line(f"{dst} = ({ct})(({wide}){x} {C_OPS[op]} ({wide}){y});")
            return
        if op in (BitsOp.SHL, BitsOp.SHR):
            amount = f"(({wide})({y}) & {mask})"
            if op is BitsOp.SHL:
                self.line(f"{dst} = {wrap(f'{bits_of} << {amount}')};")
            elif not signed:
                self.line(f"{dst} = {wrap(f'{bits_of} >> {amount}')};")
            else:
                fill = f"({x} < 0 && {amount} ? ({wide_max} << ({bits} - {amount})) : 0)"
                self.line(f"{dst} = {wrap(f'({bits_of} >> {amount}) | {fill}')};")
            return
        self.line(f"{dst} = {wrap(f'({wide})({x}) {C_OPS[op]} ({wide})({y})')};")

    def call(self, instr: Instr) -> None:
        callee, substitute_type = instr.args[0], self.substitute_type
        if isinstance(callee, Value):
            fn = self.erase(self.type_of(callee.text))
            assert isinstance(fn, Fn)
            self.emit_call(instr, self.value_name(callee.text), fn.ret, {}, operand_texts(instr.args[1:]))
        elif callee.text in self.program.externs:
            ext = self.program.externs[callee.text]
            self.emit_call(instr, callee.text, ext.ret, {}, operand_texts(instr.args[1:]))
        else:
            fun = self.program.funs[callee.text]
            sub = {p.name: substitute_type(t) for p, t in zip(fun.params, instr.tys)}
            symbol = self.request(fun, sub)
            symbol = self.specialize(fun, sub, symbol, operand_texts(instr.args[1:]), self.adapter(callee.text) is not None)
            self.emit_call(instr, symbol, fun.ret, sub, operand_texts(instr.args[1:]), self.by_ref[symbol], self.outs[symbol])

    def trait_call(self, instr: Instr) -> None:
        a = instr.args
        fun, sub = self.resolve_trait(a[0].text, a[1].text, tuple(self.substitute_type(t) for t in instr.tys))
        symbol = self.request(fun, sub)
        symbol = self.specialize(fun, sub, symbol, operand_texts(a[2:]), False)
        self.emit_call(instr, symbol, fun.ret, sub, operand_texts(a[2:]), self.by_ref[symbol], self.outs[symbol])

    def lend_in_place(self, instr: Instr, paths: tuple[str, ...]) -> None:
        """A lend adapter's call (`Plan.residences`) as its own call, lending the callee the places
        `paths` the borrowed values lie in instead of the adapter's places, its result assigned to the
        result of the destruct that follows."""
        entry = self.adapters[instr.args[0].text]
        assert entry is not None
        adapter, fun = entry
        block = fun.blocks[0]
        inner = block.instrs[len(fun.locals)]
        actual = {name: arg.text for (name, _), arg in zip(block.params, instr.args[1:])}
        actual.update((slot, path if path.startswith("&") else "&" + path) for (slot, _), path in zip(fun.locals, paths))
        sub = {p.name: t for p, t in zip(fun.params, instr.tys)}
        lhs = (self.f.blocks[self.f.label].instrs[self.f.index + 1].lhs[-1],) if adapter.returns else instr.lhs
        call = Instr(lhs, inner.op, tuple(arg if isinstance(arg, Global) else operand_of(in_caller(arg.text, actual))
                                         for arg in inner.args),
                     tys=tuple(subst(t, sub) for t in inner.tys), unsafe=inner.unsafe, pos=inner.pos)
        if call.op is Op.CALL:
            self.call(call)
        else:
            self.trait_call(call)

    def handed_back(self, instr: Instr, paths: tuple[str, ...]) -> None:
        """The destruct after a lend in place: the call assigned the result, and each value handed back
        lies in its place, or is copied out of it when it cannot be read there."""
        for name, path in zip(instr.lhs, paths):
            if self.is_live(name) and not self.erased(self.type_of(name)) and (self.f.label, name) not in self.f.plan.resident:
                self.line(f"{self.value_name(name)} = {self.place(path)[0]};")

    def store_in_place(self, target: str, construct: Instr) -> None:
        """A store of the construction just before it (`Plan.fused`): each component written into its
        member of the place, except the ones that lie there already."""
        dst, _ = self.place(target)
        ty = self.type_operand(construct)
        labels = self.labels_of(ty)
        assert labels is not None
        for (member, t), arg, part in zip(self.members(self.shape(ty)), construct.args, labels):
            if self.erased(t) or self.f.plan.resident.get((self.f.label, arg.text)) == f"{target}.{part}":
                continue
            self.line(f"{dst}.{member} = {self.value_name(arg.text)};")

    def operands(self, args: Sequence[str], refs: Sequence[bool] = ()) -> str:
        """The C arguments of a call: those that pass something; an aggregate the callee takes by
        pointer (`refs`) as the address of where it lies (`by_address`)."""
        return ", ".join(self.by_address(a, args) if k < len(refs) and refs[k] else self.operand(a)
                         for k, a in enumerate(args) if not self.erased_arg(a))

    def by_address(self, arg: str, args: Sequence[str]) -> str:
        """The address of the value `arg` for a callee that reads it through a pointer: where it lies,
        when nothing can write there while the callee runs, else a copy of it. A C variable is written by
        its own function alone, which is suspended; a local place, and memory under a place parameter, by
        its function or a lend of it, so not one the same call lends."""
        expr = self.value_name(arg)
        path = self.f.plan.resident.get((self.f.label, arg), "")
        if path.startswith("&") and (any(a.startswith("&") and not a.startswith("&*") and overlap(a, path) for a in args) or
                                     any(overlap(q, path) for q in self.f.out_paths)):
            copy = allocate(f"arg_{self.f.scratch}", self.taken)
            self.f.scratch += 1
            self.f.temps.append(f"{self.ctype(self.type_of(arg))} {copy};")
            self.line(f"{copy} = {expr};")
            return f"&{copy}"
        return f"&{expr}"

    def emit_call(self, instr: Instr, callee: str, ret: Type, sub: Mapping[str, Type], args: tuple[str, ...],
                  refs: Sequence[bool] = (), outs: Sequence[int] = ()) -> None:
        """The call, its result assigned. A callee writing elements of its result through out pointers is
        passed, for each: the place path a homed component ends up at, the caller's own out pointer for
        that element when the caller returns the result alone (`returning`), else the member of the
        result's variable (or a scratch local when the result is dead); the rest of the result is the C
        result."""
        name = instr.lhs[0]
        result = subst(ret, sub)
        live = not self.erased(result) and self.is_live(name)
        dst = self.value_name(name) if live else ""
        homed = self.away(name) if live and (self.f.label, name) in self.f.plan.made_home else {}
        members = self.members(self.shape(result)) if outs else []
        pointers = []
        own = dict(zip(self.outs[self.f.symbol], self.out_params.get(self.f.symbol, ()))) if self.f.returning else {}
        for k in outs:
            if k in homed:
                pointers.append(f"&{self.place(homed[k])[0]}")
            elif k in own and own[k][0] == self.ctype(self.element(result, k)):
                pointers.append(own[k][1])
                self.f.at_out.add((self.f.label, name, k))
            elif live:
                pointers.append(f"&{dst}.{members[k][0]}")
            else:
                temp = allocate(f"arg_{self.f.scratch}", self.taken)
                self.f.scratch += 1
                self.f.temps.append(f"{self.ctype(self.element(result, k))} {temp};")
                pointers.append(f"&{temp}")
        self.f.out_paths = [homed[k] for k in outs if k in homed]
        operands = self.operands(args, refs)
        self.f.out_paths = []
        call = f"{callee}({', '.join(x for x in [operands, *pointers] if x)})"
        if outs:
            reduced = self.reduced(result, outs)
            rest = [(m, t) for k, (m, t) in enumerate(members) if k not in outs]
            if not live or self.erased(reduced):
                self.line(f"{call};")
            else:
                temp = allocate(f"ret_{self.f.scratch}", self.taken)
                self.f.scratch += 1
                self.f.temps.append(f"{self.ctype(reduced)} {temp};")
                self.line(f"{temp} = {call};")
                for (r, _), (m, t) in zip(self.members(self.shape(reduced)), rest):
                    if not self.erased(t):
                        self.line(f"{dst}.{m} = {temp}.{r};")
        elif not live:
            self.line(f"{call};")
        else:
            self.line(f"{dst} = {call};")
        # A homed component the callee does not write through a pointer goes to its place after the call.
        for k, path in homed.items():
            if k not in outs:
                self.write_home(path, f"{dst}.{self.members(self.shape(result))[k][0]}", "")

    def atomic(self, instr: Instr, dst: Optional[str]) -> None:
        assert instr.lit is not None
        assert isinstance(instr.op, AtomicOp)
        kind, args = instr.op.kind, [self.value_name(a.text) for a in instr.args]
        if kind != "fence":
            pointer = self.type_of(instr.args[0].text)
            assert isinstance(pointer, Ptr)
            item = self.shape(pointer.inner)
            integer = isinstance(item, Prim) and item.name in INTEGERS
            transfer = isinstance(item, Ptr) or isinstance(item, Prim) and item.name == "bool"
            if not integer and (kind.startswith("fetch_") or not transfer):
                raise KursError(f"backend atomic {kind} does not support this pointee type; "
                                "fetch operations require integers, transfers require integers, bool or raw pointers",
                                instr.pos)
        if kind == "fence":
            self.line(f"__atomic_thread_fence({C_ORDER[instr.lit]});")
        elif kind == "load":
            self.line(f"{dst} = __atomic_load_n({args[0]}, {C_ORDER[instr.lit]});")
        elif kind == "store":
            self.line(f"__atomic_store_n({args[0]}, {args[1]}, {C_ORDER[instr.lit]});")
        elif kind == "swap":
            self.line(f"{dst} = __atomic_exchange_n({args[0]}, {args[1]}, {C_ORDER[instr.lit]});")
        elif kind == "compare_exchange":
            success, _, failure = instr.lit.partition("/")
            self.line(f"{dst}.e0 = {args[1]};")
            self.line(f"{dst}.e1 = __atomic_compare_exchange_n({args[0]}, &{dst}.e0, {args[2]}, 0, "
                      f"{C_ORDER[success]}, {C_ORDER[failure]});")
        else:
            self.line(f"{dst} = __atomic_{kind}({args[0]}, {args[1]}, {C_ORDER[instr.lit]});")

    def foreach(self, instr: Instr, dst: Optional[str]) -> None:
        """Each component of the result is the mapper applied to the source's component, or in the map
        form to the operand's component at the same row: a component of a zero-size type is passed as
        nothing, and a result component of one is not assigned (the call is still made)."""
        t = self.substitute_type(instr.ty) if instr.ty is not None else None
        assert isinstance(t, Foreach)
        operand = self.type_of(instr.args[0].text)
        mapped = mapped_operand(operand)
        source = "" if self.erased(operand) else self.value_name(instr.args[0].text)
        mapper = self.program.funs[instr.args[1].text]
        own = [self.substitute_type(x) for x in instr.tys]
        if len(mapper.params) != 1 + len(own):
            raise KursError("foreach mapper parameter partition disagrees", instr.pos)
        # A captured value the mapper takes by pointer (an aggregate of more than four words, as `by_ref`
        # decides for its parameter of that type) is passed by its address.
        caps = [self.by_address(c.text, ()) if self.by_pointer(self.type_of(c.text)) else self.value_name(c.text)
                for c in instr.args[2:] if not self.erased(self.type_of(c.text))]
        values = [self.value_name(c.text) for c in instr.args[2:] if not self.erased(self.type_of(c.text))]
        skeleton, rows = self.types.rows(t.source, t.indirect)
        if isinstance(skeleton, Array):
            rows = rows * skeleton.length   # every element of an array shares its one row
        # A traversal through a pointer with `*F` computes the components' addresses; under the value
        # pattern the pointer is the one component.
        pointer = mapped is None and t.indirect and isinstance(self.shape(t.source), Ptr)
        out_shape = self.shape(t)

        def apply(row: ForeachRow, component: str) -> str:
            _, item = row
            bound = self.types.binding(t, item)
            given = item if mapped is None else mapped_component(mapped, bound)
            sub = {mapper.params[0].name: bound, **dict(zip((p.name for p in mapper.params[1:]), own))}
            symbol = self.request(mapper, sub)
            if self.outs[symbol]:
                # A mapper writing elements of its result through out pointers is called through its by-value
                # entry, which returns the whole result.
                if symbol not in self.thunks:
                    self.thunks[symbol] = allocate(f"{symbol}_value", self.taken)
                arguments = ([] if not pointer and self.erased(given) else [component]) + values
                return f"{self.thunks[symbol]}({', '.join(arguments)})"
            passed = f"&{component}" if self.by_ref[symbol][0] else component
            arguments = ([] if not pointer and self.erased(given) else [passed]) + caps
            return f"{symbol}({', '.join(arguments)})"

        def assign(target: str, result: Type, call: str) -> str:
            return f"{call};" if self.erased(result) else f"{target} = {call};"

        if isinstance(skeleton, Enum):
            # A sum is traversed by value only: a pointer source points to a product or an array.
            assert isinstance(out_shape, Enum) and dst is not None and not pointer
            self.line(f"switch ({self.tag(source, operand)}) {{")
            for k, (row, (_, result)) in enumerate(zip(rows, out_shape.variants)):
                call = apply(row, self.payload(source, operand, row[0]))
                if self.erased(result):
                    self.line(f"case {k}: {call}; {' '.join(self.set_variant(dst, t, row[0], None))} break;")
                elif self.niche_layout(t) is not None:
                    self.line(f"case {k}: {dst} = {call}; break;")
                else:
                    self.line(f"case {k}: {' '.join(self.set_variant(dst, t, row[0], call))} break;")
            self.line("default: KUR_TRAP();\n  }")
            return
        out = [(f"items[{k}]", out_shape.elem) for k in range(len(rows))] if isinstance(out_shape, Array) \
            else self.members(out_shape)
        if skeleton is None:
            # A mapped operand of a leaf source is a one-component tuple.
            component = f"{source}.e0" if mapped is not None else source
            self.line(assign(f"{dst}.{out[0][0]}", out[0][1], apply(rows[0], component)))
            return
        # A mapped operand is a value of its expansion, with its own members; a source's are the skeleton's.
        accessed = self.shape(operand) if mapped is not None else skeleton
        src_access = ([f"items[{k}]" for k in range(len(rows))] if isinstance(accessed, Array)
                      else [m for m, _ in self.members(accessed)])
        for row, s_member, (d_member, result) in zip(rows, src_access, out):
            # A pointer to a zero-size component is the pointer to the whole, as `destruct` makes it.
            if pointer:
                component = f"(void*){source}" if self.erased(row[1]) else f"KUR_FIELD({source}, {s_member})"
            else:
                component = f"{source}.{s_member}"
            self.line(assign(f"{dst}.{d_member}", result, apply(row, component)))

    def store(self, path: str, ty: Type, value: str) -> None:
        """Writes `value` at the place `path` of type `ty`. A struct or tuple parameter is copied a member
        at a time: copied whole into a variable the function then updates and returns, clang may make
        that variable the caller's result slot from the start, and a loop updating it then stores it to
        memory on each turn, since a store through any byte pointer may change it there
        (`Buffer!::write_byte`). Taken apart, its members stay in registers."""
        source = self.value_name(value)
        shape = self.shape(self.substitute_type(ty))
        entry = self.f.fun.blocks[0].label
        params = {self.f.locals[entry, p] for p in self.f.params if (entry, p) in self.f.locals}
        if source in params and isinstance(shape, (Struct, Tuple)):
            for member, t in self.members(shape):
                if not self.erased(t):
                    self.line(f"{path}.{member} = {source}.{member};")
        else:
            self.line(f"{path} = {source};")

    # -------------------------------------------------------- terminators --

    def term(self, term: Terminator) -> None:
        match term:
            case Ret():
                if self.erased(self.type_of(term.value.text)):
                    self.line("return;")
                else:
                    self.give_back(term.value.text, self.value_name(term.value.text), "")
            case Jmp():
                self.edge(term.edge)
            case Jnz():
                self.line(f"if ({self.value_name(term.cond.text)}) {{")
                self.edge(term.then, indent="  ")
                self.line("} else {")
                self.edge(term.other, indent="  ")
                self.line("}")
            case Switch():
                self.switch(term)
            case Unreachable():
                instrs = self.f.blocks[self.f.label].instrs
                if not instrs or instrs[-1].op is not Op.TRAP:  # a `trap` has written its own
                    self.line("KUR_TRAP();")

    def edge_value(self, edge: Edge, index: int, payload: Optional[str], skip: int) -> tuple[Optional[str], str]:
        if index < skip:
            return None, payload or ""
        arg = edge.args[index - skip]
        return arg.text, "" if self.erased(self.type_of(arg.text)) else self.value_name(arg.text)

    def edge(self, edge: Edge, payload: Optional[str] = None, source: str = "", indent: str = "") -> None:
        """A jump assigns the target's live parameters that own a C variable, since a forwarded parameter
        reads its origin's (`source` is the C variable `payload` reads); a jump to a return join returns
        the value it passes there. A value of a zero-size type is `""`:
        nothing is assigned or returned."""
        target = self.f.blocks[edge.target]
        skip = int(payload is not None)
        if target.label in self.f.plan.return_index:
            index = self.f.plan.return_index[target.label]
            name, value = self.edge_value(edge, index, payload, skip)
            if value:
                self.give_back(name, value, indent)
            else:
                self.line(f"{indent}return;")
            return
        moves, homes = [], []
        for index, (n, t) in enumerate(target.params):
            if (target.label, n) not in self.f.plan.variables:
                continue
            name, value = self.edge_value(edge, index, payload, skip)
            if not value:
                continue
            base = source if name is None else self.value_base(name)
            homed = self.f.plan.homed.get((target.label, n), {})
            if not homed:
                moves.append((self.cname(target.label, n), t, False, value, base))
                continue
            # The components written where they end up (`Plan.home_params`): the others are assigned one by
            # one, and the homed ones after every other assignment, unless the value's making wrote them.
            for k, (member, mt) in enumerate(self.members(self.shape(self.substitute_type(t)))):
                if k not in homed and not self.erased(mt):
                    moves.append((f"{self.cname(target.label, n)}.{member}", mt, False, f"{value}.{member}", base))
                elif k in homed and (self.f.label, name) not in self.f.plan.made_home:
                    homes.append((homed[k], f"{value}.{member}"))
        if moves:
            self.assign(moves, indent)
        for path, value in homes:
            self.write_home(path, value, indent)
        self.line(f"{indent}goto {self.f.labels[target.label]};")

    def write_home(self, path: str, value: str, indent: str) -> None:
        """Writes `value` at the place path `path` where a homed component ends up, unless it lies there."""
        target = self.place(path)[0]
        if target != value:
            self.line(f"{indent}{target} = {value};")

    def has_loop(self) -> bool:
        """Whether the current function has a loop: an edge to a block no later in reverse postorder."""
        if self.f.symbol not in self.loops:
            order = self.f.plan.reverse_postorder()
            rank = {block.label: i for i, block in enumerate(order)}
            self.loops[self.f.symbol] = any(edge.target in rank and rank[edge.target] <= rank[label]
                                          for label in rank for edge, _ in self.f.plan.outgoing[label])
        return self.loops[self.f.symbol]

    def give_back(self, name: Optional[str], value: str, indent: str) -> None:
        """Returns the value `value` (of the SSA value `name`, if known): each element written through an
        out pointer is assigned to its pointee, unless it is there already, and the rest returned."""
        outs = self.out_params.get(self.f.symbol)
        if not outs:
            # A struct or tuple variable a function with a loop returns is returned a member at a time.
            # Returned whole, clang makes the variable the caller's result slot, and each turn of the
            # loop that updates it then stores it there, since a store through any byte pointer may
            # change the slot (`Buffer!::write_byte`). Copied out, it stays in registers until the
            # return. Without a loop that fold saves a copy, and a member-wise return there makes
            # callers that copy the result whole load it straight after the narrower stores.
            shape = self.shape(self.f.ret_type)
            if isinstance(shape, (Struct, Tuple)) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", value) and self.has_loop():
                parts = [f".{m} = {value}.{m}" for m, t in self.members(shape) if not self.erased(t)]
                self.line(f"{indent}return ({self.ctype(self.f.ret_type)}){{ {', '.join(parts)} }};")
                return
            self.line(f"{indent}return {value};")
            return
        ks = self.outs[self.f.symbol]
        members = self.members(self.shape(self.f.ret_type))
        for k, (_, cname) in zip(ks, outs):
            if (self.f.label, name, k) not in self.f.at_out:
                self.line(f"{indent}*{cname} = {value}.{members[k][0]};")
        reduced = self.reduced(self.f.ret_type, ks)
        if self.erased(reduced):
            self.line(f"{indent}return;")
            return
        rest = [m for k, m in enumerate(members) if k not in ks]
        parts = [f".{r} = {value}.{m}" for (r, _), (m, t) in zip(self.members(self.shape(reduced)), rest) if not self.erased(t)]
        self.line(f"{indent}return ({self.ctype(reduced)}){{ {', '.join(parts)} }};")

    def assign(self, moves: Sequence[tuple[str, Type, bool, str, str]], indent: str) -> None:
        """Assigns each `(variable, type, whether a place's pointer, value, the variable it reads)` at once:
        one after another when no assignment overwrites what a later one reads, else through scratch locals."""
        moves = [move for move in moves if move[0] != move[3]]
        if any(root_of(moves[k][0]) == later[4] for k in range(len(moves)) for later in moves[k + 1:]):
            temps: list[str] = []
            for _, t, place, value, _ in moves:
                temp = allocate(f"edge_{self.f.scratch}", self.taken)
                self.f.scratch += 1
                self.f.temps.append(f"{self.ctype(self.substitute_type(t))}{'*' if place else ''} {temp};")
                self.line(f"{indent}{temp} = {value};")
                temps.append(temp)
            for move, temp in zip(moves, temps):
                self.line(f"{indent}{move[0]} = {temp};")
        else:
            for dst, _, _, value, _ in moves:
                self.line(f"{indent}{dst} = {value};")

    def switch(self, term: Switch) -> None:
        arg = term.scrutinee
        if is_lend(arg):
            source, _ = self.place(arg.text)
            base = source
        else:
            source, base = self.value_name(arg.text), self.value_base(arg.text)
        ty = self.substitute_type(term.ty)
        variants = self.types.variants(self.erase(ty))
        names = [n for n, _ in variants]
        self.line(f"switch ({self.tag(source, ty)}) {{")
        for arm in term.arms:
            index = names.index(arm.variant)
            self.line(f"case {index}:")
            if is_lend(arg):
                payload = None
            elif self.erased(variants[index][1]):
                payload = ""
            else:
                payload = self.payload(source, ty, arm.variant)
            self.line("  {")
            self.edge(arm.edge, payload, base, indent="    ")
            self.line("  }")
        self.line("default: KUR_TRAP();")
        self.line("}")

    # ---------------------------------------------------------- tail calls --

    def tail_call(self, call: Instr) -> bool:
        """A call whose result its block returns (`Plan.tail_call`), as a jump when the C allows one:

        - a call of the function being emitted, with the same specialization, assigns the call's
          arguments to the parameters and jumps to the entry block, unless it lends a local place, whose
          storage the next round would reuse;
        - a call of another Kursal function is `KUR_MUSTTAIL return f(...)` when Clang's `musttail`
          holds without question: the callee's C parameter and result types are the caller's, each a
          scalar (a C integer, float or pointer type), and the call lends no local place and the caller
          has no `alloca`, so no argument points into the caller's frame, which the tail call frees.

        Returns whether it wrote the call; otherwise the block is written as usual."""
        a = call.args
        if call.op is Op.CALL:
            if isinstance(a[0], Value) or a[0].text in self.program.externs:
                return False
            fun = self.program.funs[a[0].text]
            sub = {p.name: self.substitute_type(t) for p, t in zip(fun.params, call.tys)}
            args = a[1:]
        else:
            fun, sub = self.resolve_trait(a[0].text, a[1].text, tuple(self.substitute_type(t) for t in call.tys))
            args = a[2:]
        if any(isinstance(arg, Place) and root_of(arg.text) not in self.f.params for arg in args):
            return False
        symbol = self.request(fun, sub)
        if symbol == self.f.symbol:
            entry = self.f.fun.blocks[0]
            moves = []
            for (name, ty), arg, (ctype, _, _) in zip(entry.params, args, self.heads[self.f.symbol][2]):
                if ctype == "void":
                    continue
                if name.startswith("&") and arg.text != name:
                    self.looping.add(self.f.symbol)
                    base = self.value_name(arg.name) if isinstance(arg, RawTarget) else self.cname(entry.label, root_of(arg.text))
                    moves.append((self.cname(entry.label, name), ty, True, self.operand(arg.text), base))
                elif not name.startswith("&") and self.f.plan.is_live(entry.label, name):
                    moves.append((self.cname(entry.label, name), ty, False, self.value_name(arg.text), self.value_base(arg.text)))
            self.assign(moves, "")
            self.line(f"goto {self.f.labels[entry.label]};")
            return True
        ret, _, params = self.heads[self.f.symbol]
        callee_ret = subst(fun.ret, sub)
        callee_ptypes = [(self.ctype(subst(t, sub)), lend_mode(k, fun.places, fun.shared))
                         for k, t in enumerate(fun.ptypes)]
        callee_params = [ct + pointer_to(mode) for ct, mode in callee_ptypes if ct != "void"]
        scalar = set(C_PRIMS.values())
        same = (not isinstance(callee_ret, Never) and self.ctype(callee_ret) == ret and
                callee_params == [ctype + pointer_to(place) for ctype, _, place in params if ctype != "void"])
        if not same or self.f.plan.has_alloca or \
                not all(t in scalar or t.endswith("*") for t in [ret, *callee_params]):
            return False
        self.line(f"KUR_MUSTTAIL return {symbol}({self.operands(operand_texts(args))});")
        return True


# The C of each operation an instruction may need written (`Backend.instr`).
EMITTERS: dict[Operation, Callable[[Backend, Instr], None]] = {
    Op.CONST: Backend.emit_const,
    Op.CONSTRUCT: Backend.emit_construct,
    Op.CONSTRUCT_VARIANT: Backend.emit_construct_variant,
    Op.VARIANT_TAG: Backend.emit_variant_tag,
    Op.TO_PTR: Backend.emit_unchanged,
    Op.INT_CAST: Backend.emit_int_cast,
    Op.FLOAT_CAST: Backend.emit_float_cast,
    Op.CAST: Backend.emit_cast,
    Op.CALL: Backend.call,
    Op.TRAIT_CALL: Backend.trait_call,
    Op.FN: Backend.emit_fn,
    Op.ALLOCA: Backend.emit_alloca,
    Op.SIZEOF: Backend.emit_sizeof,
    Op.DATA: Backend.emit_data_address,
    Op.TRAP: Backend.emit_trap,
    FloatOp.SQRT: Backend.emit_sqrt,
    FloatOp.FNEG: Backend.emit_fneg,
    Op.PACK: Backend.emit_unchanged,
    Op.OPEN: Backend.emit_unchanged,
    Op.PTR_LOAD: Backend.emit_ptr_load,
    Op.PTR_LOAD_VOLATILE: Backend.emit_ptr_load_volatile,
    Op.PTR_OFFSET: Backend.emit_ptr_offset,
    Op.PTR_STORE: Backend.emit_ptr_store,
    Op.PTR_STORE_VOLATILE: Backend.emit_ptr_store,
    Op.LOAD: Backend.emit_load,
    Op.STORE: Backend.emit_store,
    Op.FOREACH: Backend.emit_foreach,
    **{op: Backend.emit_primitive for op in (*C_OPS, BitsOp.SHL, BitsOp.SHR)},
    **{op: Backend.emit_bit_count for op in BitCountOp},
    **{op: Backend.emit_atomic for op in AtomicOp},
}


def type_header(program: Program, checker: Checker, names: Sequence[str], consts: Sequence[str] = ()) -> str:
    """A C header of the definitions of the types `names`, and of the types their fields need, as `emit_c`
    defines them, so C can use their fields by name; and a `#define` of each of the constants `consts`, by
    the last segment of its path, for C and for assembly that the C preprocessor reads. Each type is
    exposed, not generic and has a C struct of its own; each constant is an integer or a bool whose value
    is known before the target (`Program.consts`). The definitions of types are for C alone, so assembly can
    include the header too. The header is made by a backend of its own, so its C names depend on those
    types alone and on nothing else in the program. A constant's name is no other name the header defines
    or includes (`header_clash`): a `#define` of it would change that name, for C or for assembly alone."""
    defines: dict[str, str] = {}
    for path in consts:
        const = program.consts.get(path)
        if const is None:
            raise KursError(f"backend: no integer or bool constant {path} with a value for the type header")
        name = path.rsplit("::", 1)[-1]
        # KURS takes a constant's path as it is written, so its last name may be no identifier of C's.
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) is None:
            raise KursError(f"backend: the constant {path} is named {name}, which is no C identifier")
        if name in defines:
            raise KursError(f"backend: the constants {defines[name]} and {path} are both {name} in the type header")
        if name in C_KEYWORDS:
            raise KursError(f"backend: the constant {path} is named {name}, a C keyword")
        defines[name] = path
    backend = Backend(program, checker)
    for name in names:
        decl = program.types.get(name)
        if decl is None:
            raise KursError(f"backend: no type {name} for the type header")
        if decl.params:
            raise KursError(f"backend: {name} is generic; a type header holds only types that are not")
        if decl.exposure is not None:
            raise KursError(f"backend: {name} does not expose its shape, so it cannot be in a type header")
        ty = Named(name)
        shape = backend.shape(ty)
        shaped = isinstance(shape, (Struct, Tuple, Array)) or \
            isinstance(shape, Enum) and backend.types.niche_variant(shape.variants) is None
        if not shaped or backend.types.zero_size(ty):
            raise KursError(f"backend: {name} has no C struct of its own, so it cannot be in a type header")
        backend.ctype(ty)
    while backend.pending:
        backend.define(next(iter(backend.pending)))
    body = [*backend.forward, *backend.defs]
    used = {m.group(0) for line in body for m in re.finditer(r"[A-Za-z0-9_]+", line) if not m.group(0)[0].isdigit()}
    for name, path in defines.items():
        clash = header_clash(name, used)
        if clash is not None:
            raise KursError(f"backend: the constant {path} is named {name}, {clash}")
    lines = [f"#define {name} {c_value(program.consts[path])}" for name, path in defines.items()]
    return "\n".join([f"#ifndef {HEADER_GUARD}", f"#define {HEADER_GUARD}", *lines, "#ifndef __ASSEMBLER__",
                      "#include <stddef.h>", "#include <stdint.h>", *body, "#endif", "#endif"]) + "\n"


HEADER_GUARD = "KURSAL_TYPES_H"
# What <stddef.h> declares, and what <stdint.h> does beyond the names its pattern covers (`header_clash`),
# with C23's and Annex K's.
STDDEF_NAMES = {"NULL", "offsetof", "unreachable", "size_t", "ptrdiff_t", "wchar_t", "max_align_t", "nullptr_t", "rsize_t"}
STDINT_NAMES = {f"{limit}_{end}" for limit in ("PTRDIFF", "SIG_ATOMIC", "WCHAR", "WINT") for end in ("MIN", "MAX", "WIDTH")} | \
    {"SIZE_MAX", "SIZE_WIDTH", "RSIZE_MAX"}


def header_clash(name: str, used: set[str]) -> Optional[str]:
    """Why a `#define` of `name` in a type header would change another of its names, whose definitions use
    the identifiers `used`; `None` when it would not. C reserves each name that begins with `_`, and
    <stdint.h> each macro that begins with `INT` or `UINT` and ends with `_MAX`, `_MIN`, `_WIDTH` or `_C`,
    and each type that begins with `int` or `uint` and ends with `_t` (the standard's future library directions)."""
    if name.startswith("_"):
        return "which C reserves for its implementation"
    if name in STDDEF_NAMES:
        return "which <stddef.h> declares"
    if name in STDINT_NAMES or name.startswith(("INT", "UINT")) and name.endswith(("_MAX", "_MIN", "_WIDTH", "_C")) or \
            name.startswith(("int", "uint")) and name.endswith("_t"):
        return "which <stdint.h> declares"
    if name == HEADER_GUARD or name in used:
        return "which the type header's definitions use"
    return None


def c_value(const: Const) -> str:
    """The value of `const` as C and assembly both read it, with no suffix, which assembly does not take: a
    bool is 1 or 0, an integer above the largest `int64_t` is in hexadecimal, as C reads an unsigned one,
    and a negative one is in parentheses."""
    if const.ty.name == "bool":
        return "1" if const.lit == "true" else "0"
    value = int(const.lit)
    if value < -(1 << 63) + 1:
        return f"(-{(1 << 63) - 1}-1)"
    if value < 0:
        return f"({value})"
    return hex(value) if value >= 1 << 63 else str(value)


def emit_c(program: Program, checker: Checker, entry: Optional[str] = None, runtime: Optional[dict[str, str]] = None,
           files: Optional[Callable[[ModuleId], object]] = None, paranoid: bool = False) -> str:
    """The C of `program`; with an `entry`, also C's `main`, which calls it (`Backend.entry_wrapper`)
    through the hooks of the build's `runtime` (`resolve.runtime_of`). `files` names the file
    of a module of a program lowered from source, for the errors of the specialization check. With
    `paranoid` (`build --paranoid`), the program each KURS pass makes passes the checker again, so a
    pass that breaks it stops the build instead of reaching C."""
    # Specialization terminates in the program as written, whose functions its errors name.
    check_mono_termination(program, files)
    program, fun_types = inline_calls(program, checker.typed)
    if paranoid:
        check_program(program)
    program, fun_types = propagate_copies(program, fun_types)
    if paranoid:
        check_program(program)
    return Backend(program, checker, fun_types).emit_program(entry, runtime, files)
