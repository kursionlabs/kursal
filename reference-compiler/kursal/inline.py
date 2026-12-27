"""Inlining: a KURS-to-KURS pass on a checked program, before copy propagation.

A call of a function of one block may become that block, in the caller's block where the call
stood: no block is added and no edge changes. Two kinds of callee are inlined, both of which would
otherwise sit apart from their caller, where no C compiler sees through them:

- A forwarder: its body only passes its arguments on to one call and returns what it returns, as
  `writef` calls the f-string it is given with the context `()`. A forwarder is defined in one module
  and called from others, whose C files are not its own. Its body is instructions that only move
  values (`copy`, `load` and `store` of a whole place, `construct` of `()` or of a unit struct), then
  one `call` or `trait_call`, whose result it returns. A unit struct is a struct with no fields, no
  type parameters and no premises whose shape is exposed everywhere, as `HeapAllocator.{}`, which a heap form
  passes to its source form (`push` calls `push_in` with the heap): like `()`, it carries no data,
  so there is nothing for a specialization to fold, and every module may build it. A body that passes a constant on, as `peek_word(a)` calls
  `peek_n(a, 8)`, is no forwarder: it is the callee specialized at that constant, whose C the C
  compiler builds once, unrolling a loop on it, for every caller to share; spliced into each caller,
  it would be built again in each.
- A closure used once, in the function it is written in (lowering names it after that function,
  `f#closure3`): the code of an f-string, which the parser makes for the one call it is passed to, is
  the common one. It is called through the value a `fn` of it made in the same block. Inlining it
  grows nothing, and it is part of its function's source already, so a trap in it is reported as
  that function's.

The body's values and locals take fresh names in the caller, by round and call (`%v4#i1_2`,
`&self#7#i1_2`), passing over a call whose names the caller already binds, except the value
it returns, which takes the call's result's name, and a pointer's target (`&*%p`) follows its pointer's
new name; its place parameters become the paths the call lent,
and its type parameters the call's type arguments (or the `fn`'s). Every block of the caller but its
entry declares the new locals empty: the callee's `ret` left them holding nothing linear, and a local
holding nothing linear may be declared empty.

The output is KURS the checker accepts again (the tests check it; a build does with `--paranoid`), and the backend's own checks find
what they found before. Each instruction keeps its meaning in the caller:

- The call discharged the callee's premises where it stood, which are the premises its instructions
  need. A forwarder whose premises, or whose callee's, include `Exposed`, which is answered per module,
  is left alone, as is a forwarder's field path, whose step through a struct is checked by its module;
  a closure is in its caller's module, so neither arises.
- No type is formed that the caller did not have: a forwarder's values are its arguments, `()` and
  its call's result, and the calls it makes stay calls, whose specializations the backend sizes as
  before; a closure's are its captures', which the caller made. (A body that built new types from its
  type arguments, such as `(tuple T T)`, could form a type too large to exist, which no check would
  see in a caller that is not generic.)
- A brand its types mention is the call's brand argument, in scope where the call stood; a call that
  would give one of the callee's locals a brand of the caller's block stays a call, since a local's type
  mentions only its function's own brands. A body that opens a package or makes a fresh brand (`open`,
  `fresh`) is left alone.
- An `alloca` is left in its own function: in a caller's loop it would grow the stack each time round.
- A forwarder whose call names a method not exposed to the caller's module stays a call: the KURS
  checker checks a call against the callee's exposure in the module it stands in.
- An `unsafe fn` and an `#[inline(never)]` one are left alone."""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
from typing import Iterator, Mapping, Optional

from .core import Op, Operation, BRAND, Fun, Instance, Instr, ModuleId, Named, Param, Premise, Program, Ret, Struct, Tuple, Type, root_of
from .core import Global, Operand, Value, Place, RawTarget, operand_of
from .types import free_brands, subst

# The instructions a forwarder may make before its call: each only moves values, none makes a constant.
MOVES: frozenset[Operation] = frozenset((Op.COPY, Op.LOAD, Op.STORE, Op.CONSTRUCT))
# The instructions an inlined body may not make.
STAYS: frozenset[Operation] = frozenset((Op.ALLOCA, Op.OPEN, Op.FRESH))
# How many times inlining runs over the program: a forwarder may forward to a forwarder.
ROUNDS = 4

Typed = dict[int, dict[tuple[str, str], Type]]


def module_free(premises: tuple[Premise, ...]) -> bool:
    """Whether no premise is answered per module."""
    return all(p.trait != "Exposed" for p in premises)


def whole(arg: Operand) -> bool:
    """Whether an operand names a value, or a whole place: no field path, no raw target."""
    match arg:
        case Place(path):
            return "." not in path
        case RawTarget():
            return False
    return True


def bound_names(fun: Fun) -> list[str]:
    """The names `fun` binds: its locals, its blocks' parameters and what its instructions make."""
    return [name for name, _ in fun.locals] + [name for b in fun.blocks for name in
                                                [p for p, _ in b.params] + [n for i in b.instrs for n in i.lhs]]


def one_block(fun: Fun) -> bool:
    """Whether `fun` may be inlined at all: one block that returns a value its instructions make, none of
    which stays in its function."""
    if len(fun.blocks) != 1 or fun.unsafe or fun.inline == "never":
        return False
    block = fun.blocks[0]
    if not isinstance(block.term, Ret) or not any(block.term.value.text in i.lhs for i in block.instrs):
        return False
    return all(i.op not in STAYS and not i.binders for i in block.instrs)


def forwarder(fun: Fun, program: Program) -> bool:
    """Whether `fun` is a forwarder (module docstring)."""
    if not one_block(fun) or not module_free(fun.premises):
        return False
    block = fun.blocks[0]
    assert isinstance(block.term, Ret)
    *moves, call = block.instrs
    if call.op not in (Op.CALL, Op.TRAIT_CALL) or call.lhs != (block.term.value.text,):
        return False
    if call.op is Op.CALL and not isinstance(call.args[0], Value):
        callee = program.funs.get(call.args[0].text)
        if callee is None or not module_free(callee.premises):
            return False
    operands = call.args[1:] if call.op is Op.CALL else call.args[2:]
    if not all(whole(a) for a in operands):
        return False
    for instr in moves:
        if instr.op not in MOVES or instr.unsafe or not all(whole(a) for a in instr.args):
            return False
        if instr.op is Op.CONSTRUCT and instr.ty != Tuple(()) and not unit_struct(instr, program):
            return False
    return True


def unit_struct(instr: Instr, program: Program) -> bool:
    """Whether `instr` constructs a unit struct (module docstring): no fields, no type parameters, no
    premises (one may be answered per module, as `Exposed`), transparent, not linear, so any module
    builds the same value with no type it lacks."""
    ty = instr.ty
    if instr.args or not isinstance(ty, Named) or ty.args:
        return False
    decl = program.types.get(ty.name)
    return (decl is not None and not decl.params and not decl.premises and decl.exposure is None and not decl.linear
            and isinstance(decl.body, Struct) and not decl.body.fields)


def exposed_to(fun: Fun, module: Optional[ModuleId]) -> bool:
    """Whether `fun` may be called from `module`: anywhere when it has no exposure, else from its own
    module (`owner`) or from inside its scope (`within`)."""
    if fun.exposure is None:
        return True
    mode, scope = fun.exposure
    if module is None:
        return False
    return module == scope if mode == "owner" else module.within(scope)


def all_funs(program: Program) -> Iterator[Fun]:
    yield from program.funs.values()
    for insts in program.instances.values():
        for inst in insts:
            yield from inst.methods


def uses(program: Program) -> Counter[str]:
    """How many instructions of the program name each function: a `call` of it, or a `fn` of it."""
    found: Counter[str] = Counter()
    for fun in all_funs(program):
        for block in fun.blocks:
            for instr in block.instrs:
                if instr.op in (Op.CALL, Op.FN) and not isinstance(instr.args[0], Value):
                    found[instr.args[0].text] += 1
    return found


class Inliner:
    def __init__(self, program: Program, typed: Typed, round: int) -> None:
        self.round = round
        self.program = program
        self.typed = typed
        used = uses(program)
        self.forwarders = {name for name, f in program.funs.items() if forwarder(f, program)}
        self.once = {name for name, f in program.funs.items() if used[name] == 1 and one_block(f)}

    def callee(self, caller: Fun, instr: Instr, made: Mapping[str, Instr]) -> Optional[tuple[Fun, tuple[Type, ...]]]:
        """The function a call of `caller` inlines, and its type arguments; none for a call that stays.
        `made` gives the `fn` each value of the block was made by, through its copies."""
        if instr.op is not Op.CALL or any(isinstance(a, RawTarget) for a in instr.args):
            return None
        target = instr.args[0]
        if isinstance(target, Value):
            fn = made.get(target.text)
            if fn is None:
                return None
            name, tys = fn.args[0], fn.tys
        else:
            name, tys = target, instr.tys
        fun = self.program.funs.get(name.text)
        if fun is None or name.text == caller.name:
            return None
        if name.text in self.forwarders and not isinstance(target, Value) and self.passes_on_exposed(fun, caller):
            return fun, tys
        if isinstance(target, Value) and name.text in self.once and name.text.startswith(caller.name + "#closure") \
                and fun.module == caller.module:
            return fun, tys
        return None

    def passes_on_exposed(self, forwarder: Fun, caller: Fun) -> bool:
        """Whether the function `forwarder` calls is exposed to `caller`'s module, as its call would be
        there once inlined (module docstring)."""
        call = forwarder.blocks[0].instrs[-1]
        if call.op is not Op.CALL or isinstance(call.args[0], Value):
            return True
        target = self.program.funs.get(call.args[0].text)
        return target is None or exposed_to(target, caller.module)

    def fun(self, caller: Fun, outer: tuple[Param, ...] = ()) -> tuple[Fun, dict[tuple[str, str], Type]]:
        types = dict(self.typed[id(caller)])
        # A local's type mentions only the function's own brands (`Formation.function`).
        generic = {"static"} | {p.name for p in outer + caller.params if p.kind == BRAND}
        locals_ = list(caller.locals)
        added: list[str] = []
        blocks = []
        count = 0
        # The names the caller binds: an inlined body's names are none of them.
        taken = set(bound_names(caller))
        for block in caller.blocks:
            instrs: list[Instr] = []
            made: dict[str, Instr] = {}
            for instr in block.instrs:
                if instr.op is Op.FN:
                    made[instr.lhs[0]] = instr
                elif instr.op is Op.COPY and instr.args[0].text in made:
                    made[instr.lhs[0]] = made[instr.args[0].text]
                found = self.callee(caller, instr, made)
                if found is None:
                    instrs.append(instr)
                    continue
                fun, tys = found
                sub: Mapping[str, Type] = {p.name: t for p, t in zip(fun.params, tys)}
                if not all(free_brands(subst(ty, sub)) <= generic for _, ty in fun.locals):
                    instrs.append(instr)
                    continue
                # The calls one function inlines share a count, which names their values and locals apart;
                # each round's names differ from an earlier round's, whose bodies this one may inline into.
                # A count whose names the caller already binds is passed over.
                made_names = bound_names(fun)
                count += 1
                while any(f"{name}#i{self.round}_{count}" in taken for name in made_names):
                    count += 1
                suffix = f"#i{self.round}_{count}"
                taken.update(name + suffix for name in made_names)
                instrs.extend(self.body(fun, instr, sub, suffix, block.label, types))
                for name, ty in fun.locals:
                    locals_.append((name + suffix, subst(ty, sub)))
                    added.append(name + suffix)
            blocks.append(replace(block, instrs=tuple(instrs)))
        if not count:
            return caller, types
        if added:
            blocks = [blocks[0]] + [replace(b, empty=b.empty + tuple(added)) for b in blocks[1:]]
        return replace(caller, blocks=tuple(blocks), locals=tuple(locals_)), types

    def body(self, fun: Fun, call: Instr, sub: Mapping[str, Type], suffix: str, label: str,
             types: dict[tuple[str, str], Type]) -> list[Instr]:
        """The instructions of `fun`'s block, made at `call` in the caller's block `label`; the types of the
        values they make go in `types`."""
        entry = fun.blocks[0]
        values: dict[str, str] = {}
        places: dict[str, str] = {name: name + suffix for name, _ in fun.locals}
        for (name, _), arg in zip(entry.params, call.args[1:]):
            (places if name.startswith("&") else values)[name] = arg.text
        assert isinstance(entry.term, Ret)
        result = entry.term.value
        fun_types = self.typed[id(fun)]

        def renamed_text(arg: str) -> str:
            if arg.startswith("%"):
                return values[arg]
            if arg.startswith("&*"):
                # The target of a pointer: the pointer is a value of the body's.
                root = root_of(arg)
                return "&*" + values[root[2:]] + arg[len(root):]
            if arg.startswith("&"):
                root = root_of(arg)
                return places[root] + arg[len(root):]
            return arg

        out = []
        for instr in entry.instrs:
            # The operands first: an instruction reads what was made before it.
            # A global name stays.
            args = tuple(a if isinstance(a, Global) else operand_of(renamed_text(a.text)) for a in instr.args)
            for name in instr.lhs:
                values[name] = call.lhs[0] if name == result.text else name + suffix
                if name != result.text:
                    types[(label, values[name])] = subst(fun_types[(entry.label, name)], sub)
            out.append(replace(instr, lhs=tuple(values[n] for n in instr.lhs), args=args,
                               ty=None if instr.ty is None else subst(instr.ty, sub),
                               tys=tuple(subst(t, sub) for t in instr.tys)))
        return out


def inline_calls(program: Program, typed: Typed) -> tuple[Program, Typed]:
    """`program` with each call it inlines replaced by the callee's body, and the types of each of its
    functions' values by the function's `id`, as `typed` gives them for the function it was."""
    for round in range(1, ROUNDS + 1):
        inliner = Inliner(program, typed, round)
        if not inliner.forwarders and not inliner.once:
            break
        out: Typed = {}
        changed = False

        def fun(f: Fun, outer: tuple[Param, ...] = ()) -> Fun:
            nonlocal changed
            new, types = inliner.fun(f, outer)
            changed = changed or new is not f
            out[id(new)] = types
            return new

        def instance(inst: Instance) -> Instance:
            return replace(inst, methods=tuple(fun(m, inst.params) for m in inst.methods))

        program = replace(program, funs={n: fun(f) for n, f in program.funs.items()},
                          instances={t: [instance(i) for i in insts] for t, insts in program.instances.items()})
        typed = out
        if not changed:
            break
    return program, typed
