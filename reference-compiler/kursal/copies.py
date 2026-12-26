"""Copy propagation: a KURS-to-KURS pass on a checked program, before any backend.

A `copy` is how a Copy value is read more than once. Lowering reads a block's parameters through
copies of them, so most copies only rename their source: nothing else in the block reads it. Such a
copy goes, and what read its result reads the source instead; a chain of renames collapses to its
first source. A copy whose source is read elsewhere in its block stays.

Names are local to their block, so nothing crosses a block, and an edge whose argument is renamed is
still the same edge. The copy's result has its source's type, and every read it had is now a read of
the source, which nothing else read: the output is KURS the checker accepts again, with the same
type at every name it keeps."""

from __future__ import annotations

from collections import Counter
from dataclasses import replace

from .core import Op, Block, Edge, Fun, Instance, Jmp, Jnz, Program, Ret, Switch, Terminator, Type


def value_read(arg: str) -> str | None:
    """The value an operand reads: `%x`, or the pointer of a raw target `&*%x`; none for a place."""
    if arg.startswith("%"):
        return arg
    if arg.startswith("&*"):
        return arg[2:]
    return None


def reads(block: Block) -> Counter[str]:
    """How many times the block reads each value: as an operand, in its terminator, or on an edge."""
    found: Counter[str] = Counter()
    for instr in block.instrs:
        for arg in instr.args:
            value = value_read(arg)
            if value is not None:
                found[value] += 1
    term = block.term
    if isinstance(term, Ret):
        found[term.value] += 1
    elif isinstance(term, Jmp):
        found.update(term.edge.args)
    elif isinstance(term, Jnz):
        found[term.cond] += 1
        found.update(term.then.args)
        found.update(term.other.args)
    elif isinstance(term, Switch):
        if not term.scrutinee.startswith("&"):
            found[term.scrutinee] += 1
        for arm in term.arms:
            found.update(arm.edge.args)
    return found


def propagate_block(block: Block) -> Block:
    """`block` without the copies that only rename their source."""
    counts = reads(block)
    to: dict[str, str] = {}
    for instr in block.instrs:
        if instr.op is Op.COPY and instr.args[0].startswith("%") and counts[instr.args[0]] == 1:
            to[instr.lhs[0]] = to.get(instr.args[0], instr.args[0])
    if not to:
        return block

    def name(arg: str) -> str:
        if arg.startswith("%"):
            return to.get(arg, arg)
        if arg.startswith("&*") and arg[2:] in to:
            return "&*" + to[arg[2:]]
        return arg

    def edge(e: Edge) -> Edge:
        return replace(e, args=tuple(map(name, e.args)))

    term: Terminator = block.term
    if isinstance(term, Ret):
        term = replace(term, value=name(term.value))
    elif isinstance(term, Jmp):
        term = replace(term, edge=edge(term.edge))
    elif isinstance(term, Jnz):
        term = replace(term, cond=name(term.cond), then=edge(term.then), other=edge(term.other))
    elif isinstance(term, Switch):
        term = replace(term, scrutinee=name(term.scrutinee),
                       arms=tuple(replace(arm, edge=edge(arm.edge)) for arm in term.arms))
    instrs = tuple(replace(i, args=tuple(map(name, i.args))) for i in block.instrs
                   if not (i.op is Op.COPY and i.lhs[0] in to))
    return replace(block, instrs=instrs, term=term)


def propagate_fun(fun: Fun) -> Fun:
    """`fun` without the copies that only rename their source."""
    blocks = tuple(propagate_block(b) for b in fun.blocks)
    if all(new is old for new, old in zip(blocks, fun.blocks)):
        return fun
    return replace(fun, blocks=blocks)


def propagate_copies(program: Program, typed: dict[int, dict[tuple[str, str], Type]]) \
        -> tuple[Program, dict[int, dict[tuple[str, str], Type]]]:
    """`program` without the copies that only rename their source, and the types of each of its
    functions' values by the function's `id`, as `typed` gives them for the function it was."""
    out: dict[int, dict[tuple[str, str], Type]] = {}

    def fun(f: Fun) -> Fun:
        new = propagate_fun(f)
        out[id(new)] = typed[id(f)]
        return new

    def instance(inst: Instance) -> Instance:
        return replace(inst, methods=tuple(fun(m) for m in inst.methods))

    return replace(program, funs={n: fun(f) for n, f in program.funs.items()},
                   instances={t: [instance(i) for i in insts] for t, insts in program.instances.items()}), out
