"""SCC restrictions for instance search and function specialization.

For specialization inside a recursive component, pass parameters unchanged or choose fixed types.
A trait call specializes the instance it selects, at the parameters matching its head binds, so
those count rather than the trait's arguments: a call at Vec[T] of an instance over Vec[U] passes
T unchanged, and one at T of an instance over Wrap[U] binds U to a part of T.
Across components, arbitrary construction is finite because the SCC graph is a
DAG. Instance matching only extracts subterms of the trait arguments. Thus each
component draws from a finite set of incoming types, constants and subterms;
memoizing specialization tuples exhausts that set. This is conservative: a
rejected cycle need not actually grow (another edge might reset its arguments).
Instance search instead requires structural descent on every recursive edge.
"""

from collections.abc import Callable, Iterable, Sequence
from typing import Optional

from .coherence import binders_as_wildcards, copy_meets_linear
from .core import Op, BRAND, Foreach, Fun, Instance, Instr, ModuleId, Named, Param, Premise, Program, Type
from .sexpr import KursError, Position, located
from .types import Surface, free_names, show, strict_subterm, subst
from .unify import Meta, instantiate, metas, prune, unify, zonk

type Key = tuple[str, ...]  # (function,) or (trait, method, instance index)


def components(graph: dict[Key, set[Key]]) -> dict[Key, int]:
    """Tarjan's algorithm: mutually reachable nodes receive the same ID."""
    indices: dict[Key, int] = {}
    low: dict[Key, int] = {}
    stack: list[Key] = []
    active: set[Key] = set()
    result: dict[Key, int] = {}

    def visit(node: Key) -> None:
        indices[node] = low[node] = len(indices)
        stack.append(node)
        active.add(node)
        for target in graph[node]:
            if target not in indices:
                visit(target)
                low[node] = min(low[node], low[target])
            elif target in active:
                low[node] = min(low[node], indices[target])
        if low[node] == indices[node]:
            while True:
                member = stack.pop()
                active.remove(member)
                result[member] = indices[node]
                if member == node:
                    break

    for node in graph:
        if node not in indices:
            visit(node)
    return result


def check_instance_termination(
    instances: Iterable[tuple[Premise, tuple[Premise, ...], Optional[Position]]], files: Sequence[str] = (),
    surface: bool = False,
) -> None:
    """Every premise edge within a trait SCC decreases its first argument.

    A finite proof tree follows: each recursive component strictly decreases
    a finite type term, and edges between components follow a finite DAG.
    Headers are shared by surface inference and KURS, before either searches. `files` names the file of each
    header, when it has one. With `surface` set, a message writes trait names as a message about source does
    (`types.Surface`).
    """
    headers = list(instances)
    graph: dict[Key, set[Key]] = {}
    for head, premises, _ in headers:
        graph.setdefault((head.trait,), set())
        for premise in premises:
            graph.setdefault((premise.trait,), set())
            graph[(head.trait,)].add((premise.trait,))
    scc = components(graph)
    for k, (head, premises, pos) in enumerate(headers):
        for premise in premises:
            if scc[(head.trait,)] == scc[(premise.trait,)]:
                if not head.args or not premise.args or not strict_subterm(premise.args[0], head.args[0]):
                    spell = Surface((), {}, (head.trait, premise.trait)).name if surface else str
                    error = KursError(f"recursive instance premise {spell(head.trait)} -> {spell(premise.trait)}: "
                                      "first argument must be a strict structural subterm of the head's "
                                      "first argument", pos)
                    raise located(error, files[k], pos) if files else error


def reaches(inst: Instance, tys: Sequence[Type], caller: Sequence[Param]) -> bool:
    """A trait call with the type arguments `tys`, in a function over the parameters `caller`, can select
    `inst`: its head unifies with them, each of the caller's parameters and each binder standing for any
    type, and no Copy parameter of `inst` meets a type declared linear (as for coherence)."""
    mine, theirs = instantiate(inst.params), instantiate(caller)
    heads = [binders_as_wildcards(subst(t, mine)) for t in inst.head]
    args = [binders_as_wildcards(subst(t, theirs)) for t in tys]
    return len(heads) == len(args) and all(unify(h, a, closed=True) for h, a in zip(heads, args)) and \
        not copy_meets_linear(inst.params, mine)


def unchanged_bindings(inst: Instance, tys: Sequence[Type], caller: Sequence[Param]) -> bool:
    """A trait call with the type arguments `tys`, in a function over the parameters `caller`, specializes
    `inst` at parameters that do not grow: matching its head binds each of them to a caller's parameter
    unchanged, to a part of one, or to a type independent of them. A parameter the match leaves unbound
    stands inside a caller's parameter, so a specialization binds it to a part of what that parameter is
    bound to. Binders are compared as they are written, not as wildcards: a parameter bound to a type
    under a binder is not unchanged."""
    mine, theirs = instantiate(inst.params), instantiate(caller)
    if len(inst.head) != len(tys) or \
            not all(unify(subst(h, mine), subst(t, theirs), closed=True) for h, t in zip(inst.head, tys)):
        return False
    for param in inst.params:
        if param.kind == BRAND:
            continue  # brands have no type constructors and cannot grow
        bound = zonk(mine[param.name])
        if not isinstance(prune(bound), Meta) and metas(bound):
            return False
    return True


def check_mono_termination(program: Program, files: Optional[Callable[[ModuleId], object]] = None) -> None:
    """Check every specialization request before starting the backend worklist.

    Each instance method is a node of its own. A trait call reaches the instances it can select
    (`reaches`), so a call on a concrete type reaches its own instance alone, and one on a parameter of
    its caller every instance. Indirect calls require no edge: their code was already requested at a
    statically named `fn` site.
    Lifted closures and foreach mappers are ordinary functions in this graph.
    A body over no type parameters (brands aside) stands outside it: it has one specialization, every
    request it makes is at closed types, so a cycle through it restarts from closed types each time, and
    the components it would join stay a DAG with it as one more source. Then whether another package's
    instance with no parameters calls back into a library does not decide whether the library's
    generic code passes.
    `files` names the file of a module, when the program was lowered from source: an error then names the
    file of the body that requests the specialization.
    """
    bodies: list[tuple[Key, Fun, tuple[Param, ...], Optional[ModuleId]]] = [
        ((fun.name,), fun, fun.params, fun.module) for fun in program.funs.values()]
    bodies.extend(((inst.trait, fun.name, str(n)), fun, inst.params + fun.params, fun.module or inst.module)
                  for instances in program.instances.values() for n, inst in enumerate(instances) for fun in inst.methods)
    graph: dict[Key, set[Key]] = {key: set() for key, _, _, _ in bodies}
    closed = {key for key, _, params, _ in bodies if all(p.kind == BRAND for p in params)}
    sites: list[tuple[Key, Key, tuple[Param, ...], Optional[ModuleId], Instr]] = []
    for key, fun, params, module in bodies:
        for block in fun.blocks:
            for instr in block.instrs:
                targets: list[Key]
                if instr.op in (Op.CALL, Op.FN):
                    targets = [(instr.args[0].text,)]
                elif instr.op is Op.TRAIT_CALL:
                    targets = [(instr.args[0].text, instr.args[1].text, str(n))
                               for n, inst in enumerate(program.instances.get(instr.args[0].text, ()))
                               if reaches(inst, instr.tys[:len(program.traits[instr.args[0].text].params)], params)]
                elif instr.op is Op.FOREACH:
                    targets = [(instr.args[1].text,)]
                else:
                    continue
                for target in targets:
                    if target in graph and key not in closed and target not in closed:
                        graph[key].add(target)
                        sites.append((key, target, params, module, instr))
    scc = components(graph)
    for caller, callee, params, module, instr in sites:
        if scc[caller] != scc[callee]:
            continue
        try:
            check_site(program, caller, callee, params, instr, surface=files is not None)
        except KursError as error:
            raise located(error, files(module), None) if files and module else error


def check_site(program: Program, caller: Key, callee: Key, params: tuple[Param, ...], instr: Instr,
               surface: bool = False) -> None:
    """A specialization request within a recursive component does not grow its parameters. `surface`: the
    program was lowered from source, so a message writes names and types as source does."""
    scope = {p.name for p in params if p.kind != BRAND}  # brands have no type constructors and cannot grow
    def spell(ty: Type) -> str:
        return Surface((ty,), {}).show(ty) if surface else show(ty)
    if surface:
        context = f"recursive specialization {source_node(program, caller)} -> {source_node(program, callee)}"
    else:
        context = f"recursive specialization {'::'.join(caller)} -> {'::'.join(callee)}"
    # A trait call specializes the instance it selects, at the parameters matching its head binds:
    # those, rather than the trait's arguments, must not grow.
    trait_args = 0
    if instr.op is Op.TRAIT_CALL:
        trait_args = len(program.traits[instr.args[0].text].params)
        inst = program.instances[instr.args[0].text][int(callee[2])]
        if not unchanged_bindings(inst, instr.tys[:trait_args], params):
            trait_args = 0
    for ty in instr.tys[trait_args:]:
        if isinstance(ty, Named) and not ty.args and ty.name in scope:
            continue
        if free_names(ty) & scope:
            raise KursError(f"{context}: {spell(ty)} must be an unchanged parameter or independent of "
                            "the caller's parameters", instr.pos)
    # A nominal component need not be a subterm of its source: unfolding
    # Node[T] may yield Node[(tuple T T)]. Without a separate structural
    # descent proof, only parameter-independent traversal is safe in a cycle.
    if isinstance(instr.ty, Foreach) and instr.op is Op.FOREACH:
        if free_names(instr.ty.source) & scope:
            raise KursError(f"{context}: recursive foreach requires a parameter-independent source",
                            instr.pos)


def source_node(program: Program, key: Key) -> str:
    """How a message names a node of the specialization graph: a function by its path without its package
    and without what the compiler added after `#` (`f`, `Wrap!::go`), an instance method as a source call
    names it, at the type its instance is for (`Visit::visit at Wrap[T]`). KURS does not mark a trait's
    outputs, so the rest of the head is left out."""
    def function(name: str) -> str:
        path = name.split("#", 1)[0]
        return path.split("::", 1)[1] if "::" in path else path
    if len(key) == 1:
        return function(key[0])
    trait, method, n = key
    head = program.instances[trait][int(n)].head
    spelling = Surface(head[:1], {}, (trait,))
    at = f" at {spelling.show(head[0])}" if head else ""
    return f"{spelling.name(trait)}::{function(method).rsplit('::', 1)[-1]}{at}"
