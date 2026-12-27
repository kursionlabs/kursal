"""Infer block place contracts after surface expressions have been lowered.

This pass follows the finished control-flow graph. It is separate from the
syntax-directed translation rules in lower.py and reads places by the rules the
core checker reads them by (`places.PlaceRules`) to compute candidate block
contracts. It checks no declaration: lowering forms declarations and functions
through its own checker.
Planning assumes the graph structure supplied by lowering; it does not validate
instructions or prove the contracts. With diagnose=True, a subsequent replay of
finalized headers reports named-place ownership errors. This does not check SSA
accounting or all contract obligations. Callers must still run check_program on
the lowered program before passing it and the resulting checker to emit_c.
"""

from collections.abc import Mapping
from types import MappingProxyType
from typing import Never, Optional

from . import core as C
from .core import Value, Place, RawTarget, operand_texts, is_lend
from .places import CheckError, PlaceRules, Places
from .core import ancestor_in, overlap, prefix, root_of, strict_ancestor_in
from .types import Types, free_brands
from .sexpr import KursError, Position


class OwnershipError(KursError):
    """A source ownership diagnostic, not a core assertion failure."""


def place_name(path: str) -> str:
    """How a message names the place `path`: its variable and fields; for a temporary, the local it was read
    from, or else "temporary expression result". A lent closure's slot for a part of a variable is named
    with `:` between the variable and the fields (`infer.Capture.local`)."""
    root, dot, fields = path.removeprefix("&").partition(".")
    name = root.split("#", 1)[0].replace(":", ".")
    return (name or "temporary expression result" if is_temporary(root) else name) + dot + fields


def is_temporary(root: str) -> bool:
    """`root` names a temporary (`lower.FnLower.temporary`): `#tmp3`, or `b#tmp3` for one read from `b`."""
    return root.partition("#")[2].startswith("tmp")


def function_name(name: str) -> str:
    """How a message names the function `name`: a closure or foreach body lifted out of a function, or a
    specialization of one to its lent closures (`f#s0m1`), by that function's name. Only the compiler writes
    `#` in a name."""
    return name.split("#", 1)[0]


class PlaceFlow(PlaceRules):
    """Computes each block's declared place state (`empty`, `known`, `opened`) in one pass over the
    blocks in reverse postorder, tracking the place effects of instructions. A block's state is the
    merge of what its forward edges bring: it assumes empty whatever any of them leaves empty, and
    retains known variants and opened views only where they agree after brand renaming. This
    intersection is only a candidate: dropping an incoming view does not close it, and exact edge
    checking will reject that predecessor unless lowering explicitly closes it first.

    A loop's head is entered first by its forward edges, and its state is what they bring: a back
    edge does not change it, but must bring that state again, which the core checks and `diagnose`
    reports."""

    def __init__(self, program: C.Program) -> None:
        super().__init__(Types(program))
        self.program = program
        self.callees: Mapping[str, frozenset[int]] = MappingProxyType({})

    def plan(self, fun: C.Fun, instance: Optional[C.Instance] = None, *, diagnose: bool = False,
             sites: Mapping[str, str] = MappingProxyType({}),
             callees: Mapping[str, frozenset[int]] = MappingProxyType({})) -> None:
        """Compute each block's place contract; with `diagnose`, report what the source gets wrong, with
        `sites` saying where in the source paths meet, by a block's label, and `callees` the parameters each
        function value called lends shared, by its value."""
        self.callees = callees
        params = (instance.params if instance else ()) + fun.params
        self.fun, self.params, self.where = fun, params, fun.name
        self.shared_roots = {fun.blocks[0].params[i][0] for i in fun.shared}
        self.kinds = {p.name: p.kind for p in params}
        self.module = fun.module
        self.roots = dict(fun.locals)
        entry = fun.blocks[0]
        for name, ty in entry.params:
            if name.startswith("&"):
                self.roots[name] = ty
        blocks = {b.label: b for b in fun.blocks}
        header: dict[str, Places] = {}
        global_brands = {p.name for p in params if p.kind == C.BRAND} | {"static"}
        # The locals whose types mention brands other than the global ones, with those brands; and
        # whether each is Copy, once asked.
        branded = [(root, brands, ty) for root, ty in fun.locals if not (brands := free_brands(ty)) <= global_brands]
        copy: dict[str, bool] = {}

        def copy_local(root: str, ty: C.Type) -> bool:
            if root not in copy:
                copy[root] = self.copy_type(ty)
            return copy[root]

        self.places = Places()
        # In reverse postorder every block but the entry comes after one of its predecessors, and
        # after all of them but those that close a loop through it: by the time a block runs, every
        # forward edge into it has brought its state.
        order = C.reverse_postorder(fun.blocks[0], lambda block: [blocks[edge.target] for edge, _ in PlaceFlow.edges(block)])
        rank = {block.label: i for i, block in enumerate(order)}
        header[entry.label] = Places(empty={n for n, _ in fun.locals})
        back_edges: list[tuple[str, str, Optional[tuple[str, str]]]] = []
        for at, block in enumerate(order):
            self.places = places = header[block.label].copy()
            self.simulate(block)
            for edge, arm_known in self.edges(block):
                target = blocks[edge.target]
                if rank[target.label] <= at:
                    back_edges.append((block.label, target.label, arm_known))
                    continue
                out = places.copy()
                if arm_known:
                    out.known[arm_known[0]] = arm_known[1]
                rename = {t.label: b for b, t in zip(target.brands, edge.tys) if isinstance(t, C.Skolem)}
                available = global_brands | set(target.brands)
                kept = global_brands | {b for b, t in zip(target.brands, edge.tys)
                                        if isinstance(t, C.Skolem) and t.label == b}
                # Existing edge entailment permits forgetting Copy contents.
                # A dead local brand need not survive in an unreadable slot.
                forgotten = {root for root, brands, ty in branded if not brands <= kept and copy_local(root, ty)}
                if forgotten:
                    forgotten -= {root_of(p) for p in out.opened}
                    out.forget_roots(forgotten)
                opened = {p: tuple(rename.get(b, b) for b in brands) for p, brands in out.opened.items()}
                out.keep_opened({p: brands for p, brands in opened.items() if set(brands) <= available})
                self.arrive(header, target, out)
        for block in fun.blocks:
            state = header.get(block.label)
            if state is not None and block is not entry:
                block.empty = tuple(sorted(state.empty))
                block.known = tuple(sorted(state.known.items()))
                block.opened = tuple(sorted(state.opened.items()))

        if diagnose:
            # Where each place is first stored, for a message about a temporary.
            self.origins: dict[str, Optional[Position]] = {}
            for block in fun.blocks:
                for instr in block.instrs:
                    if instr.op is C.Op.STORE:
                        self.origins.setdefault(instr.args[0].text, instr.pos)
            self.diagnose_back_edges(fun, back_edges, sites)
            self.diagnose_places(fun, set(header), sites)

    def arrive(self, header: dict[str, Places], block: C.Block, incoming: Places) -> None:
        """Merges `incoming` into `block`'s header."""
        state = header.get(block.label)
        if state is None:
            header[block.label] = incoming
            return
        merged = Places(state.empty | incoming.empty,
                        {p: v for p, v in state.known.items() if incoming.known.get(p) == v},
                        dict(state.opened))
        merged.keep_opened({p: b for p, b in state.opened.items() if incoming.opened.get(p) == b})
        self.abstract_variants(merged, state, incoming)
        header[block.label] = merged

    def ownership_error(self, path: str, message: str, pos: Optional[Position]) -> Never:
        root = root_of(path.removeprefix("&"))
        if is_temporary(root):
            pos = self.origins.get("&" + root) or self.fun.pos or pos
        raise OwnershipError(f"{function_name(self.fun.name)}: {message.format(name=place_name(path))}", pos)

    def diagnose_back_edges(self, fun: C.Fun, back_edges: list[tuple[str, str, Optional[tuple[str, str]]]],
                            sites: Mapping[str, str]) -> None:
        """Report a back edge that does not bring its loop's head the state the loop started in, before
        the errors that follow from it (a linear value reaching a return, among them): it consumed a
        linear value the head holds, assigned an enum whose variant the head knows, or closed a view
        the head has open."""
        blocks = {b.label: b for b in fun.blocks}
        for source, target, arm_known in back_edges:
            block, head = blocks[source], blocks[target]
            loop = sites.get(f"{target} loop", "a loop")
            self.places = (Places(empty={n for n, _ in fun.locals}) if block is fun.blocks[0]
                           else Places(set(block.empty), dict(block.known), dict(block.opened)))
            self.simulate(block, diagnose=True)
            if arm_known:
                self.places.known[arm_known[0]] = arm_known[1]
            places = self.places
            for path, variant in head.known:
                if places.known.get(path) != variant:
                    self.ownership_error(path, f"'{{name}}' is assigned in {loop}, so its variant is not known when "
                                               "the loop repeats; match it again inside the loop", block.term.pos)
            for path, brands in head.opened:
                if places.opened.get(path) != brands:
                    self.ownership_error(path, f"the view of '{{name}}' open where {loop} starts is not open when it "
                                               "repeats", block.term.pos)
            # Whether a path's type holds a linear value, asked of a state where every path is full.
            self.places = Places()
            for path in sorted(places.empty):
                if ancestor_in(set(head.empty), path):
                    continue
                try:
                    if not self.no_linear(path, self.storage_type(path)):
                        self.ownership_error(path, f"linear value '{{name}}' is consumed in {loop} and not given a new "
                                                   "value before it repeats", block.term.pos)
                except CheckError:
                    pass

    def diagnose_places(self, fun: C.Fun, reachable: set[str], sites: Mapping[str, str]) -> None:
        """Replay finalized headers for source diagnostics, without checking SSA.

        Reuse path/state helpers, but do not invoke the core instruction, edge, or
        function validators. Core checking remains required.
        """
        blocks = {b.label: b for b in fun.blocks}
        parameters = {name for name, _ in fun.blocks[0].params if name.startswith("&")}
        for block in fun.blocks:
            if block.label not in reachable:
                continue
            self.places = (Places(empty={n for n, _ in fun.locals}) if block is fun.blocks[0]
                           else Places(set(block.empty), dict(block.known), dict(block.opened)))
            self.simulate(block, diagnose=True)
            if isinstance(block.term, C.Ret):
                for root, ty in self.roots.items():
                    try:
                        if root in parameters:
                            if not self.places.full(root):
                                self.ownership_error(root, "lent value '{name}' must be restored before return", block.term.pos)
                        elif not self.no_linear(root, ty):
                            self.ownership_error(root, "linear value '{name}' is not consumed before return", block.term.pos)
                    except CheckError:
                        pass  # A malformed path/view is still a core assertion.
            for edge, known in self.edges(block):
                saved = self.places
                self.places = saved.copy()
                if known:
                    self.places.known[known[0]] = known[1]
                try:
                    for path in blocks[edge.target].empty:
                        try:
                            if not self.no_linear(path, self.storage_type(path)):
                                site = sites.get(edge.target, "on some paths")
                                self.ownership_error(path, f"linear value '{{name}}' remains live {site}", block.term.pos)
                        except CheckError:
                            pass
                finally:
                    self.places = saved

    def abstract_variants(self, merged: Places, left: Places, right: Places) -> None:
        """Forget a lost variant's payload only if both states can discard it.

        Keep live linear contents and opened views for the core to diagnose;
        intersecting knowledge must never silently consume or close them.
        """
        lost = (left.known.keys() | right.known.keys()) - merged.known.keys()
        saved = self.places
        try:
            for path in sorted(lost):
                if not any(prefix(path, p) and path != p for p in merged.empty):
                    continue
                if any(prefix(path, p) for state in (left, right) for p in state.opened):
                    continue
                discardable = True
                for state in (left, right):
                    self.places = state
                    try:
                        discardable = discardable and self.no_linear(path, self.storage_type(path))
                    except CheckError:
                        discardable = False
                if discardable:
                    merged.empty = {p for p in merged.empty if not prefix(path, p)} | {path}
                    merged.forget(path)
            merged.empty = {p for p in merged.empty if not strict_ancestor_in(merged.empty, p)}
        finally:
            self.places = saved

    def simulate(self, block: C.Block, *, diagnose: bool = False) -> None:
        """Track moves, stores, lends and package views without checking SSA values.

        A load needs its path's type to decide whether it moves linear contents.
        If that query raises CheckError, leave the place state unchanged and
        continue planning. Unknown roots, unrefined enum projections and invalid
        opened views are diagnosed by the subsequent core checker. It checks
        every instruction and requires each edge to satisfy its target contract.
        """
        for i in block.instrs:
            try:
                if i.op is C.Op.LOAD or i.op is C.Op.DESTRUCT and is_lend(i.args[0]):
                    path = i.args[0]
                    if diagnose and not self.places.full(path.text):
                        self.ownership_error(path.text, "value '{name}' has been moved or is only partially available", i.pos)
                    if diagnose:
                        self.variant_known(path.text, i.pos)
                    if not self.copy_type(self.path_type(path.text)):
                        if diagnose and root_of(path.text) in self.shared_roots:
                            self.ownership_error(path.text, "'{name}' is lent shared (&) and cannot be moved out of", i.pos)
                        self.places.empty.add(path.text)
                        self.places.forget(path.text)
                elif i.op is C.Op.STORE:
                    path = i.args[0]
                    if diagnose:
                        self.variant_known(path.text, i.pos)
                    if diagnose and not self.no_linear(path.text, self.storage_type(path.text)):
                        self.ownership_error(path.text, "cannot overwrite live linear value '{name}'", i.pos)
                    self.places.empty = {z for z in self.places.empty if not prefix(path.text, z)}
                    self.places.forget(path.text)
                elif i.op is C.Op.VARIANT_TAG and is_lend(i.args[0]):
                    path = i.args[0]
                    if diagnose and not self.places.full(path.text):
                        self.ownership_error(path.text, "enum value '{name}' has been moved or is only partially "
                                             "available; its tag is unavailable", i.pos)
                    if diagnose:
                        self.variant_known(path.text, i.pos)
                elif i.op in (C.Op.CALL, C.Op.TRAIT_CALL):
                    lent = [arg for arg in i.args if isinstance(arg, Place)]
                    # By position: `f(@t, &t)` lends `t` both ways, and only the `&` one is a read.
                    read_at = self.shared_reads(i)
                    reads = {i.args[k].text for k in read_at}
                    whole = [arg for k, arg in enumerate(i.args) if isinstance(arg, Place) and k not in read_at]
                    if diagnose:
                        for arg in lent:
                            if not self.places.full(arg.text):
                                self.ownership_error(arg.text, "value '{name}' has been moved and cannot be lent", i.pos)
                            self.variant_known(arg.text, i.pos)
                        self.lent_apart(list(operand_texts(whole)), i.pos)
                        for arg in whole:
                            for read in reads:
                                if overlap(arg.text, read):
                                    self.ownership_error(read, "'{name}' overlaps another place the same call lends",
                                                         i.pos)
                    for arg in whole:
                        self.places.forget(arg.text)
                elif i.op is C.Op.OPEN and is_lend(i.args[0]):
                    self.places.opened[i.args[0].text] = i.binders
                elif i.op is C.Op.PACK and is_lend(i.args[0]):
                    self.places.forget(i.args[0].text, keep_own_view=False)
            except CheckError:
                pass  # Defer the failed load-path query to core checking.

    def variant_known(self, path: str, pos: Optional[Position]) -> None:
        """A path through an enum's payload, such as a binder of `match &e`, is used only where the enum is
        known to hold that variant: not after a store into the enum or one of its ancestors."""
        try:
            self.storage_type(path)
        except CheckError as error:
            if str(error).endswith(": known"):
                self.ownership_error(path, "'{name}' is used after its enum was assigned; match it again", pos)

    def shared_reads(self, i: C.Instr) -> set[int]:
        """The positions in `i.args` of the places a call lends shared at a Copy type: read, not given back,
        so they may overlap each other (`Checker.lend`), but not a place lent otherwise."""
        fixed = 2 if i.op is C.Op.TRAIT_CALL else 1
        try:
            if i.op is C.Op.TRAIT_CALL:
                trait = self.program.traits[i.args[0].text]
                shared = next(m.shared for m in trait.methods if m.name == i.args[1].text)
            elif isinstance(i.args[0], Value):
                shared = self.callees.get(i.args[0].text, frozenset())   # as its type says
            else:
                fun = self.program.funs.get(i.args[0].text)
                shared = fun.shared if fun is not None else frozenset()
            return {fixed + k for k, arg in enumerate(i.args[fixed:]) if k in shared and is_lend(arg)
                    and not isinstance(arg, RawTarget) and self.copy_type(self.path_type(arg.text))}
        except (CheckError, KeyError, StopIteration):
            return set()

    def lent_apart(self, paths: list[str], pos: Optional[Position]) -> None:
        """The places one call lends are apart: none overlaps another."""
        for k, path in enumerate(paths):
            for other in paths[k + 1:]:
                if overlap(path, other):
                    self.ownership_error(other, "'{name}' overlaps another place the same call lends", pos)

    @staticmethod
    def edges(block: C.Block) -> list[tuple[C.Edge, Optional[tuple[str, str]]]]:
        t = block.term
        if isinstance(t, C.Jmp):
            return [(t.edge, None)]
        if isinstance(t, C.Jnz):
            return [(t.then, None), (t.other, None)]
        if isinstance(t, C.Switch):
            place = is_lend(t.scrutinee)
            return [(a.edge, (t.scrutinee.text, a.variant) if place else None) for a in t.arms]
        return []

