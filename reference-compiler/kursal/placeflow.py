"""Infer block place contracts after surface expressions have been lowered.

This pass follows the finished control-flow graph. It is separate from the
syntax-directed translation rules in lower.py and reuses the core checker's
path typing and place-state helpers to compute candidate block contracts.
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
from .check import Checker, CheckError, Places, ancestor_in, overlap, prefix, root_of, strict_ancestor_in
from .types import free_brands
from .sexpr import KursError, Position


class OwnershipError(KursError):
    """A source ownership diagnostic, not a core assertion failure."""


def place_name(path: str) -> str:
    """How a message names the place `path`: its variable and fields, or a temporary expression result."""
    root, dot, fields = path.removeprefix("&").partition(".")
    return ("temporary expression result" if root.startswith("#tmp") else root.split("#", 1)[0]) + dot + fields


def function_name(name: str) -> str:
    """How a message names the function `name`: a closure or foreach body lifted out of a function by that
    function's name."""
    return name[:min((name.index(mark) for mark in ("#closure", "#foreach") if mark in name), default=len(name))]


class PlaceFlow(Checker):
    """Computes each block's declared place state (`empty`, `known`, `opened`) in one pass over the
    blocks in reverse postorder, tracking the place effects of instructions. A block's state is the
    merge of what its forward edges bring: it assumes empty whatever any of them leaves empty, and
    retains known variants and opened views only where they agree after brand renaming. This
    intersection is only a candidate: dropping an incoming view does not close it, and exact edge
    checking will reject that predecessor unless lowering explicitly closes it first.

    A loop's head is entered first by its forward edges, and its state is what they bring: a back
    edge does not change it, but must bring that state again, which the core checks and `diagnose`
    reports."""

    def plan(self, fun: C.Fun, instance: Optional[C.Instance] = None, *, diagnose: bool = False,
             sites: Mapping[str, str] = MappingProxyType({})) -> None:
        """Compute each block's place contract; with `diagnose`, report what the source gets wrong, with
        `sites` saying where in the source paths meet, by a block's label."""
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
        order = self.reverse_postorder(fun, blocks)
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
                    if instr.op == "store":
                        self.origins.setdefault(instr.args[0], instr.pos)
            self.diagnose_back_edges(fun, back_edges, sites)
            self.diagnose_places(fun, set(header), sites)

    @staticmethod
    def reverse_postorder(fun: C.Fun, blocks: dict[str, C.Block]) -> list[C.Block]:
        """The blocks the entry reaches, in reverse postorder of a depth-first walk that takes each block's
        edges in order."""
        post: list[C.Block] = []
        seen = {fun.blocks[0].label}
        stack = [(fun.blocks[0], iter(PlaceFlow.edges(fun.blocks[0])))]
        while stack:
            block, edges = stack[-1]
            for edge, _known in edges:
                if edge.target not in seen:
                    seen.add(edge.target)
                    target = blocks[edge.target]
                    stack.append((target, iter(PlaceFlow.edges(target))))
                    break
            else:
                stack.pop()
                post.append(block)
        return post[::-1]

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
        root = path.removeprefix("&").partition(".")[0]
        if root.startswith("#tmp"):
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
                if i.op == "load" or i.op == "destruct" and i.args[0].startswith("&"):
                    path = i.args[0]
                    if diagnose and not self.places.full(path):
                        self.ownership_error(path, "value '{name}' has been moved or is only partially available", i.pos)
                    if diagnose:
                        self.variant_known(path, i.pos)
                    if not self.copy_type(self.path_type(path)):
                        if diagnose and root_of(path) in self.shared_roots:
                            self.ownership_error(path, "'{name}' is lent shared (&) and cannot be moved out of", i.pos)
                        self.places.empty.add(path)
                        self.places.forget(path)
                elif i.op == "store":
                    path = i.args[0]
                    if diagnose:
                        self.variant_known(path, i.pos)
                    if diagnose and not self.no_linear(path, self.storage_type(path)):
                        self.ownership_error(path, "cannot overwrite live linear value '{name}'", i.pos)
                    self.places.empty = {z for z in self.places.empty if not prefix(path, z)}
                    self.places.forget(path)
                elif i.op == "variant_tag" and i.args[0].startswith("&"):
                    path = i.args[0]
                    if diagnose and not self.places.full(path):
                        self.ownership_error(path, "enum value '{name}' has been moved or is only partially "
                                             "available; its tag is unavailable", i.pos)
                    if diagnose:
                        self.variant_known(path, i.pos)
                elif i.op in ("call", "trait_call"):
                    lent = [arg for arg in i.args if arg.startswith("&") and not arg.startswith("&*")]
                    reads = self.shared_reads(i)
                    whole = [arg for arg in lent if arg not in reads]
                    if diagnose:
                        for arg in lent:
                            if not self.places.full(arg):
                                self.ownership_error(arg, "value '{name}' has been moved and cannot be lent", i.pos)
                            self.variant_known(arg, i.pos)
                        self.lent_apart(whole, i.pos)
                        for arg in whole:
                            for read in reads:
                                if overlap(arg, read):
                                    self.ownership_error(read, "'{name}' overlaps another place the same call lends",
                                                         i.pos)
                    for arg in whole:
                        self.places.forget(arg)
                elif i.op == "open" and i.args[0].startswith("&"):
                    self.places.opened[i.args[0]] = i.binders
                elif i.op == "pack" and i.args[0].startswith("&"):
                    self.places.forget(i.args[0], keep_own_view=False)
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

    def shared_reads(self, i: C.Instr) -> set[str]:
        """The paths a call lends shared at a Copy type: read, not given back, so they may overlap each
        other (`Checker.lend`)."""
        fixed = 2 if i.op == "trait_call" else 1
        try:
            if i.op == "trait_call":
                trait = self.program.traits[i.args[0]]
                shared = next(m.shared for m in trait.methods if m.name == i.args[1])
            elif i.args[0].startswith("%"):
                return set()           # a function value: its lends are checked in core checking
            else:
                fun = self.program.funs.get(i.args[0])
                shared = fun.shared if fun is not None else frozenset()
            return {arg for k, arg in enumerate(i.args[fixed:]) if k in shared and arg.startswith("&")
                    and not arg.startswith("&*") and self.copy_type(self.path_type(arg))}
        except (CheckError, KeyError, StopIteration):
            return set()

    def lent_apart(self, paths: list[str], pos: Optional[Position]) -> None:
        """The places one call lends are apart: none overlaps another, and beside whole locals a call lends
        at most two parts of places, which part at a field of a struct or tuple reached through structs
        and tuples only."""
        for k, path in enumerate(paths):
            for other in paths[k + 1:]:
                if overlap(path, other):
                    self.ownership_error(other, "'{name}' overlaps another place the same call lends", pos)
        nested = [path for path in paths if "." in path]
        if len(nested) > 2:
            self.ownership_error(nested[2], "a call lends at most two parts of places; '{name}' is a third", pos)
        if len(nested) == 2:
            try:
                apart = self.product_branches(nested)
            except CheckError:
                return
            if not apart:
                self.ownership_error(nested[0], "'{name}' and another part of a place are lent by one call, but "
                                     "they do not part at a struct or tuple field reached through no enum", pos)

    @staticmethod
    def edges(block: C.Block) -> list[tuple[C.Edge, Optional[tuple[str, str]]]]:
        t = block.term
        if isinstance(t, C.Jmp):
            return [(t.edge, None)]
        if isinstance(t, C.Jnz):
            return [(t.then, None), (t.other, None)]
        if isinstance(t, C.Switch):
            place = t.scrutinee.startswith("&")
            return [(a.edge, (t.scrutinee, a.variant) if place else None) for a in t.arms]
        return []

