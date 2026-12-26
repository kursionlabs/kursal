"""What the C backend leaves out of one function, decided from its checked KURS before any C is written.

The canonical translation gives every SSA value a C variable, every place a C object, and every edge
a parallel assignment through scratch variables. `plan` finds where less does the same:

- Live values. A value is live when the C reads it: an instruction that is kept reads it, a terminator
  tests or returns it, or an edge passes it to a live parameter of its target. A block parameter is live
  when its own block reads it. A backward scan seeds liveness, and newly live values propagate through
  their definitions and incoming edges. A pure instruction (`PURE`)
  whose results are all dead is left out; a store's unit result and a call's result that are dead are
  not assigned. A dead parameter is assigned by no edge.
- Copies. A `copy` reads its source's C variable instead of having one of its own, and so does a `pack`
  or an `open` of a value whose C type is its source's (`renames`: an `exists` is its body in the C, and
  every brand is erased, so the two hold the same bits). Within a block every C variable is assigned
  once before it is read, and a block's parameters only on the edges into it, so the source holds the
  value wherever the copy is read.
- Forwarded places. A local place named by exactly two instructions of the whole function, a store of
  the whole place followed in the same block by a load of the whole place, holds the stored value from
  one to the other and is read nowhere else: the load reads the stored value's C variable, the store
  writes nothing, and the place has no C object. Lowering makes such a place for every operand that
  waits while the next one is evaluated.
- Return joins. A block with no instructions that returns one of its parameters, or jumps to another
  return join passing its parameters on, is a return join (`return_index`): an edge into it returns the
  value it passes at that position.
- Tail calls. A call, the last instruction of its block, whose result the block returns, directly or
  through return joins (`tail_call`). cgen.py decides whether its C can be a tail call.
- Residences. A value loaded from a place, a component taken apart from one, and a value a lend
  adapter hands back are read where they lie, in the place, while nothing writes it (`residences`).
  A lend adapter whose borrowed values lie in places lends those places to its callee itself; a store
  of a value back where it lies writes nothing, and a construction stored at once into a place writes
  only the components that are not already there.
- Shared variables. A value read by one edge alone is assigned to the target parameter's variable, and
  a payload parameter that one arm alone enters reads the payload where the scrutinee lies (`share`).
- Forwarded parameters. A block parameter whose incoming edges forward the same parameter reads
  that parameter's C variable; at a loop's head, when its back edges bring back its own value.
  Only edges into the original parameter's block, and a self tail call when it is an entry
  parameter, write it.
- Homes. A local place that only holds what was moved out of one place path shares that path's
  storage (`homes`): cgen.py rewrites the function's paths under it and plans the function again.

The plan only reads the program; the KURS the checker accepted is what cgen.py translates."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Optional

from .core import Op, ArithOp, AtomicOp, BitCountOp, BitsOp, EqualityOp, FloatOp, Operation, OrderOp, Block, Edge, Fun, Instr, Jmp, Jnz, Never, Ret, Switch, Terminator, Type, overlap, prefix, reverse_postorder, root_of
from .core import Global, Value, Place, operand_texts, is_lend, value_read

# Instructions whose C writes only their results: left out when every result is dead.
PURE: frozenset[Operation] = frozenset[Operation]({
    Op.CONST, Op.COPY, Op.CONSTRUCT, Op.CONSTRUCT_VARIANT, Op.DESTRUCT, Op.VARIANT_TAG, Op.LOAD, Op.INT_CAST,
    Op.FLOAT_CAST, Op.TO_PTR, Op.PACK, Op.OPEN, Op.STATIC_BRAND, Op.OBLIGATION, Op.OWNERSHIP, Op.FRESH, Op.PTR_OFFSET,
    ArithOp.ADD, ArithOp.SUB, ArithOp.MUL}) | frozenset(BitsOp) | frozenset(EqualityOp) | frozenset(OrderOp) \
    | frozenset(BitCountOp) | frozenset(FloatOp)
# Instructions whose dead result the C does not assign: unit results of stores, and call results.
UNASSIGNED: frozenset[Operation] = frozenset({Op.STORE, Op.PTR_STORE, Op.PTR_STORE_VOLATILE, AtomicOp.STORE, AtomicOp.FENCE,
                                              Op.CALL, Op.TRAIT_CALL})


@dataclass(frozen=True)
class Adapter:
    """A lend adapter, which lowering makes for a lend of a value: it stores its parameters at
    `borrowed` (in the order it hands them back) into places of its own, lends those to one call, and
    returns them reloaded beside the call's result in a tuple, or never returns (`returns` false)."""
    borrowed: tuple[int, ...]
    returns: bool


def instr_reads(instr: Instr) -> list[str]:
    return [v for v in map(value_read, instr.args) if v is not None]


def term_reads(term: Terminator) -> list[str]:
    """What a terminator reads besides its edges' arguments."""
    if isinstance(term, Ret):
        return [term.value.text]
    if isinstance(term, Jnz):
        return [term.cond.text]
    if isinstance(term, Switch) and not is_lend(term.scrutinee):
        return [term.scrutinee.text]
    return []


def term_edges(term: Terminator) -> list[tuple[Edge, int]]:
    """Each edge of a terminator, with the number of target parameters before its arguments: a switch
    on a value passes the variant's payload first."""
    if isinstance(term, Jmp):
        return [(term.edge, 0)]
    if isinstance(term, Jnz):
        return [(term.then, 0), (term.other, 0)]
    if isinstance(term, Switch):
        payload = 0 if is_lend(term.scrutinee) else 1
        return [(arm.edge, payload) for arm in term.arms]
    return []


def is_place(arg: str) -> bool:
    return arg.startswith("&") and not arg.startswith("&*")


class Plan:
    def __init__(self, fun: Fun, components: Optional[dict[tuple[str, int], tuple[str, ...]]] = None,
                 adapters: Optional[dict[str, Adapter]] = None,
                 shapes: Optional[dict[tuple[str, int], Type]] = None,
                 renames: frozenset[tuple[str, int]] = frozenset()) -> None:
        """`components`: for each (block, index) of a `destruct` or `construct` of a struct or tuple, the
        labels of its components in a place path, and in `shapes` its type with brands erased; `adapters`: the lend adapters the function calls;
        `renames`: the (block, index) of each `pack` and `open` of a value whose C type is its result's."""
        self.fun = fun
        self.renames = renames
        self.blocks = {b.label: b for b in fun.blocks}
        self.has_alloca = any(instr.op is Op.ALLOCA for block in fun.blocks for instr in block.instrs)
        self.forwarded = self.forwarded_places()
        # (block, value) -> the value whose C variable a copy, or a load of a forwarded place, reads
        self.copied = self.copy_sources()
        self.return_index: dict[str, int] = {}
        for block in fun.blocks[1:]:
            index = self.returned(block.label, set())
            if index is not None:
                self.return_index[block.label] = index
        # The blocks the C has: every edge into a return join returns instead.
        self.emitted = [b for b in fun.blocks if b.label not in self.return_index]
        self.outgoing = {block.label: term_edges(block.term) for block in self.emitted}
        preds: dict[str, list[tuple[Block, Edge, int]]] = {}
        for block in self.emitted:
            for edge, skip in self.outgoing[block.label]:
                preds.setdefault(edge.target, []).append((block, edge, skip))
        self.live = self.liveness(preds)
        self.param_origins = self.forwarded_params(preds)
        self.shared_params = self.param_origins.keys() | self.param_origins.values()
        # (block, value) -> the place path it is read from
        self.resident: dict[tuple[str, str], str] = {}
        # (block, index) of a lend adapter's call -> the paths it lends its callee, in the order handed back
        self.in_place: dict[tuple[str, int], tuple[str, ...]] = {}
        # (block, index) of each store that writes nothing, and of each construction its store writes in place
        self.unwritten: set[tuple[str, int]] = set()
        self.fused: set[tuple[str, int]] = set()
        for block in self.emitted:
            self.residences(block, components or {}, adapters or {}, shapes or {})
        # (block, value) -> (block, parameter) whose C variable the value is assigned to (`share`)
        self.shared: dict[tuple[str, str], tuple[str, str]] = {}
        # (block, payload parameter) -> (block, scrutinee, variant) whose payload the parameter reads (`share`)
        self.arrived: dict[tuple[str, str], tuple[str, str, str]] = {}
        self.share(preds)
        # (block, parameter) -> {component index: the place path the component is written to} (`home_params`)
        self.homed: dict[tuple[str, str], dict[int, str]] = {}
        # (block, value) of each construction or call shared into a homed parameter: it writes the homed
        # components itself, and the edge does not
        self.made_home: set[tuple[str, str]] = set()
        self.home_params(preds, components or {})
        self.variables = self.c_variables()

    def is_live(self, label: str, name: str) -> bool:
        return (label, name) in self.live

    # ------------------------------------------------------------- forwarding --

    def forwarded_places(self) -> set[str]:
        """The local places a store and a load alone name, the load later in the store's block."""
        named: dict[str, list[tuple[int, int, Optional[Instr], str]]] = {}
        for b, block in enumerate(self.fun.blocks):
            for i, instr in enumerate(block.instrs):
                for arg in instr.args:
                    if isinstance(arg, Place):
                        named.setdefault(root_of(arg.text), []).append((b, i, instr, arg.text))
            term = block.term
            if isinstance(term, Switch) and is_lend(term.scrutinee):
                named.setdefault(root_of(term.scrutinee.text), []).append((b, len(block.instrs), None, term.scrutinee.text))
        out: set[str] = set()
        for name, _ in self.fun.locals:
            uses = named.get(name, [])
            if len(uses) != 2:
                continue
            (b1, i1, first, path1), (b2, i2, second, path2) = uses
            if (first is not None and second is not None and first.op is Op.STORE and second.op is Op.LOAD
                    and path1 == name and path2 == name and b1 == b2 and i1 < i2):
                out.add(name)
        return out

    def is_forwarded_load(self, instr: Instr) -> bool:
        return instr.op is Op.LOAD and instr.args[0].text in self.forwarded

    def is_copy(self, label: str, i: int, instr: Instr) -> bool:
        """Whether instruction `i` of block `label` reads its source's C variable: a `copy`, or a rename."""
        return instr.op is Op.COPY or (label, i) in self.renames

    def copy_sources(self) -> dict[tuple[str, str], str]:
        """The value whose C variable each copy, and each load of a forwarded place, reads: its
        source's, or the stored value's, followed through copies and forwarded loads."""
        out: dict[tuple[str, str], str] = {}
        for block in self.fun.blocks:
            stored: dict[str, str] = {}
            for i, instr in enumerate(block.instrs):
                if self.is_copy(block.label, i, instr) and isinstance(instr.args[0], Value):
                    source = instr.args[0].text
                elif instr.op is Op.STORE and instr.args[0].text in self.forwarded:
                    stored[instr.args[0].text] = instr.args[1].text
                    continue
                elif self.is_forwarded_load(instr):
                    source = stored[instr.args[0].text]
                else:
                    continue
                out[block.label, instr.lhs[0]] = out.get((block.label, source), source)
        return out

    def forwarded_params(self, preds: dict[str, list[tuple[Block, Edge, int]]]) -> dict[tuple[str, str], tuple[str, str]]:
        """The original parameter of each block parameter that forwards one, found in one pass over the
        blocks in reverse postorder.

        A parameter forwards the original its forward edges all bring, which every such edge's source,
        coming earlier, has already settled; at a loop's head, only when each back edge brings back the
        parameter's own value, passed along parameters alone (`brings_back`). Otherwise, and for a
        payload, a parameter no edge reaches, or one an edge passes another value, it is its own."""
        # Never fits any edge parameter type but has no C variable to share.
        keys = {(block.label, name) for block in self.emitted for name, ty in block.params
                if name.startswith("%") and not isinstance(ty, Never) and (block.label, name) in self.live}
        order = self.reverse_postorder()
        rank = {block.label: i for i, block in enumerate(order)}
        # Each parameter's incoming arguments, each with whether a back edge passes it: None for a
        # payload and a parameter no edge reaches.
        incoming: dict[tuple[str, str], Optional[list[tuple[tuple[str, str], bool]]]] = {}
        payloads: set[tuple[str, str]] = set()
        for block in self.emitted:
            edges = preds.get(block.label, [])
            for pos, (name, _) in enumerate(block.params):
                if (block.label, name) not in keys:
                    continue
                if any(pos < skip for _, _, skip in edges):
                    payloads.add((block.label, name))
                if not edges or (block.label, name) in payloads:
                    incoming[block.label, name] = None
                else:
                    incoming[block.label, name] = [
                        ((source.label, edge.args[pos - skip].text), rank.get(source.label, len(order)) >= rank.get(block.label, -1))
                        for source, edge, skip in edges]
        origins: dict[tuple[str, str], tuple[str, str]] = {}
        for block in order:
            for name, _ in block.params:
                key = (block.label, name)
                if key not in keys:
                    continue
                args = incoming[key]
                brought = {origins.get(arg) for arg, back in args if not back} if args is not None else set()
                original = brought.pop() if len(brought) == 1 else None
                forwards = args is not None and all(self.brings_back(key, arg, incoming) for arg, back in args if back)
                origins[key] = original if original is not None and forwards else key
        return {key: origin for key, origin in origins.items() if origin != key and origin not in payloads}

    @staticmethod
    def brings_back(head: tuple[str, str], arg: tuple[str, str],
                    incoming: dict[tuple[str, str], Optional[list[tuple[tuple[str, str], bool]]]]) -> bool:
        """Whether the argument `arg` of a back edge into the parameter `head` is `head`'s own value, passed
        along parameters alone: every parameter it is passed from, back to `head`, is passed only
        parameters."""
        seen: set[tuple[str, str]] = set()
        todo = [arg]
        while todo:
            key = todo.pop()
            if key != head and key not in seen:
                seen.add(key)
                args = incoming.get(key)
                if args is None:
                    return False
                todo.extend(source for source, _ in args)
        return True

    def reverse_postorder(self) -> list[Block]:
        """The emitted blocks the entry reaches, in reverse postorder (`core.reverse_postorder`) of the
        edges between them."""
        blocks = {block.label: block for block in self.emitted}
        return reverse_postorder(self.emitted[0], lambda block: [blocks[edge.target] for edge, _ in self.outgoing[block.label]
                                                                 if edge.target in blocks])

    # --------------------------------------------------------------- liveness --

    def liveness(self, preds: dict[str, list[tuple[Block, Edge, int]]]) -> set[tuple[str, str]]:
        live: set[tuple[str, str]] = set()
        scanned: set[str] = set()
        pending: list[tuple[str, str]] = []
        for block in reversed(self.emitted):
            label = block.label
            used = self.block_reads(block, live)
            live.update((label, name) for name in used)
            scanned.add(label)
            # Predecessors yet to be scanned will read these live parameters on their own.
            for source, edge, skip in preds.get(label, ()):
                if source.label in scanned:
                    pending.extend((source.label, arg.text) for (param, _), arg in zip(block.params[skip:], edge.args)
                                   if param in used)

        sources: dict[str, dict[str, int | Instr]] = {}
        for label, name in pending:
            if (label, name) in live:
                continue
            live.add((label, name))
            if label not in sources:
                block = self.blocks[label]
                definitions: dict[str, int | Instr] = {p: i for i, (p, _) in enumerate(block.params)}
                definitions.update((v, instr) for instr in block.instrs if instr.op in PURE for v in instr.lhs)
                sources[label] = definitions
            source_of_value = sources[label].get(name)
            if isinstance(source_of_value, int):
                pending.extend((source.label, edge.args[source_of_value - skip].text)
                               for source, edge, skip in preds.get(label, ()) if source_of_value >= skip)
            elif isinstance(source_of_value, Instr):
                pending.extend((label, v) for v in instr_reads(source_of_value))
        return live

    def block_reads(self, block: Block, live: set[tuple[str, str]]) -> set[str]:
        """The names of `block` the C reads, given which parameters of other blocks are live."""
        used = set(term_reads(block.term))
        for edge, skip in self.outgoing[block.label]:
            target = self.blocks[edge.target]
            if target.label in self.return_index:
                # The payload, when it is the value returned, is the scrutinee's, which the switch reads.
                if self.return_index[target.label] >= skip:
                    used.add((edge.args[self.return_index[target.label] - skip]).text)
                continue
            for (param, _), arg in zip(target.params[skip:], edge.args):
                if (target.label, param) in live:
                    used.add(arg.text)
        for instr in reversed(block.instrs):
            if instr.op in PURE and not any(name in used for name in instr.lhs):
                continue
            used.update(instr_reads(instr))
        return used

    def c_variables(self) -> set[tuple[str, str]]:
        """The values that need a C variable: live parameters, and the results the C assigns."""
        out: set[tuple[str, str]] = set()
        for block in self.emitted:
            out.update((block.label, name) for name, _ in block.params
                       if (block.label, name) in self.live and (block.label, name) not in self.arrived
                       and (block.label, name) not in self.param_origins)
            for i, instr in enumerate(block.instrs):
                if self.is_copy(block.label, i, instr) or self.is_forwarded_load(instr) or (block.label, i) in self.fused or \
                        (block.label, i) in self.in_place:
                    continue
                for name in instr.lhs:
                    if (block.label, name) in self.resident or (block.label, name) in self.shared:
                        continue
                    if (block.label, name) in self.live or instr.op not in PURE and instr.op not in UNASSIGNED:
                        out.add((block.label, name))
        return out

    # ----------------------------------------------------------------- sharing --

    def share(self, preds: dict[str, list[tuple[Block, Edge, int]]]) -> None:
        """Values that move along one edge share the C variable they move into.

        - A value an instruction of a block assigns, which one edge of the block reads and nothing else
          does, as the argument of a live parameter of another block, is assigned to the parameter's C
          variable (`shared`), and the edge assigns nothing. Only the edges into the parameter's block,
          the values shared into the parameter and that block itself touch the variable, and the edge
          enters the block after every read of the value. A block whose payload is read in that variable
          (below) makes nothing there, since it may read the payload after making the value.
        - The payload parameter of a block that one arm of a switch on a value enters, and no other
          edge, reads the payload where the scrutinee lies (`arrived`), when that is a C variable: the
          switch's block assigns it, or the edges into that block and values shared into its parameter
          when it lies in a parameter's variable, and the arm's block shares nothing there; the switch's
          block runs again only after the arm's block has left. A scrutinee lying in a place is not read
          so, since the arm's block may write the place."""
        for block in self.emitted:
            label, term = block.label, block.term
            if isinstance(term, Switch) and not is_lend(term.scrutinee) and \
                    (scrutinee := self.variable(label, term.scrutinee.text)) is not None and \
                    scrutinee not in self.shared_params:
                for arm in term.arms:
                    target = self.blocks[arm.edge.target]
                    if target.label not in self.return_index and target.label != label and \
                            len(preds[target.label]) == 1 and target.params:
                        self.arrived[target.label, target.params[0][0]] = (label, term.scrutinee.text, arm.variant)
        for block in self.emitted:
            label, term = block.label, block.term
            edges = self.outgoing[label]
            if not any(edge.args for edge, _ in edges):
                continue
            # The variable the block's payload is read in (`arrived`), which no value of the block is made in.
            payload = block.params[0][0] if block.params else ""
            arrival = self.variable(label, payload) if (label, payload) in self.arrived else None
            reads: dict[str, int] = {}
            for name in [name for instr in block.instrs for name in instr_reads(instr)] + term_reads(term) + \
                    [name for edge, _ in edges for name in operand_texts(edge.args)]:
                reads[name] = reads.get(name, 0) + 1
            assigned = {name for i, instr in enumerate(block.instrs) for name in instr.lhs
                        if not self.is_copy(label, i, instr) and not self.is_forwarded_load(instr) and (label, i) not in self.fused
                        and (label, i) not in self.in_place}
            for edge, skip in edges:
                target = self.blocks[edge.target]
                if target.label in self.return_index or target.label == label:
                    continue
                for (param, _), arg in zip(target.params[skip:], edge.args):
                    if arg.text in assigned and reads.get(arg.text) == 1 and (label, arg.text) not in self.resident and \
                            (target.label, param) in self.live and (target.label, param) not in self.shared_params \
                            and arrival != (target.label, param):
                        self.shared[label, arg.text] = (target.label, param)

    def variable(self, label: str, name: str) -> Optional[tuple[str, str]]:
        """The block and value whose C variable the value `name` of block `label` lies in, through the
        copies and forwarded loads that read another value's variable and the scrutinees payloads arrive
        from; `None` when it lies in a place."""
        path = self.resident.get((label, name), self.copied.get((label, name), name))
        if path.startswith("&"):
            return None
        value = root_of(path)
        if (label, value) in self.arrived:
            source, scrutinee, _ = self.arrived[label, value]
            return self.variable(source, scrutinee)
        return self.param_origins.get((label, value), (label, value))

    # ------------------------------------------------------- homed parameters --

    def home_params(self, preds: dict[str, list[tuple[Block, Edge, int]]],
                    components: dict[tuple[str, int], tuple[str, ...]]) -> None:
        """Components of a block parameter written where they end up (`homed`).

        A parameter `p` of a struct or tuple type that its block J reads once, by a destruct, whose
        component `c` (with what copies or forwards it) J reads once, by a store into a place path P that
        J's header declares empty (P or a path around it), with nothing in J naming a path overlapping P
        before that store, is written at P by every edge into J instead: the store writes nothing, and `c`
        lies at P. On each edge, the component is written where the argument is made (a construction or
        a call whose result is shared into `p`), else at the edge, after its other assignments; from there
        to the edge nothing names a path overlapping P, reads a value lying at such a path, or (for the
        component written) has it lie at a path overlapping P but not P itself. P is empty from where it is
        written to J's store, so its old contents are dead and nothing reads it before the store."""
        for target in self.emitted[1:]:
            label = target.label
            if label not in preds or not target.params:
                continue
            alias: dict[str, str] = {}
            stored: dict[str, str] = {}

            def find(name: str) -> str:
                while name in alias:
                    name = alias[name]
                return name

            for instr in target.instrs:
                op, a = instr.op, instr.args
                if op in (Op.COPY, Op.OPEN, Op.PACK) and isinstance(a[0], Value):
                    alias[instr.lhs[0]] = find(a[0].text)
                elif op is Op.STORE and a[0].text in self.forwarded:
                    stored[a[0].text] = a[1].text
                elif op is Op.LOAD and a[0].text in self.forwarded:
                    alias[instr.lhs[0]] = find(stored[a[0].text])
            # class -> the indices of the instructions reading it (n: the terminator or an edge), but stores
            # into forwarded places
            n = len(target.instrs)
            reads: dict[str, list[int]] = {}
            for i, instr in enumerate(target.instrs):
                if instr.op is Op.STORE and instr.args[0].text in self.forwarded:
                    continue
                for name in instr_reads(instr):
                    reads.setdefault(find(name), []).append(i)
            for name in term_reads(target.term) + [name for edge, _ in self.outgoing[label] for name in operand_texts(edge.args)]:
                reads.setdefault(find(name), []).append(n)
            # the paths homed so far, in the order every edge and construction writes them
            chosen: list[str] = []
            for pi, (p, _) in enumerate(target.params):
                at = reads.get(p, [])
                if (label, p) not in self.live or (label, p) in self.shared_params or len(at) != 1 or at[0] == n:
                    continue
                d = at[0]
                destruct = target.instrs[d]
                if destruct.op is not Op.DESTRUCT or operand_texts(destruct.args) != (p,) or (label, d) not in components:
                    continue
                parts = components[label, d]
                homes: dict[int, str] = {}
                for k, c in enumerate(destruct.lhs):
                    at = reads.get(find(c), [])
                    if len(at) != 1 or at[0] == n:
                        continue
                    s = at[0]
                    store = target.instrs[s]
                    path = store.args[0]
                    if store.op is not Op.STORE or find(store.args[1].text) != find(c) or not is_place(path.text) or \
                            root_of(path.text) in self.forwarded or s <= d or \
                            not any(e == path.text or path.text.startswith(e + ".") for e in target.empty) or \
                            any(is_place(arg.text) and overlap(arg.text, path.text) for instr in target.instrs[:s] for arg in instr.args):
                        continue
                    if all(self.written_on(block, edge, skip, pi, k, parts[k], path.text, chosen)
                           for block, edge, skip in preds[label]):
                        homes[k] = path.text
                        chosen.append(path.text)
                        self.unwritten.add((label, s))
                        for name in [c] + [name for instr in target.instrs for name in instr.lhs]:
                            if find(name) == find(c):
                                self.resident[label, name] = path.text
                if homes:
                    self.homed[label, p] = homes
                    for block, edge, skip in preds[label]:
                        arg = edge.args[pi - skip]
                        if self.made_at(block, arg.text, (label, p)) < len(block.instrs):
                            self.made_home.add((block.label, arg.text))

    def made_at(self, block: Block, arg: str, param: tuple[str, str]) -> int:
        """Where a homed component of `arg`, passed to `param`, is written in `block`: at the construction
        or call making it when it is shared into the parameter, else at the edge (the block's length)."""
        if self.shared.get((block.label, arg)) == param:
            for i, instr in enumerate(block.instrs):
                if arg in instr.lhs:
                    return i if instr.op in (Op.CONSTRUCT, Op.CALL, Op.TRAIT_CALL) else len(block.instrs)
        return len(block.instrs)

    def written_on(self, block: Block, edge: Edge, skip: int, pi: int, k: int, part: str, path: str,
                   chosen: list[str]) -> bool:
        """Component `k` (labelled `part`) of the argument `edge` passes to parameter `pi` of its target
        can be written at `path` in `block` (`home_params`), after the components homed at `chosen`."""
        if pi < skip:
            return False
        label, instrs, n = block.label, block.instrs, len(block.instrs)
        arg = edge.args[pi - skip]
        at = self.made_at(block, arg.text, (edge.target, self.blocks[edge.target].params[pi][0]))
        made_by = instrs[at] if at < n else None
        # Nothing after the write names a path overlapping `path` (a call's own lends included).
        start = at if made_by is not None and made_by.op is not Op.CONSTRUCT else at + 1
        if any(is_place(a.text) and overlap(a.text, path) for instr in instrs[start:] for a in instr.args):
            return False
        term = block.term
        if at < n and isinstance(term, Switch) and is_lend(term.scrutinee) and overlap(term.scrutinee.text, path):
            return False
        # Nothing read after the write lies at a path overlapping `path`.
        later = [name for instr in instrs[at + 1:] for name in instr_reads(instr)]
        if at < n:
            later += term_reads(term) + [name for e, _ in self.outgoing[label] for name in operand_texts(e.args)]
        if any(overlap(self.resident.get((label, name), "%"), path) for name in later):
            return False
        # What is written does not lie at a path overlapping `path` but `path` itself, nor at one a
        # component written before it was written at.
        if made_by is not None and made_by.op is Op.CONSTRUCT:
            source = self.resident.get((label, made_by.args[k].text), "%")
        elif made_by is not None:
            return True
        else:
            # Nor in a variable the edge assigns before it.
            held = self.variable(label, arg.text)
            if held is not None and held[0] == edge.target and any(held[1] == q for q, _ in self.blocks[edge.target].params):
                return False
            whole = self.resident.get((label, arg.text))
            source = f"{whole}.{part}" if whole is not None else "%"
        return (source == path or not overlap(source, path)) and not any(overlap(source, q) for q in chosen)

    # -------------------------------------------------------------- residences --

    def residences(self, block: Block, components: dict[tuple[str, int], tuple[str, ...]],
                   adapters: dict[str, Adapter], shapes: dict[tuple[str, int], Type]) -> None:
        """Which values of `block` are read where they lie, and what that saves.

        A value lies at a path: in a place P when it was loaded from P; in the C variable of a value `%v`
        (the path `%v`) when it is `v`; and at `Q.label` when it is a component taken apart from the place
        Q or from a value lying at Q; and at Q when it is constructed of components each lying at its own
        member of Q (and read so). Values that copy, open, pack or forward one lie where it does (one
        class), as does the value a lend adapter hands back when the call lends its callee the path the
        borrowed value lies at. A class is read where it lies when, from the instruction that took its
        first value out of the path to the class's last read in the block, nothing writes a path
        overlapping it: no store, no lend, no adapter that may lend such a path for another class. Memory
        under a place parameter is no different from a local place's: a raw write or a call that lends no
        overlapping path cannot reach it, as the lend that passed it promises (raw ones included,
        lib/std/CONTRACTS.md, section 2.0d). A C variable is assigned once in a block, so only a lend in
        place writes it. A
        call evaluates its arguments before it runs, so the call that reads the class last may write it.

        A lend adapter's call lends its callee the paths its borrowed values lie at, instead of copying
        them into places of its own, when each is read there and read last by the call, the paths overlap
        neither each other nor another place the call lends, and the destruct taking its result apart
        follows it; a value lying in a C variable is read no more after the call, and a place has the
        value handed back stored into it again before anything else names it, so nothing sees the place
        between the lend and the store but the callee."""
        label, instrs = block.label, block.instrs
        n = len(instrs)
        # Nothing lies anywhere, nor is stored in place, in a block with no load, destruct, construct or call.
        if not any(instr.op in (Op.LOAD, Op.DESTRUCT, Op.CONSTRUCT, Op.CALL) for instr in instrs):
            return
        alias: dict[str, str] = {}

        def find(name: str) -> str:
            while name in alias:
                name = alias[name]
            return name

        stored: dict[str, str] = {}
        # path -> the type of the value there that a destruct took apart
        held: dict[str, Type] = {}
        # class -> (path, index its first value came out of the path, adapter call it waits on or -1)
        candidates: dict[str, tuple[str, int, int]] = {}
        # adapter call index -> (class, path) of each borrowed value, in the order handed back
        lent: dict[int, list[tuple[str, str]]] = {}
        for i, instr in enumerate(instrs):
            op, a, lhs = instr.op, instr.args, instr.lhs
            if op in (Op.COPY, Op.OPEN, Op.PACK) and isinstance(a[0], Value):
                alias[lhs[0]] = find(a[0].text)
            elif op is Op.STORE and a[0].text in self.forwarded:
                stored[a[0].text] = a[1].text
            elif op is Op.LOAD and a[0].text in self.forwarded:
                alias[lhs[0]] = find(stored[a[0].text])
            elif op is Op.LOAD and is_place(a[0].text):
                candidates[lhs[0]] = (a[0].text, i, -1)
            elif op is Op.DESTRUCT and (label, i) in components and i - 1 not in lent:
                base = (a[0].text, i, -1) if is_place(a[0].text) else candidates.get(find(a[0].text), (find(a[0].text), i, -1))
                held[base[0]] = shapes[label, i]
                for name, part in zip(lhs, components[label, i]):
                    candidates[name] = (f"{base[0]}.{part}", base[1], base[2])
            elif op is Op.CALL and isinstance(a[0], Global) and a[0].text in adapters:
                adapter = adapters[a[0].text]
                actuals = [find(a[1 + m].text) for m in adapter.borrowed]
                if not all(x.startswith("%") for x in actuals):
                    continue
                if adapter.returns and (i + 1 >= n or instrs[i + 1].op is not Op.DESTRUCT or operand_texts(instrs[i + 1].args) != (lhs[0],)):
                    continue
                for x in actuals:
                    candidates.setdefault(x, (x, -1, -1))
                lent[i] = [(x, candidates[x][0]) for x in actuals]
                if adapter.returns:
                    for name, x in zip(instrs[i + 1].lhs, actuals):
                        candidates[name] = (candidates[x][0], i, i)

        last: dict[str, int] = {}
        reads: dict[str, int] = {}
        for i, instr in enumerate(instrs):
            for name in instr_reads(instr):
                last[find(name)] = i
                reads[find(name)] = reads.get(find(name), 0) + 1
        for name in term_reads(block.term) + [name for edge, _ in self.outgoing[label] for name in operand_texts(edge.args)]:
            last[find(name)] = n

        def kept(c: str, path: str, origin: int, until: Optional[int] = None) -> bool:
            """Nothing writes a path overlapping `path` after `origin` up to the class's last read, or
            up to `until`."""
            end = last.get(c, origin) if until is None else until
            for j in range(origin + 1, min(end, n - 1) + 1):
                op, a = instrs[j].op, instrs[j].args
                if op is Op.STORE:
                    if overlap(a[0].text, path) and not (j == end and a[0].text == path and find(a[1].text) == c):
                        return False
                elif op in (Op.CALL, Op.TRAIT_CALL) and j == end:
                    continue
                elif op in (Op.CALL, Op.TRAIT_CALL) and (
                        any(is_place(arg.text) and overlap(arg.text, path) for arg in a) or
                        any(x != c and overlap(q, path) for x, q in lent.get(j, ()))):
                    return False
            return True

        def stored_back(j: int, k: int, path: str) -> bool:
            """The value the adapter call at `j` hands back `k`th is stored into the place `path` again
            before any other instruction names a path overlapping it."""
            back = find(instrs[j + 1].lhs[k])
            for s in range(j + 2, n):
                instr = instrs[s]
                if not any(is_place(arg.text) and overlap(arg.text, path) for arg in instr.args):
                    continue
                if instr.op is not Op.STORE:
                    return False
                target, value = instr.args
                if target.text == path:
                    return find(value.text) == back
                made = instrs[s - 1]
                if made.op is not Op.CONSTRUCT or made.lhs[0] != value.text or (label, s - 1) not in components:
                    return False
                return any(f"{target}.{part}" == path and find(arg.text) == back
                           for arg, part in zip(made.args, components[label, s - 1]))
            return False

        valid = {c for c, (path, origin, _) in candidates.items() if kept(c, path, origin)}

        def read_beside(i: int, x: str, q: str) -> bool:
            """Another argument of the call at `i` than the one value of `x` it lends reads what the lend
            writes: `x` again (`adapt(p, p)`, where the lent copy of `p` and the other are one class), a
            value lying at a path overlapping `q`, or one `q` goes into (`adapt(w.part, w)`, where `w` is a
            value that lies at no place). The call reads it during the lend."""
            values = [find(arg.text) for arg in instrs[i].args[1:] if isinstance(arg, Value)]
            return values.count(x) > 1 or any(r != x and (overlap(r, q) or r in valid and overlap(candidates[r][0], q))
                                              for r in values)

        for i in sorted(lent):
            paths = [q for _, q in lent[i]]
            others = [arg for arg in instrs[i].args[1:] if is_place(arg.text)]
            if all(x in valid and last.get(x) == i and
                   (candidates[x][2] == -1 or (label, candidates[x][2]) in self.in_place) and
                   ((label, root_of(q)) not in self.shared_params and last.get(root_of(q), -1) <= i
                    if q.startswith("%") else stored_back(i, k, q))
                   and not read_beside(i, x, q)
                   for k, (x, q) in enumerate(lent[i])) and \
                    not any(overlap(p, q) for k, p in enumerate(paths) for q in paths[k + 1:]) and \
                    not any(overlap(p, q.text) for p in paths for q in others):
                self.in_place[label, i] = tuple(paths)

        def lies(c: str, path: str, at: int) -> bool:
            """Class `c` lies at `path` when instruction `at` runs (it may be read elsewhere later)."""
            if c not in candidates or candidates[c][0] != path:
                return False
            _, origin, waits = candidates[c]
            return (waits == -1 or (label, waits) in self.in_place) and kept(c, path, origin, at)

        # A construction whose components each lie at their own member of one path when it is made, a
        # path where a destruct took apart a value of the construction's type, lies at that path.
        for i, instr in enumerate(instrs):
            if instr.op is not Op.CONSTRUCT or (label, i) not in components or not instr.args or \
                    len(components[label, i]) != len(instr.args):
                continue
            parts, first = components[label, i], find(instr.args[0].text)
            if first not in candidates or not candidates[first][0].endswith("." + parts[0]):
                continue
            whole = candidates[first][0][:-len(parts[0]) - 1]
            # Lends in place were decided reading each argument where it lay then: one that takes this
            # construction would read it beside the value it was rebuilt from, or lend it where that lies.
            made = find(instr.lhs[0])
            if any((label, j) in self.in_place and any(find(arg.text) == made for arg in instrs[j].args[1:])
                   for j in range(i + 1, n)):
                continue
            if held.get(whole) == shapes[label, i] and \
                    all(lies(find(arg.text), f"{whole}.{part}", i) for arg, part in zip(instr.args, parts)):
                candidates[instr.lhs[0]] = (whole, i, -1)
                if kept(instr.lhs[0], whole, i):
                    valid.add(instr.lhs[0])
        for instr in instrs:
            for name in instr.lhs:
                c = find(name)
                if c in valid and (candidates[c][2] == -1 or (label, candidates[c][2]) in self.in_place) and \
                        candidates[c][0] != name:
                    self.resident[label, name] = candidates[c][0]

        for i, instr in enumerate(instrs):
            a = instr.args
            if instr.op is Op.STORE and a[0].text not in self.forwarded and self.resident.get((label, a[1].text)) == a[0].text:
                self.unwritten.add((label, i))
            elif instr.op is Op.CONSTRUCT and (label, i) in components and i + 1 < n and \
                    (label, instr.lhs[0]) not in self.resident:
                store, made = instrs[i + 1], find(instr.lhs[0])
                if store.op is not Op.STORE or store.args[1].text != instr.lhs[0] or root_of(store.args[0].text) in self.forwarded \
                        or reads.get(made) != 1 or last.get(made) != i + 1:
                    continue
                target = store.args[0]
                if all(not overlap(self.resident.get((label, arg.text), "%"), target.text) or
                       self.resident[label, arg.text] == f"{target}.{part}" for arg, part in zip(a, components[label, i])):
                    self.fused.add((label, i))


    # ------------------------------------------------------------------- homes --

    def homes(self, components: dict[tuple[str, int], tuple[str, ...]], typed: Mapping[tuple[str, str], Type],
              is_copy: Callable[[Type], bool], shares: Callable[[str, str], bool]) -> dict[str, str]:
        """The local places that share the storage of a place path (`Plan` decides the rest on the
        function with their paths rewritten to it): a local L whose every whole store stores a value
        lying at one place path P, of L's type, that is never full where P is full. Each block's header
        declares which places are empty at its entry; a load or a place destruct of a value that is not
        `Copy` empties its path, and a store fills its path, and the paths around it, conservatively.
        `components` are the plan's; `typed` gives each value's type, `is_copy` tells a `Copy` type, and
        `shares` whether a local is of a path's type, with storage."""
        seen: dict[str, Optional[str]] = {}
        for block in self.fun.blocks:
            for instr in block.instrs:
                a = instr.args
                # A forwarded place has no storage to share.
                if instr.op is Op.STORE and a[0].text not in self.forwarded and a[0].text in seen.keys() | {n for n, _ in self.fun.locals}:
                    path = self.resident.get((block.label, a[1].text))
                    known = seen.get(a[0].text, "")
                    if path is None or not path.startswith("&") or known not in ("", path):
                        seen[a[0].text] = None
                    else:
                        seen[a[0].text] = path
        found = {local: path for local, path in seen.items() if path is not None and local not in self.forwarded
                 and root_of(path) not in self.forwarded and root_of(path) != local}
        found = {local: path for local, path in found.items() if root_of(path) not in found and
                 not any(overlap(path, other) for o, other in found.items() if o != local) and
                 shares(local, path)}
        if not found:
            return found
        # A local whose contents C reads as a value stays a variable the C compiler can keep in registers:
        # each whole load of it is moved back to the path alone, directly or as the member at the path of
        # a construction stored in place, and nothing reads part of it but a lend.
        for block in self.fun.blocks:
            reads: dict[str, list[int]] = {}
            for i, instr in enumerate(block.instrs):
                for name in instr_reads(instr):
                    reads.setdefault(name, []).append(i)
            for name in term_reads(block.term) + [name for edge, _ in term_edges(block.term) for name in operand_texts(edge.args)]:
                reads.setdefault(name, []).append(len(block.instrs))
            for i, instr in enumerate(block.instrs):
                a = instr.args
                for k, arg in enumerate(a):
                    local = root_of(arg.text) if is_place(arg.text) else ""
                    if local not in found or instr.op in (Op.CALL, Op.TRAIT_CALL, Op.STORE) and arg.text != local or \
                            instr.op is Op.STORE and k == 0:
                        continue
                    back = instr.op is Op.LOAD and arg.text == local and len(reads.get(instr.lhs[0], ())) == 1
                    if back:
                        value, j = instr.lhs[0], reads[instr.lhs[0]][0]
                        # A value waiting in a forwarded place is read where it is loaded again.
                        while j < len(block.instrs) and block.instrs[j].op is Op.STORE and \
                                (block.instrs[j].args[0]).text in self.forwarded:
                            again = next(m for m in range(j + 1, len(block.instrs)) if block.instrs[m].op is Op.LOAD
                                         and block.instrs[m].args == (block.instrs[j].args[0],))
                            value = block.instrs[again].lhs[0]
                            j = reads[value][0] if len(reads.get(value, ())) == 1 else len(block.instrs) + 1
                        user = block.instrs[j] if j < len(block.instrs) else None
                        if user is None or not (user.op is Op.STORE and operand_texts(user.args) == (found[local], value) or
                                                user.op is Op.CONSTRUCT and (block.label, j) in self.fused and
                                                any(arg2.text == value and f"{block.instrs[j + 1].args[0].text}.{part}" == found[local]
                                                    for arg2, part in zip(user.args, components.get((block.label, j)) or ()))):
                            back = False
                    if not back and instr.op not in (Op.CALL, Op.TRAIT_CALL):
                        found.pop(local, None)
            if isinstance(block.term, Switch) and is_lend(block.term.scrutinee):
                found.pop(root_of(block.term.scrutinee.text), None)
        # local -> each block naming a path under it -> the index of the last instruction that does, the
        # block's length when its terminator does
        last: dict[str, dict[str, int]] = {}
        preds: dict[str, set[str]] = {}
        for block in self.fun.blocks:
            places = [(i, arg) for i, instr in enumerate(block.instrs) for arg in instr.args]
            if isinstance(block.term, Switch):
                places.append((len(block.instrs), block.term.scrutinee))
            for i, arg in places:
                if is_place(arg.text):
                    last.setdefault(root_of(arg.text), {})[block.label] = i
            for edge, _ in term_edges(block.term):
                preds.setdefault(edge.target, set()).add(block.label)

        out: dict[str, str] = {}
        for local, path in found.items():
            # The blocks from whose successors a block naming a path under `local` is reachable.
            later: set[str] = set()
            named = last.get(local, {})
            todo = [p for label in named for p in preds.get(label, ())]
            while todo:
                label = todo.pop()
                if label not in later:
                    later.add(label)
                    todo.extend(preds.get(label, ()))

            def apart(empty: set[str], block: Block, at: int) -> bool:
                """`local` is empty or named no more from instruction `at` of `block` on, or `path` is empty."""
                return any(prefix(e, local) for e in empty) or any(prefix(e, path) for e in empty) or \
                    named.get(block.label, -1) < at and block.label not in later
            fits = True
            for block in self.fun.blocks:
                # Every local place is empty where the function starts.
                empty = set(block.empty) | ({n for n, _ in self.fun.locals} if block is self.fun.blocks[0] else set())
                fits = fits and apart(empty, block, 0)
                for i, instr in enumerate(block.instrs):
                    if not fits:
                        break
                    a = instr.args
                    if instr.op is Op.LOAD and is_place(a[0].text):
                        if not is_copy(typed[block.label, instr.lhs[0]]):
                            empty.add(a[0].text)
                    elif instr.op is Op.DESTRUCT and is_lend(a[0]):
                        assert instr.ty is not None
                        if not is_copy(instr.ty):
                            empty.add(a[0].text)
                    elif instr.op is Op.STORE:
                        empty = {e for e in empty if not overlap(e, a[0].text)}
                    fits = apart(empty, block, i + 1)
            if fits:
                out[local] = path
        return out

    # ----------------------------------------------------------------- returns --

    def returned(self, label: str, seen: set[str]) -> Optional[int]:
        """The position of the parameter a return join returns."""
        block = self.blocks[label]
        if block.instrs or label in seen:
            return None
        seen.add(label)
        names = [name for name, _ in block.params]
        term = block.term
        if isinstance(term, Ret):
            return names.index(term.value.text) if term.value.text in names else None
        if isinstance(term, Jmp) and all(arg.text in names for arg in term.edge.args):
            index = self.returned(term.edge.target, seen)
            return None if index is None else names.index(term.edge.args[index].text)
        return None

    def tail_call(self, block: Block) -> Optional[Instr]:
        """The call whose result `block` returns, when it is the block's last instruction."""
        if not block.instrs:
            return None
        call = block.instrs[-1]
        if call.op not in (Op.CALL, Op.TRAIT_CALL) or len(call.lhs) != 1:
            return None
        term = block.term
        if isinstance(term, Ret):
            returned = term.value
        elif isinstance(term, Jmp) and term.edge.target in self.return_index:
            returned = term.edge.args[self.return_index[term.edge.target]]
        else:
            return None
        return call if returned.text == call.lhs[0] else None
