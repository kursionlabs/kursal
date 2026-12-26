"""Copy propagation (kursal/copies.py): which copies go and which stay, what reads the source after,
and that the output is KURS the checker accepts again."""

import unittest
from collections import Counter
from pathlib import Path

from kursal.check import check_program
from kursal.copies import propagate_copies, propagate_fun
from kursal.core import Op, Program, Ret, Value, operand_of, operand_texts
from kursal.kurs import parse_program
from kursal.lower import lower
from kursal.resolve import resolve
from kursal.sigs import signatures
from tests.test_optimizations import c_of, run

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"


def ops(program: Program) -> Counter[str]:
    funs = [*program.funs.values(), *(m for insts in program.instances.values() for i in insts for m in i.methods)]
    return Counter(instr.op.text for f in funs for block in f.blocks for instr in block.instrs)


class PropagationTests(unittest.TestCase):
    SOURCE = """
(fun add3 u32 (u32 u32 u32) (entry ((%a u32) (%b u32) (%c u32)) (= %x (add %a %b)) (= %y (add %x %c)) (ret %y)))
(fun main i32 ()
  (entry () (= %one (const u32 1)) (= %a (copy %one)) (= %b (copy %a)) (= %two (const u32 2)) (= %c (copy %two))
    (= %d (copy %two)) (= %s (call add3 %b %c %d)) (jmp next %s))
  (next ((%n u32)) (= %m (copy %n)) (jmp done %m))
  (done ((%r u32)) (= %i (int_cast %r i32)) (= %j (copy %i)) (ret %j)))"""

    def test_a_copy_nothing_else_reads_the_source_of_goes(self):
        program = parse_program(self.SOURCE)
        main = propagate_fun(program.funs["main"])
        entry, next_, done = main.blocks
        # `%a` and `%b` rename `%one` and go, a chain collapsing to its first source; `%two` is read
        # twice, so its copies stay.
        self.assertEqual([i.op.text for i in entry.instrs], ["const", "const", "copy", "copy", "call"])
        self.assertEqual(operand_texts(entry.instrs[-1].args), ("add3", "%one", "%c", "%d"))
        # The source takes the copy's reads on an edge and in a `ret` too.
        self.assertEqual(next_.instrs, ())
        self.assertEqual(operand_texts(next_.term.edge.args), ("%n",))  # type: ignore[union-attr]
        self.assertEqual([i.op.text for i in done.instrs], ["int_cast"])
        self.assertEqual(done.term, Ret(operand_of("%i"), done.term.pos))  # type: ignore[union-attr]

    def test_a_raw_target_reads_the_source(self):
        program = parse_program("""
(fun main i32 () (entry () (= %n (const u32 7)) (unsafe (= %p (alloca u32))) (= %q (copy %p))
  (unsafe (= %u (store &*%q %n))) (unsafe (= %v (load &*%p))) (= %i (int_cast %v i32)) (ret %i)))""")
        main = propagate_fun(program.funs["main"])
        # `%p` is read by its copy and by a raw target: both read it, so the copy stays.
        self.assertIn("copy", [i.op.text for i in main.blocks[0].instrs])
        program = parse_program("""
(fun main i32 () (entry () (= %n (const u32 7)) (unsafe (= %p (alloca u32))) (= %q (copy %p))
  (unsafe (= %u (store &*%q %n))) (unsafe (= %v (load &*%q))) (= %i (int_cast %v i32)) (ret %i)))""")
        main = propagate_fun(program.funs["main"])
        # Here only the copy reads `%p`, and each raw target of `%q` becomes one of `%p`.
        self.assertNotIn("copy", [i.op.text for i in main.blocks[0].instrs])
        self.assertEqual([i.args[0].text for i in main.blocks[0].instrs if i.op in (Op.STORE, Op.LOAD)], ["&*%p", "&*%p"])

    def test_the_output_is_checked_again_and_runs_the_same(self):
        program = parse_program(self.SOURCE)
        out, _ = propagate_copies(program, check_program(program).typed)
        check_program(out)
        self.assertEqual(ops(out)["copy"], 2)
        self.assertEqual(run(c_of(self.SOURCE)), 5)

    def test_a_lowered_program_is_checked_again(self):
        resolver = resolve(EXAMPLES / "iter_custom")
        program = lower(resolver, signatures(resolver))
        out, types = propagate_copies(program, check_program(program).typed)
        self.assertLess(ops(out)["copy"], ops(program)["copy"])
        check_program(out)
        # Every value the output's functions name has the type the checker gave it before.
        for fun in out.funs.values():
            for block in fun.blocks:
                for instr in block.instrs:
                    for arg in instr.args:
                        if isinstance(arg, Value):
                            self.assertIn((block.label, arg.name), types[id(fun)])
