"""Inlining (kursal/inline.py): which calls become the callee's block, what the block becomes in the caller,
and that the output is KURS the checker accepts again, with a type for every value it names."""

import unittest
from pathlib import Path
from unittest import mock

from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.core import Op, Fun, Program, Value, operand_texts
from kursal.inline import inline_calls
from kursal.kurs import parse_program, write_program
from kursal.lower import lower
from kursal.resolve import resolve
from kursal.sexpr import KursError
from kursal.sigs import signatures
from tests.test_optimizations import c_of, run

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"


def funs(program: Program) -> list[Fun]:
    return [*program.funs.values(), *(m for insts in program.instances.values() for i in insts for m in i.methods)]


def calls(fun: Fun) -> list[str]:
    return [i.args[0].text for b in fun.blocks for i in b.instrs if i.op is Op.CALL]


class InlineTests(unittest.TestCase):
    # `fwd` forwards to `inner` through a local, called twice from a block that is not the entry.
    SOURCE = """
(fun inner u32 (u32 u32) (entry ((%a u32) (%b u32)) (= %s (add %a %b)) (ret %s)))
(fun fwd u32 (u32 u32) (locals (&t u32))
  (entry ((%a u32) (%b u32)) (= %u (store &t %a)) (= %x (load &t)) (= %r (call inner %x %b)) (ret %r)))
(fun main i32 ()
  (entry () (= %n (const u32 4)) (jmp next %n))
  (next ((%m u32)) (= %k (const u32 1)) (= %v (call fwd %m %k)) (= %k2 (const u32 1)) (= %w (call fwd %v %k2))
    (= %i (int_cast %w i32)) (ret %i)))"""

    def inlined(self, source: str) -> Program:
        program = parse_program(source)
        out, _ = inline_calls(program, check_program(program).typed)
        check_program(parse_program(write_program(out)))
        return out

    def test_a_forwarder_becomes_its_block_where_it_is_called(self):
        out = self.inlined(self.SOURCE)
        main = out.funs["main"]
        _entry, next_ = main.blocks
        # Each call of `fwd` is its block, its values and its local named by round and call; the value it
        # returned is the call's result.
        self.assertEqual(calls(main), ["inner", "inner"])
        self.assertEqual([i.op.text for i in next_.instrs], ["const", "store", "load", "call"] * 2 + ["int_cast"])
        self.assertEqual(operand_texts(next_.instrs[1].args), ("&t#i1_1", "%m"))
        self.assertEqual(next_.instrs[3].lhs, ("%v",))
        self.assertEqual(operand_texts(next_.instrs[5].args), ("&t#i1_2", "%v"))
        self.assertEqual([name for name, _ in main.locals], ["&t#i1_1", "&t#i1_2"])
        # A block other than the entry declares the new locals empty.
        self.assertEqual(next_.empty, ("&t#i1_1", "&t#i1_2"))
        self.assertEqual(run(c_of(self.SOURCE)), 6)

    def test_a_closure_used_once_in_its_function_is_inlined_through_its_value(self):
        out = self.inlined("""
(fun main#closure0 u32 (u32) (entry ((%a u32)) (= %b (copy %a)) (= %s (add %b %a)) (= %t (const u32 1)) (= %u (add %s %t)) (ret %u)))
(fun main i32 ()
  (entry () (= %n (const u32 5)) (= %f (fn main#closure0)) (= %g (copy %f)) (= %r (call %g %n)) (= %i (int_cast %r i32)) (ret %i)))""")
        main = out.funs["main"]
        self.assertEqual([i.op.text for i in main.blocks[0].instrs], ["const", "fn", "copy", "copy", "add", "const", "add", "int_cast"])
        self.assertEqual(main.blocks[0].instrs[6].lhs, ("%r",))

    def test_a_forwarder_passing_a_unit_struct_is_inlined(self):
        # `push` passes the heap, a unit struct, to `push_in`, as a heap form passes it to its source form:
        # like `()` it carries no data and every module builds it, so `push` is a forwarder. A struct
        # with a field is a value passed on, an abstract unit struct is built only in its module, and a
        # unit struct with a premise (`Exposed Hidden`) may be built only where that premise is
        # answered, so forwarders building those stay calls.
        source = """
(type Heap (struct))
(type Pool (struct (n u32)))
(type (in (module 0 a) abstract) Hidden (struct))
(type (in (module 0 a) abstract) Inner (struct (x u32)))
(type (in (module 0 a)) Token (forall () ((Exposed Inner)) (struct)))
(fun push_in u32 (Heap u32) (entry ((%h Heap) (%a u32)) (ret %a)))
(fun push u32 (u32) (entry ((%a u32)) (= %h (construct Heap)) (= %r (call push_in %h %a)) (ret %r)))
(fun fill u32 (Pool u32) (entry ((%p Pool) (%a u32)) (ret %a)))
(fun filled u32 (u32) (entry ((%a u32)) (= %b (copy %a)) (= %p (construct Pool %b)) (= %r (call fill %p %a)) (ret %r)))
(fun (in (module 0 a)) keep u32 (Hidden u32) (entry ((%h Hidden) (%a u32)) (ret %a)))
(fun (in (module 0 a)) kept u32 (u32) (entry ((%a u32)) (= %h (construct Hidden)) (= %r (call keep %h %a)) (ret %r)))
(fun (in (module 0 a)) spend u32 (Token u32) (entry ((%t Token) (%a u32)) (ret %a)))
(fun (in (module 0 a)) minted u32 (u32) (entry ((%a u32)) (= %t (construct Token)) (= %r (call spend %t %a)) (ret %r)))
(fun main i32 ()
  (entry () (= %n (const u32 3)) (= %v (call push %n)) (= %w (call filled %v)) (= %x (call kept %w)) (= %y (call minted %x))
    (= %i (int_cast %y i32)) (ret %i)))"""
        out = self.inlined(source)
        self.assertEqual(calls(out.funs["main"]), ["push_in", "filled", "kept", "minted"])
        self.assertEqual(run(c_of(source)), 3)

    def test_what_stays_a_call(self):
        source = """
(fun on_stack u32 () (entry () (unsafe (= %p (alloca u32))) (= %q (copy %p)) (= %n (const u32 1))
  (unsafe (= %u (ptr_store %q %n))) (unsafe (= %v (ptr_load %p))) (ret %v)))
(fun (inline never) kept u32 (u32) (entry ((%a u32)) (= %b (copy %a)) (= %s (add %b %a)) (ret %s)))
(fun looping u32 (u32) (entry ((%a u32)) (jmp done %a)) (done ((%b u32)) (ret %b)))
(fun peek u32 (u32 u32) (entry ((%a u32) (%n u32)) (= %m (copy %n)) (= %z (sub %n %m)) (= %r (add %a %z)) (ret %r)))
(fun word u32 (u32) (entry ((%a u32)) (= %n (const u32 8)) (= %r (call peek %a %n)) (ret %r)))
(fun pair (forall (T) () (tuple T T) (T T) (entry ((%a T) (%b T)) (= %p (construct (tuple T T) %a %b)) (ret %p))))
(fun doubled (forall (T) () (tuple T T) (T T) (entry ((%a T) (%b T)) (= %p (construct (tuple T T) %a %b))
  (= (%c %d) (destruct %p (tuple T T))) (= %r (call (pair T) %c %d)) (ret %r))))
(fun main i32 ()
  (entry () (= %a (call on_stack)) (= %b (call kept %a)) (= %l (call looping %b)) (= %c (call word %l)) (= %c2 (copy %c)) (= %p (call (doubled u32) %c %c2))
    (= (%x %y) (destruct %p (tuple u32 u32))) (= %i (int_cast %x i32)) (ret %i)))"""
        out = self.inlined(source)
        # An `alloca` stays in its function, `#[inline(never)]` is kept, a body of two blocks is no
        # block, a body passing a constant on (`word`, `peek` at 8) is its callee specialized there,
        # shared by its callers, a forwarder forming a new type (`(tuple T T)`) stays, and so does a
        # function used once that is no closure (`pair`, in `doubled`).
        self.assertEqual(calls(out.funs["main"]), ["on_stack", "kept", "looping", "word", "doubled"])
        self.assertEqual(calls(out.funs["word"]), ["peek"])
        self.assertEqual(calls(out.funs["doubled"]), ["pair"])
        self.assertEqual(run(c_of(source)), 2)

    def test_the_pointer_of_a_raw_target_is_renamed_with_the_body(self):
        # `run` forwards to the closure, whose body is then `main`'s own: its `%a` is the pointer `main`
        # passes, to 7, not `main`'s `%a`, to 4.
        c = c_of("""
(fun get i32 ((& i32)) (entry ((&v i32)) (= %r (load &v)) (ret %r)))
(fun main#closure0 i32 ((ptr i32)) (entry ((%a (ptr i32))) (unsafe (= %r (call get &*%a))) (ret %r)))
(fun run i32 ((ptr i32) (fn ((ptr i32)) i32)) (entry ((%e (ptr i32)) (%c (fn ((ptr i32)) i32))) (= %r (call %c %e)) (ret %r)))
(fun main i32 ()
  (entry () (unsafe (= %a (alloca i32))) (= %four (const i32 4)) (unsafe (= %s (ptr_store %a %four)))
    (unsafe (= %p (alloca i32))) (= %q (copy %p)) (= %seven (const i32 7)) (unsafe (= %t (ptr_store %q %seven)))
    (= %f (fn main#closure0)) (= %r (call run %p %f)) (ret %r)))""")
        self.assertEqual(run(c), 7)

    def test_an_inlined_body_takes_no_name_its_caller_binds(self):
        # `main` already binds the name the first inlined body's `%x` would take, `%x#i1_1`: the body's
        # names take the next count, and `main` adds its own 100 to 5 + 1.
        source = """
(fun (inline never) inner u32 (u32) (entry ((%a u32)) (= %one (const u32 1)) (= %s (add %a %one)) (ret %s)))
(fun fwd u32 (u32) (entry ((%a u32)) (= %x (copy %a)) (= %r (call inner %x)) (ret %r)))
(fun main i32 ()
  (entry () (= %m (const u32 5)) (= %x#i1_1 (const u32 100)) (= %v (call fwd %m)) (= %w (add %v %x#i1_1))
    (= %i (int_cast %w i32)) (ret %i)))"""
        self.assertEqual(calls(self.inlined(source).funs["main"]), ["inner"])
        self.assertEqual(run(c_of(source)), 106)

    def test_a_paranoid_emission_checks_each_pass(self):
        program = parse_program(self.SOURCE)
        checker = check_program(program)
        self.assertEqual(emit_c(program, checker, "main", paranoid=True), emit_c(program, checker, "main"))
        # A pass whose program the checker rejects stops a paranoid emission before its C.
        broken = parse_program(self.SOURCE.replace("(ret %s)", "(ret %z)"))
        for name in ("inline_calls", "propagate_copies"):
            with self.subTest(after=name), mock.patch(f"kursal.cgen.{name}", lambda p, t: (broken, t)):
                with self.assertRaises(KursError):
                    emit_c(program, checker, "main", paranoid=True)

    def test_lowered_programs_are_checked_again(self):
        for name in ("format_strings", "iter_custom", "blockalloc", "lisp"):
            with self.subTest(example=name):
                resolver = resolve(EXAMPLES / name)
                program = lower(resolver, signatures(resolver))
                out, types = inline_calls(program, check_program(program).typed)
                check_program(parse_program(write_program(out)))
                # Every value the output's functions name has a type.
                for fun in funs(out):
                    for block in fun.blocks:
                        for instr in block.instrs:
                            for value in (*instr.lhs, *(a.name for a in instr.args if isinstance(a, Value))):
                                self.assertIn((block.label, value), types[id(fun)])

    def test_an_fstring_written_by_writef_is_written_where_it_stands(self):
        resolver = resolve(EXAMPLES / "format_strings")
        program = lower(resolver, signatures(resolver))
        out, _ = inline_calls(program, check_program(program).typed)
        # `writef` forwards to the f-string's code, a closure used once, in the function it is written
        # in: neither is called any more from the example's own functions.
        own = [f for f in out.funs.values() if f.module is not None and f.module.path == () and "#closure" not in f.name]
        self.assertTrue(own)
        for fun in own:
            self.assertFalse([c for c in calls(fun) if "writef" in c], fun.name)


if __name__ == "__main__":
    unittest.main()
