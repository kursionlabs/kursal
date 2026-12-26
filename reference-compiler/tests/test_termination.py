"""Specialization is finite before C emission starts; runtime recursion is allowed."""

import re
import tempfile
import unittest
from pathlib import Path

from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.core import (op_of, operand_of, operands_of, Op, U32, UNIT, Block, Foreach, Fun, Instr, Instance, Method, Named, Param,
                       Program, Premise, Ret, Trait, Tuple)
from kursal.kurs import parse_program
from kursal.lower import lower
from kursal.resolve import resolve, runtime_of
from kursal.sigs import signatures
from kursal.sexpr import KursError
from kursal.termination import check_mono_termination


def function(name, target, args, op="call", params=("T",)):
    return Fun(name, tuple(Param(p) for p in params), (), U32, (), (
        Block("entry", (), (Instr(("%r",), op_of(op), operands_of(target), tys=args, pos=(7, 3)),), Ret(operand_of("%r"))),))


class TerminationTests(unittest.TestCase):
    def test_checked_growth_is_rejected_by_codegen_with_position(self):
        program = parse_program("""
(fun f (forall (T) () u32 ()
  (entry () (= %r (call (f (tuple T T)))) (ret %r))))
(fun main u32 () (entry () (= %r (call (f u32))) (ret %r)))
""")
        checker = check_program(program)  # Safety is independent of finiteness.
        with self.assertRaisesRegex(KursError, r"3:\d+: recursive specialization f -> f"):
            emit_c(program, checker)

    def test_ordinary_recursion_permutation_and_closed_reset_emit(self):
        for args in ("T U", "U T", "(tuple u32 u32) T"):
            with self.subTest(args=args):
                program = parse_program(f"""
(fun f (forall (T U) () u32 ()
  (entry () (= %r (call (f {args}))) (ret %r))))
(fun main u32 () (entry () (= %r (call (f u32 u32))) (ret %r)))
""")
                self.assertIn("main", emit_c(program, check_program(program)))

    def test_mutual_growth_and_function_address_are_edges(self):
        for op in ("call", "fn"):
            with self.subTest(op=op):
                program = parse_program(f"""
(fun f (forall (T) () u32 ()
  (entry () (= %r (call (g T))) (ret %r))))
(fun g (forall (U) () u32 ()
  (entry () (= %p ({op} (f (tuple U U))))
    (= %r (const u32 0)) (ret %r))))
""")
                check_program(program)
                with self.assertRaisesRegex(KursError, "recursive specialization g -> f"):
                    check_mono_termination(program)

    def test_acyclic_construction_is_allowed(self):
        program = Program()
        program.funs["f"] = function("f", ("g",), (Tuple((Named("T"),)),))
        program.funs["g"] = function("g", ("g",), (Named("T"),))
        check_program(program)
        check_mono_termination(program)

    def test_trait_dispatch_and_all_instance_bodies_are_edges(self):
        program = Program()
        program.traits["Visit"] = Trait("Visit", ("T",), (Method("run", U32, ()),))
        method = function("run", ("f",), (Tuple((Named("T"),)),))
        method.params = ()
        fixed = function("run", ("f",), (U32,), params=())
        fixed.blocks[0].instrs = (Instr(("%r",), Op.CONST, ty=U32, lit="0"),)
        program.instances["Visit"] = [Instance("Visit", (), (), (U32,), (fixed,)),
                                      Instance("Visit", (Param("T"),), (), (Tuple((Named("T"),)),), (method,))]
        program.funs["f"] = function("f", ("Visit", "run"), (Tuple((Named("T"),)),), "trait_call")
        check_program(program)
        with self.assertRaisesRegex(KursError, "recursive specialization"):
            check_mono_termination(program)

    @staticmethod
    def visiting(heads_and_calls):
        """A program whose instances of `Visit`, each over `T` at a head, call `Visit` at a type."""
        program = Program()
        program.traits["Visit"] = Trait("Visit", ("T",), (Method("run", U32, ()),))
        program.instances["Visit"] = []
        for head, call in heads_and_calls:
            method = function("run", ("Visit", "run"), (call,), "trait_call")
            method.params = ()
            program.instances["Visit"].append(Instance("Visit", (Param("T"),), (), (head,), (method,)))
        return program

    def test_an_instance_selected_at_its_callers_parameters_is_not_growth(self):
        # Visiting an Outer[T] visits an Inner[T], which visits a T: that may be an Outer again, so the
        # instances form a cycle. The trait's argument Inner[T] is not a bare parameter, but the instance
        # it selects is specialized at T unchanged, and the T it visits next is a part of the one before.
        t = Named("T")
        program = self.visiting([(Named("Outer", (t,)), Named("Inner", (t,))), (Named("Inner", (t,)), t)])
        check_mono_termination(program)

    def test_an_instance_selected_at_a_grown_parameter_is_growth(self):
        # Visiting an Outer[T] visits an Outer[Outer[T]]: the instance is specialized at Outer[T].
        t = Named("T")
        program = self.visiting([(Named("Outer", (t,)), Named("Outer", (Named("Outer", (t,)),)))])
        with self.assertRaisesRegex(KursError, r"recursive specialization Visit::run::0 -> Visit::run::0: "
                                               r"\(Outer \(Outer T\)\)"):
            check_mono_termination(program)

    def test_a_rejected_source_program_names_its_file(self):
        # The check runs on the lowered program, where an instruction knows its line alone: the error names
        # the file of the body that requests the specialization.
        source = """use std::collections::vec::Vec!;
use std::dispose::Dispose;

forall T.
struct Wrap! { items: Vec![T] }

forall T where Dispose[T -> ()], Sized[T].
instance Dispose[Wrap![T] -> ()] {
    fn dispose(w: Wrap![T]) -> () {
        let deeper = Wrap!.{ items: Vec![Wrap![T]]::new() };
        deeper.dispose();
        w.items.dispose()
    }
}

fn main() {
    let w = Wrap!.{ items: Vec![u32]::new() };
    w.dispose();
}
"""
        with tempfile.TemporaryDirectory(prefix="kursal-termination-") as directory:
            path = Path(directory) / "growing.kur"
            path.write_text(source)
            resolver = resolve(path)
            sigs = signatures(resolver)
            program = lower(resolver, sigs)
            checker = check_program(program)
            entry = resolver.packages[0].entry_decl
            assert entry is not None
            with self.assertRaisesRegex(KursError, rf"^{path}:11:9: recursive specialization "
                                                   r"Dispose::dispose at Wrap!\[T\] -> Dispose::dispose at Wrap!\[T\]: "
                                                   r"Wrap!\[Wrap!\[T\]\] must be"):
                emit_c(program, checker, program.entry, runtime_of(resolver.packages), files=resolver.file)

    def lower_source(self, source: str) -> None:
        """Lower, check and emit `source`, so that monomorphization's termination check runs too."""
        with tempfile.TemporaryDirectory(prefix="kursal-termination-") as directory:
            path = Path(directory) / "lent.kur"
            path.write_text(source)
            resolver = resolve(path)
            sigs = signatures(resolver)
            program = lower(resolver, sigs)
            checker = check_program(program)
            entry = resolver.packages[0].entry_decl
            assert entry is not None
            emit_c(program, checker, program.entry, runtime_of(resolver.packages), files=resolver.file)

    def test_a_lent_closure_that_lends_more_places_at_each_level_is_rejected(self):
        # Each level would be a specialization that lends one more place than the last.
        source = """fn walk(n: u32, @f: closure(u32) -> ()) {
    if n > 0 {
        var c = 0u32;
        walk(n - 1, @|x| { f(x); c = c + 1; });
    }
}

fn main() {
    var t = 0u32;
    walk(3, @|x| { t = t + x; });
}
"""
        with self.assertRaisesRegex(KursError, "4:9: lent::walk passes a lent closure that captures one of its own "
                                               "lent closures to a recursive call"):
            self.lower_source(source)

    def test_a_trait_method_lent_closure_grows_through_any_instance(self):
        # Every instance has each specialization of the trait's method, so an instance that lends one more
        # place to the method than it was lent would need ever more, whichever instance the call reaches.
        # Passing the closure on unchanged is fine; wrapping it in a closure that lends no more places grows
        # its Copy captures' type instead, which monomorphization rejects, as for a function.
        def source(wrapped: str) -> str:
            return f"""trait Visit {{ fn visit(@m: Self, @f: closure(u32) -> ()) -> (); }}
exposed struct Leaf {{ n: u32 }}
forall T. exposed struct Wrap {{ inner: T, count: u32 }}
instance Visit[Leaf] {{ fn visit(@m: Leaf, @f: closure(u32) -> ()) -> () {{ f(m.n); }} }}
forall T where Visit[T].
instance Visit[Wrap[T]] {{
    fn visit(@m: Wrap[T], @f: closure(u32) -> ()) -> () {{
        var c = 0u32;
        let k = 2u32;
        {wrapped}
        m.count = c;
    }}
}}

fn main() {{
    var w = Wrap.{{ inner: Leaf.{{ n: 1u32 }}, count: 0u32 }};
    var t = 0u32;
    w.@visit(@|x| {{ t = t + x; }});
}}
"""
        with self.assertRaisesRegex(KursError, "10:9: lent::Visit::visit passes a lent closure that captures one of its own "
                                               "lent closures to a recursive call"):
            self.lower_source(source("m.inner.@visit(@|x| { f(x); c = c + 1; });"))
        self.lower_source(source("m.inner.@visit(@f);"))
        with self.assertRaisesRegex(KursError, r"10:9: recursive specialization Visit::visit at Wrap\[T\] -> Visit::visit at Wrap\[T\]: "):
            self.lower_source(source("m.inner.@visit(@|x| { f(x * k); });"))

    def test_a_body_over_no_type_parameters_breaks_a_cycle(self):
        # `h` wraps its T for `f`, which reaches every instance of `Tr`. An instance over a closed type
        # that calls `h` back has one specialization, so each pass through it starts again from `BS`:
        # f[BS], m at BS, h[BS], f[W[BS]], m at W[BS], m at BS, already made. Another package's such
        # instance must not make the library's generic code fail; an instance over a parameter that
        # grows it still does.
        library = """trait Tr { fn m(x: Self) -> u32; }
forall T. exposed struct W { v: T }
forall T where Tr[T], Copy[T]. instance Tr[W[T]] { fn m(x: W[T]) -> u32 { Tr::m(x.v) + 1u32 } }
forall T where Tr[T]. fn f(x: T) -> u32 { Tr::m(x) }
forall T where Tr[T], Copy[T]. fn h(x: T) -> u32 { f(W.{ v: x }) }
"""
        self.lower_source(library + """exposed struct BS { n: u32 }
instance Tr[BS] { fn m(x: BS) -> u32 { if x.n == 0u32 { 0u32 } else { h(BS.{ n: x.n - 1u32 }) } } }
fn main() -> i32 { f(BS.{ n: 3u32 }) as i32 }
""")
        with self.assertRaisesRegex(KursError, r"7:70: recursive specialization Tr::m at BW\[U\] -> f: BW\[BW\[U\]\] "):
            self.lower_source(library + """forall U. exposed struct BW { v: U }
forall U where Copy[U]. instance Tr[BW[U]] { fn m(x: BW[U]) -> u32 { f(BW.{ v: x }) } }
fn main() -> i32 { 0i32 }
""")

    def test_a_type_too_large_at_its_arguments_is_reported_at_the_call(self):
        # `big[u8]` is sized, `big[[u8; 2^40]]` is not: found only at the specialization's arguments, the
        # error names the type as source writes it, at the call that chose them.
        source = """use std::mem::sizeof;
forall T. fn big() -> usize { sizeof[[T; 1099511627776]]() }
fn main() -> i32 {
    let a = big[u8]();
    let b = big[[u8; 1099511627776]]();
    0i32
}
"""
        with self.assertRaisesRegex(KursError, re.escape(
                "lent.kur:5:13: [[u8; 1099511627776]; 1099511627776] is too large: its size is not below 2^64 bytes, "
                "in the specialization of big this call requests")):
            self.lower_source(source)

    def test_foreach_mapper_cannot_hide_a_cycle(self):
        program = Program()
        caller = function("f", ("g",), ())
        mapper = function("g", ("f",), (Named("T"),))
        program.funs.update(f=caller, g=mapper)
        traversal = Instr(("%r",), Op.FOREACH, operands_of(("%source", "g")),
                          ty=Foreach("Item", False, Named("T"), Named("Item")))
        caller.blocks[0].instrs = (traversal,)
        with self.assertRaisesRegex(KursError, "recursive foreach"):
            check_mono_termination(program)
        # Fixed sources have a finite collection of component types.
        traversal.ty = Foreach("Item", False, Tuple((U32,)), Named("Item"))
        check_mono_termination(program)
        traversal.tys = (Tuple((Named("T"),)),)
        with self.assertRaisesRegex(KursError, "unchanged parameter"):
            check_mono_termination(program)

    def test_checked_recursive_traversal_is_rejected_before_emission(self):
        program = Program()
        t = Named("T")
        program.funs["f"] = Fun("f", (Param("T"),), (Premise("Exposed", (t,)),), U32, (t,), (
            Block("entry", (("%x", t),), (
                Instr(("%mapped",), Op.FOREACH, operands_of(("%x", "mapper")), ty=Foreach("Item", False, t, UNIT)),
                Instr(("%r",), Op.CONST, ty=U32, lit="0")), Ret(operand_of("%r"))),))
        program.funs["mapper"] = Fun("mapper", (Param("T"),), (), UNIT, (t,), (
            Block("entry", (("%x", t),), (
                Instr(("%wrapped",), Op.CONSTRUCT, operands_of(("%x",)), ty=Tuple((t,))),
                Instr(("%r",), Op.CALL, operands_of(("f", "%wrapped")), tys=(Tuple((t,)),)),
                Instr(("%unit",), Op.CONSTRUCT, ty=UNIT)), Ret(operand_of("%unit"))),))
        checker = check_program(program)
        with self.assertRaisesRegex(KursError, "recursive foreach"):
            emit_c(program, checker)

    def test_self_recursive_function_address_is_rejected(self):
        program = parse_program("""
(fun f (forall (T) () u32 ()
  (entry () (= %p (fn (f (tuple T)))) (= %r (const u32 0)) (ret %r))))
""")
        check_program(program)
        with self.assertRaisesRegex(KursError, "recursive specialization f -> f"):
            check_mono_termination(program)

    def test_erased_brand_parameters_do_not_count_as_growth(self):
        program = parse_program("""
(fun f (forall ($b) () u32 ()
  (entry () (= %r (call (f $b))) (ret %r))))
""")
        check_program(program)
        check_mono_termination(program)
