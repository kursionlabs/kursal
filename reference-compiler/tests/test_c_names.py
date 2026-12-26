"""Distinct checked core identities must remain distinct after C naming."""
import tempfile
import unittest
from pathlib import Path

from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.kurs import parse_program
from tests.test_lower import compile_and_run


class CNameTests(unittest.TestCase):
    def run_core(self, source, expected, foreign=''):
        program = parse_program(source)
        output = emit_c(program, check_program(program), 'main')
        with tempfile.TemporaryDirectory(prefix='kursal-c-names-') as base:
            path = Path(base) / 'program.c'
            path.write_text(output + '\n' + foreign)
            self.assertEqual(compile_and_run(path, Path(base) / 'program'), expected)
        return output

    def test_place_names_colliding_after_sanitization(self):
        self.run_core('''(fun main i32 () (locals (&a-b i32) (&a_b i32))
            (entry () (= %x (const i32 7)) (= %y (const i32 9))
              (= %u (store &a-b %x)) (= %v (store &a_b %y))
              (= %a (load &a-b)) (= %b (load &a_b)) (= %r (add %a %b)) (ret %r)))''', 16)

    def test_places_and_ssa_share_c_namespace(self):
        self.run_core('''(fun main i32 () (locals (&x i32))
            (entry () (= %n (const i32 7)) (= %u (store &x %n)) (jmp p))
            (p () (= %x (const i32 9)) (= %v (load &x)) (= %r (add %x %v)) (ret %r)))''', 16)

    def test_function_named_like_a_value(self):
        # `fn`'s operand names a function however it is spelled; a function spelled `%target` is not a value.
        self.run_core('''(fun %target i32 () (entry () (= %r (const i32 42)) (ret %r)))
            (fun main i32 ()
            (entry () (= %f (fn %target)) (= %v (call %f)) (ret %v)))''', 42)

    def test_function_named_like_a_raw_target(self):
        # A direct call's callee is a function unless it is spelled `%f`: `&*%f` names no pointer's target.
        self.run_core('''(fun &*%f i32 () (entry () (= %r (const i32 42)) (ret %r)))
            (fun other i32 () (entry () (= %r (const i32 17)) (ret %r)))
            (fun main i32 ()
            (entry () (= %f (fn other)) (= %v (call &*%f)) (ret %v)))''', 42)

    def test_inlined_data_named_like_a_value(self):
        # Inlining renames the callee's values, not the data its `data` names, however that is spelled.
        self.run_core('''(data %x i32 42)
            (data %y i32 17)
            (fun main#closure1 (ptr i32) (i32)
            (entry ((%x i32)) (= %p (data %x)) (ret %p)))
            (fun main i32 ()
            (entry () (= %y (const i32 1)) (= %f (fn main#closure1)) (= %q (call %f %y))
              (unsafe (= %r (ptr_load %q))) (ret %r)))''', 42)

    def test_shared_storage_leaves_a_function_named_like_the_place(self):
        # The local `&a` shares `&t.a`'s storage: its place operands move there, the function `&a` stays.
        self.run_core('''(type Lin! (struct (pos u32)))
            (type Two! (struct (a Lin!) (b u32)))
            (fun &a u32 ((&mut Lin!)) (entry ((&c Lin!)) (= %p (load &c.pos)) (= %one (const u32 1)) (= %q (add %p %one))
              (= %q2 (copy %q)) (= %u (store &c.pos %q2)) (ret %q)))
            (fun &t.a u32 ((&mut Lin!)) (entry ((&c Lin!)) (= %q (const u32 100)) (ret %q)))
            (fun twice u32 ((&mut Two!)) (locals (&a Lin!) (&b u32))
              (entry ((&t Two!)) (= %v (load &t)) (= (%x %y) (destruct %v Two!)) (= %u1 (store &a %x)) (= %u2 (store &b %y))
                (= %n (call &a &a)) (jmp next %n))
              (next ((%m u32)) (empty &t) (= %x2 (load &a)) (= %y2 (load &b)) (= %w (construct Two! %x2 %y2))
                (= %u (store &t %w)) (ret %m)))
            (fun main i32 () (locals (&z Two!))
              (entry () (= %five (const u32 5)) (= %c (construct Lin! %five)) (= %seven (const u32 7))
                (= %t (construct Two! %c %seven)) (= %u (store &z %t)) (= %r (call twice &z)) (= %q (load &z.a.pos))
                (= %s (add %r %q)) (= %v (load &z)) (= (%x %y) (destruct %v Two!)) (= (%p) (destruct %x Lin!))
                (= %i (int_cast %s i32)) (ret %i)))''', 12)

    def test_a_value_callee_is_not_an_adapter_of_its_name(self):
        # `%f` holds `target`; the adapter named `%f` is not what the call reaches.
        self.run_core('''(type Cur (struct (pos u32)))
            (fun bump u32 ((&mut Cur)) (entry ((&c Cur)) (= %q (const u32 42)) (ret %q)))
            (fun %f (tuple Cur u32) (Cur) (locals (&slot0 Cur))
              (entry ((%a0 Cur)) (= %unit0 (store &slot0 %a0)) (= %result (call bump &slot0)) (= %restored0 (load &slot0))
                (= %out (construct (tuple Cur u32) %restored0 %result)) (ret %out)))
            (fun target (tuple Cur u32) (Cur) (entry ((%a Cur)) (= %k (const u32 17)) (= %out (construct (tuple Cur u32) %a %k)) (ret %out)))
            (fun main i32 ()
              (entry () (= %z (const u32 10)) (= %c (construct Cur %z)) (= %f (fn target)) (= %o (call %f %c))
                (= (%c2 %k) (destruct %o (tuple Cur u32))) (= %p (destruct %c2 Cur)) (= %i (int_cast %k i32)) (ret %i)))''', 17)

    def test_lending_in_place_leaves_a_function_named_like_the_slot(self):
        # The adapter's `&slot` becomes the caller's `%c` when lent in place; the function `&slot.f` stays.
        self.run_core('''(type Cur (struct (pos u32)))
            (fun &slot.f u32 ((&mut Cur)) (entry ((&c Cur)) (= %q (const u32 42)) (ret %q)))
            (fun &%c.f u32 ((&mut Cur)) (entry ((&c Cur)) (= %q (const u32 17)) (ret %q)))
            (fun wrap (tuple Cur u32) (Cur) (locals (&slot Cur))
              (entry ((%a0 Cur)) (= %unit0 (store &slot %a0)) (= %result (call &slot.f &slot)) (= %restored0 (load &slot))
                (= %out (construct (tuple Cur u32) %restored0 %result)) (ret %out)))
            (fun main i32 ()
              (entry () (= %z (const u32 10)) (= %c (construct Cur %z)) (= %o (call wrap %c))
                (= (%c2 %k) (destruct %o (tuple Cur u32))) (= %p (destruct %c2 Cur)) (= %i (int_cast %k i32)) (ret %i)))''', 42)

    def test_block_labels_colliding_after_sanitization(self):
        self.run_core('''(fun main i32 ()
            (entry () (= %c (const bool true)) (jnz %c (a-b) (a_b)))
            (a-b () (= %r (const i32 7)) (ret %r))
            (a_b () (= %r (const i32 9)) (ret %r)))''', 7)

    def test_edge_scratch_and_ssa_names_do_not_collide(self):
        self.run_core('''(fun main i32 ()
            (entry () (= %n (const i32 7)) (jmp edge %n))
            (edge ((%0 i32)) (ret %0)))''', 7)

    def test_struct_fields_with_colliding_spellings(self):
        self.run_core('''(type Pair (struct (x i32) (_x i32)))
            (fun main i32 () (locals (&p Pair))
              (entry () (= %a (const i32 7)) (= %b (const i32 9))
                (= %p (construct Pair %a %b)) (= %u (store &p %p))
                (= %x (load &p.x)) (= %y (load &p._x)) (= %r (add %x %y)) (ret %r)))''', 16)

    def test_enum_variants_with_colliding_spellings(self):
        self.run_core('''(type E (enum (A i32) (_A i32)))
            (fun main i32 ()
              (entry () (= %n (const i32 7)) (= %e (construct_variant E _A %n))
                (switch %e E (A a) (_A b)))
              (a ((%n i32)) (ret %n)) (b ((%n i32)) (ret %n)))''', 7)

    def test_foreign_name_is_not_shadowed_by_local(self):
        self.run_core('''(extern fun entry_x i32 ())
            (fun main i32 () (entry () (= %x (const i32 9))
              (unsafe (= %r (call entry_x))) (ret %r)))''', 7, 'int32_t entry_x(void) { return 7; }')

    def test_foreign_name_is_not_reused_for_specialization(self):
        self.run_core('''(extern fun f0_main i32 ())
            (fun main i32 () (entry () (unsafe (= %r (call f0_main))) (ret %r)))''', 7,
                      'int32_t f0_main(void) { return 7; }')

    def test_foreign_name_is_not_reused_for_typedef(self):
        self.run_core('''(extern fun K_fn i32 ())
            (fun identity i32 (i32) (entry ((%x i32)) (ret %x)))
            (fun main i32 () (entry () (= %f (fn identity)) (= %n (const i32 7))
              (= %a (call %f %n)) (unsafe (= %b (call K_fn))) (= %r (add %a %b)) (ret %r)))''',
                      16, 'int32_t K_fn(void) { return 9; }')

    def test_foreign_adapter_parameters_do_not_hide_callee(self):
        self.run_core('''(extern fun a0 (tuple) (i32))
            (fun main i32 () (entry () (= %f (fn a0)) (= %n (const i32 7))
              (unsafe (= %u (call %f %n))) (= %r (const i32 3)) (ret %r)))''',
                      3, 'void a0(int32_t value) { (void)value; }')

    def test_numeric_block_names_generate_valid_c_identifiers(self):
        self.run_core('''(fun main i32 ()
            (1 () (= %n (const i32 7)) (ret %n)))''', 7)

    def test_preprocessor_names_are_not_used_for_ssa(self):
        self.run_core('''(fun main i32 ()
            (UINT8 () (= %MAX (const i32 7)) (ret %MAX)))''', 7)

    def test_foreign_names_conflicting_with_c_are_diagnosed(self):
        from kursal.sexpr import KursError
        for name, problem in (('for', 'is not a C identifier'), ('not-a-c-name', 'is not a C identifier'),
                              ('KUR_FIELD', 'conflicts'), ('kur_dec_i8', 'conflicts'), ('UINT8_MAX', 'conflicts'),
                              ('main', 'conflicts')):
            with self.subTest(name=name):
                program = parse_program('(extern fun ' + name + ' i32 ()) '
                    '(fun entry i32 () (entry () (= %r (const i32 7)) (ret %r)))')
                checker = check_program(program)
                with self.assertRaisesRegex(KursError, f'^1:1: backend: foreign symbol {name} {problem}'):
                    emit_c(program, checker, 'entry')

    def test_foreign_name_is_not_reused_for_data(self):
        self.run_core('''(extern fun d0_blob i32 ()) (data blob i32 7)
            (fun main i32 () (entry () (= %p (data blob))
              (unsafe (= %a (ptr_load %p)))
              (unsafe (= %b (call d0_blob))) (= %r (add %a %b)) (ret %r)))''',
                      16, 'int32_t d0_blob(void) { return 9; }')

    def test_later_specialization_avoids_earlier_local_name(self):
        self.run_core('''(fun helper i32 () (entry () (= %r (const i32 7)) (ret %r)))
            (fun main i32 () (f1 () (= %helper (const i32 9))
              (= %n (call helper)) (= %r (add %helper %n)) (ret %r)))''', 16)
