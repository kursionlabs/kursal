"""Exercise capture lifetime and lifted closure calls through generated C."""
import re
import tempfile
import unittest
from pathlib import Path

from kursal import core as C
from kursal.cgen import emit_c
from kursal.infer import InferError
from kursal.check import check_program
from kursal.lower import lower
from kursal.placeflow import OwnershipError
from kursal.resolve import resolve
from kursal.sexpr import KursError
from kursal.sigs import signatures
from tests.test_lower import write, compile_and_run


# `add(n, bump(@n))` reads 1, then bumps (12); `add(bump(@m), m)` bumps first (22); the shared closure
# copies x (1) before the lent one adds 5 (r = 1, x = 6: 16); a field read and a lend of it (12); a lent
# closure's captures kept across a later operand that branches, shared (12) and lending a place (2 and
# z = 6: 26), and beside a plain read before it (112). 212 in all.
OPERAND_ORDER = """fn add(a: u32, b: u32) -> u32 { a * 10u32 + b }
fn bump(@x: u32) -> u32 { x = x + 1u32; x }
fn both(@f: closure(u32) -> (), &g: closure() -> u32) -> u32 { f(5u32); g() }
fn run(&f: closure() -> u32, n: u32) -> u32 { f() * 10u32 + n }
fn runm(@f: closure() -> (), n: u32) -> u32 { f(); n }
fn mix(&f: closure() -> u32, a: u32, b: u32) -> u32 { f() * 100u32 + a * 10u32 + b }
exposed struct Pair { a: u32, b: u32 }
fn field(@p: Pair) -> u32 { add(p.a, bump(@p.a)) }
fn main() -> i32 {
    var n = 1u32;
    let a = add(n, bump(@n));
    var m = 1u32;
    let b = add(bump(@m), m);
    var x = 1u32;
    let r = both(@|i| { x = x + i; }, &|| x);
    var p = Pair.{ a: 1u32, b: 0u32 };
    let d = field(@p);
    var y = 1u32;
    let e = run(&|| y, if true { bump(@y) } else { 0u32 });
    var z = 5u32;
    var w = 1u32;
    let g = runm(@|| { z = z + 1u32; }, if true { bump(@w) } else { 0u32 });
    var v = 1u32;
    let h = mix(&|| v, v, if true { bump(@v) } else { 0u32 });
    (a + b + r * 10u32 + x + d + e + g * 10u32 + z + h) as i32
}
"""


class ClosureBoundaryTests(unittest.TestCase):
    def run_source(self, source: str, expected: int) -> C.Program:
        with tempfile.TemporaryDirectory(prefix="kursal-closure-boundary-") as base:
            directory = Path(base)
            write(directory, {"lib.kur": source})
            resolver = resolve(directory)
            sigs = signatures(resolver)
            program = lower(resolver, sigs)
            checker = check_program(program)
            entry = program.entry
            path = directory / "program.c"
            path.write_text(emit_c(program, checker, entry))
            self.assertEqual(compile_and_run(path, directory / "program"), expected)
            return program

    APPLY = "fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\n"

    def test_capture_is_snapshot(self):
        # The closure is built, holding a copy of n, before the next argument assigns n.
        self.run_source(self.APPLY + '''fn main() -> i32 {
            var n = 3u32;
            (apply(|x: u32| n + x, { n = 10; 2 }) as i32)
        }''', 5)

    def test_a_closure_neither_assigns_nor_lends_what_it_captures(self):
        # The closure holds a copy, so a change would reach the copy alone.
        with self.assertRaisesRegex(InferError, "4:32: n is captured, and a body cannot assign what it captures; "
                                                "assign it outside, lend the closure to the call, or give a "
                                                "closure a place parameter for it$"):
            self.run_source(self.APPLY + '''fn main() -> i32 {
            var n = 3u32;
            ((apply(|x: u32| { n = n + x; n }, 2) + n) as i32)
        }''', 0)

    def test_a_capturing_closure_is_written_where_it_is_passed(self):
        for bound in ("let f = |x: u32| x + n;", "let f = &|x: u32| x + n;"):
            with self.subTest(bound=bound), self.assertRaises(InferError):
                self.run_source(f'''fn main() -> i32 {{
                let n = 3u32;
                {bound}
                0
            }}''', 0)
        self.run_source(self.APPLY + '''fn main() -> i32 {
            let f = |x: u32| x + 1u32;
            (apply(f, 4) as i32)
        }''', 5)

    def test_nested_capture_preserves_binding_identity(self):
        self.run_source(self.APPLY + '''fn main() -> i32 {
            let n = 3u32;
            (apply(|x: u32| {
                let inner = apply(|y: u32| n + x + y, 2);
                let n = 100u32;
                inner + n
            }, 4) as i32)
        }''', 109)

    def test_linear_environment_consumed_once(self):
        prefix = '''exposed struct Token! { n: u32 }
        fn main() -> i32 {
            let token = Token!.{ n: 7u32 };
        '''
        self.run_source(self.APPLY + prefix + '(apply(|x: u32| { let { n } = token; n + x }, 2) as i32) }', 9)
        # A closure passed by value is called once: `twice` calls it a second time after the first
        # consumed it.
        with self.assertRaisesRegex(OwnershipError, "value 'f' has been moved"):
            self.run_source('fn twice(f: closure(u32) -> u32) -> u32 { let a = f(2); a + f(3) }\n' + prefix +
                            '(twice(|x: u32| { let { n } = token; n + x }) as i32) }', 19)

    def test_lifted_place_parameter_follows_environment(self):
        program = self.run_source('''
        forall Env. fn invoke(f: closure[Env](@_: u32) -> u32, @x: u32) -> u32 { f(@x) }
        fn main() -> i32 {
            let increment = 4u32;
            var n = 3u32;
            let result = invoke(|@x: u32| { x = x + increment; x }, @n);
            ((result + n) as i32)
        }''', 14)
        # The test package's own, not the closures of core it depends on.
        lifted = [f for name, f in program.funs.items() if name.startswith('t::') and '#closure' in name]
        self.assertEqual(len(lifted), 1)
        self.assertEqual(lifted[0].places, frozenset({1}))

    def test_enclosing_generic_brand_is_lifted(self):
        self.run_source(self.APPLY + '''forall 'a. fn use_brand(w: core::cap::Brand['a]) -> u32 {
            apply(|n: u32| { let witness = w; n + 1u32 }, 4)
        }
        fn main() -> i32 {
            let exists 'a. witness = core::cap::fresh();
            (use_brand(witness) as i32)
        }''', 5)

    def test_block_local_brand_capture_is_rejected(self):
        with self.assertRaisesRegex(KursError, 'block-local brand'):
            self.run_source(self.APPLY + '''fn main() -> i32 {
                let exists 'a. witness = core::cap::fresh();
                (apply(|n: u32| { let w = witness; n }, 4) as i32)
            }''', 4)

    LENT = """forall R. fn run(&f: closure() -> R) -> R { f() }
forall R. fn runm(@f: closure() -> R) -> R { f() }
forall 'a. fn weigh(w: core::cap::Brand['a], n: u32) -> u32 { n + core::mem::sizeof[core::cap::Brand['a]]() as u32 }
"""

    def test_lent_closure_names_block_local_brand(self):
        # A lent closure lives only for its call, so its code takes the brand opened here as a parameter.
        self.run_source(self.LENT + '''fn main() -> i32 {
            let exists 'a. witness = core::cap::fresh();
            var n = 7u32;
            let m = runm(@|| { n = weigh(witness, n) + 1u32; n });
            let k = run(&|| { let w: core::cap::Brand['a] = witness; weigh(w, 30u32) });
            (n + m + k) as i32
        }''', 46)

    def test_nested_lent_closures_name_brands_of_each_block(self):
        self.run_source(self.LENT + '''fn main() -> i32 {
            let exists 'a. outer = core::cap::fresh();
            var total = 0u32;
            var i = 0u32;
            while i < 3u32 {
                let exists 'b. each = core::cap::fresh();
                total = total + runm(@|| {
                    let exists 'c. inner = core::cap::fresh();
                    run(&|| weigh(outer, weigh(each, weigh(inner, i))))
                });
                i = i + 1u32;
            }
            total as i32
        }''', 3)

    def test_by_value_closure_still_cannot_name_block_local_brand(self):
        from kursal.lower import LowerError
        with self.assertRaisesRegex(LowerError, 'block-local brand'):
            self.run_source(self.LENT + '''forall R. fn take(f: closure() -> R) -> R { f() }
            fn main() -> i32 {
                let exists 'a. witness = core::cap::fresh();
                (take(|| weigh(witness, 1u32)) as i32)
            }''', 1)

    def test_type_only_outer_brand_in_closure_is_rejected_upstream(self):
        from kursal.lower import LowerError
        with self.assertRaisesRegex(LowerError, 'block-local brand'):
            self.run_source('''fn main() -> i32 {
                let exists 'a. witness = core::cap::fresh();
                let f = || core::mem::sizeof[(u32, core::cap::Brand['a])]();
                (f() as i32)
            }''', 0)

    def test_malformed_structural_closures_are_rejected_upstream(self):
        from kursal.infer import InferError
        cases = [
            ('code: fn(u32) -> u32', 'code: code'),
            ('code: fn(u32) -> u32, env: u32', 'code: code, env: 4u32'),
            ('env: u32, code: fn(u32) -> u32, extra: u32',
             'env: 4u32, code: code, extra: 5u32'),
            ('env: bool, code: fn(u32) -> u32', 'env: true, code: code'),
        ]
        for fields, values in cases:
            with self.subTest(fields=fields), self.assertRaisesRegex(InferError, 'closure|type mismatch'):
                self.run_source('''exposed struct Callable { ''' + fields + ''' }
                    fn code(env: u32) -> u32 { env }
                    fn main() -> i32 {
                        let f = Callable.{ ''' + values + ''' };
                        (f() as i32)
                    }''', 4)

    def test_canonical_structural_closure_runs(self):
        self.run_source('''exposed struct Callable { env: u32, code: fn(u32) -> u32 }
            fn code(env: u32) -> u32 { env + 1u32 }
            fn main() -> i32 {
                let f = Callable.{ env: 4u32, code: code };
                (f() as i32)
            }''', 5)

    def test_invalid_closure_code_parameter_modes(self):
        from kursal.infer import InferError
        cases = [
            ('fn() -> u32', 'fn code() -> u32 { 4u32 }'),
            ('fn(@_: u32) -> u32', 'fn code(@env: u32) -> u32 { env }'),
        ]
        for ty, function in cases:
            with self.subTest(ty=ty), self.assertRaisesRegex(InferError, 'closure'):
                self.run_source('exposed struct Callable { env: u32, code: ' + ty + ' }\n' + function + '''
                    fn main() -> i32 {
                        let code_value = code;
                        let f = Callable.{ env: 4u32, code: code_value };
                        (f() as i32)
                    }''', 4)

    def test_type_only_generic_brand_in_closure_runs(self):
        self.run_source('''forall 'a. fn measure(w: core::cap::Brand['a]) -> usize {
                let f = || core::mem::sizeof[(u32, core::cap::Brand['a])]();
                f()
            }
            fn main() -> i32 {
                let exists 'a. witness = core::cap::fresh();
                if measure(witness) == core::mem::sizeof[(u32, core::cap::Brand['a])]() { 7i32 } else { 1i32 }
            }''', 7)

    def test_brand_opened_inside_closure_runs(self):
        self.run_source('''fn main() -> i32 {
                let f = || {
                    let exists 'a. witness = core::cap::fresh();
                    let size = core::mem::sizeof[(u32, core::cap::Brand['a])]();
                    if size == core::mem::sizeof[(u32, core::cap::Brand['a])]() { 7i32 } else { 1i32 }
                };
                f()
            }''', 7)

    def test_type_only_outer_brand_in_foreach_is_rejected_upstream(self):
        from kursal.lower import LowerError
        with self.assertRaisesRegex(LowerError, 'block-local brand'):
            self.run_source('''fn main() -> i32 {
                let exists 'a. witness = core::cap::fresh();
                let parts = foreach item of (1u32, 2u32) {
                    let size = core::mem::sizeof[(u32, core::cap::Brand['a])]();
                    item
                };
                let (x, y) = parts;
                ((x + y) as i32)
            }''', 3)

    FIELDS = """exposed struct Counter { n: u32 }
impl Counter { fn tick(@self) -> u32 { self.n = self.n + 1u32; self.n } }
exposed struct Pair { left: Counter, right: Counter }
fn with(@c: Counter, @f: closure(u32) -> ()) { c.@tick(); f(1u32); }
fn withr(&c: Counter, &f: closure() -> u32) -> u32 { c.n + f() }
forall R. fn runm(@f: closure() -> R) -> R { f() }
fn pair() -> Pair { Pair.{ left: Counter.{ n: 3u32 }, right: Counter.{ n: 4u32 } } }
"""

    def test_lent_closure_captures_the_fields_its_body_uses(self):
        # The closure captures `p.right`, not `p`, so the call may lend `p.left` beside it.
        self.run_source(self.FIELDS + '''fn main() -> i32 {
            var p = pair();
            with(@p.left, @|i| { p.right.n = p.right.n + i; p.right.@tick(); });
            (p.left.n * 10u32 + p.right.n) as i32
        }''', 46)
        # Read only and Copy, `p.right.n` is captured by value beside a shared lend of `p.left`.
        self.run_source(self.FIELDS + '''fn main() -> i32 {
            let p = pair();
            withr(&p.left, &|| -> u32 { p.right.n * 2u32 }) as i32
        }''', 11)
        # A tuple's components, and a nested closure that reaches `t.1` through the outer one.
        self.run_source(self.FIELDS + '''fn main() -> i32 {
            var t = (Counter.{ n: 0u32 }, Counter.{ n: 5u32 });
            with(@t.0, @|i| { let r = runm(@|| -> u32 { t.1.@tick() }); });
            (t.0.n * 10u32 + t.1.n) as i32
        }''', 16)

    def test_lent_closure_fields_still_overlap_what_the_call_lends(self):
        cases = (
            ("@|i| { p.left.n = p.left.n + i; }", "'p.left.n' overlaps another place the same call lends"),
            ("@|i| { touch(@p); }", "'p' overlaps another place the same call lends"),
        )
        for closure, message in cases:
            with self.subTest(closure=closure), self.assertRaisesRegex(KursError, message):
                self.run_source(self.FIELDS + 'fn touch(@p: Pair) {}\nfn main() -> i32 {\n'
                                '            var p = pair();\n'
                                f'            with(@p.left, {closure});\n'
                                '            0i32\n        }', 0)

    def test_operands_are_evaluated_left_to_right(self):
        # A read and a lend of one place in the same call need no binding: the operands run in order, and a
        # closure copies a `Copy` capture it only reads when it is made.
        self.run_source(OPERAND_ORDER, 212)

    def test_a_message_names_a_field_capture_by_its_path(self):
        # A part a lent closure captures is named by its variable and its whole field path, not by the
        # variable alone, nor by the variable and the steps under the part.
        tokens = ("exposed struct Tok! { id: u32 }\nexposed struct Two! { a: Tok!, b: Tok! }\n"
                  "fn mk() -> Two! { Two!.{ a: Tok!.{ id: 1u32 }, b: Tok!.{ id: 2u32 } } }\n"
                  "fn bump(@x: Tok!, @f: closure() -> ()) { x.id = x.id + 1u32; f(); }\n"
                  "fn rd(@t: Two!, &f: closure() -> u32) -> u32 { f() }\n"
                  "fn two(@f: closure() -> (), &g: closure() -> u32) -> u32 { f(); g() }\n"
                  "fn kill(t: Two!) -> u32 { let { a, b } = t; let { id: x } = a; let { id: y } = b; x + y }\n")
        cases = (
            ("var t = mk(); bump(@t.a, @|| { let x = t.b; let { id } = x; }); kill(t) as i32",
             "lent value 't.b' must be restored before return"),
            ("var p = pair(); runm(@|| { p.right.n = 9u32; with(@p.right, @|i| { p.right.n = i; }); }); "
             "p.right.n as i32", "'p.right.n' overlaps another place the same call lends"),
        )
        for body, message in cases:
            with self.subTest(body=body), self.assertRaisesRegex(KursError, re.escape(message)):
                self.run_source(self.FIELDS + tokens + f"fn main() -> i32 {{ {body} }}", 0)

    def test_a_closure_that_takes_a_capture_whole_inside_a_lent_closure(self):
        # A by-value closure or foreach body takes the variable whole, so the lent closure around it
        # captures it whole too, beside the field paths its own body uses.
        takes = ("forall R. fn run(&f: closure() -> R) -> R { f() }\n"
                 "forall R. fn take(f: closure() -> R) -> R { f() }\n")
        self.run_source(self.FIELDS + takes + '''fn main() -> i32 {
            let p = pair();
            run(&|| take(|| p.right.n)) as i32
        }''', 4)
        self.run_source(self.FIELDS + takes + '''fn main() -> i32 {
            let p = pair();
            run(&|| p.left.n + take(|| p.right.n)) as i32
        }''', 7)
        self.run_source(self.FIELDS + takes + '''fn main() -> i32 {
            let p = pair();
            let s = run(&|| {
                let (u, v) = foreach item of (1u32, 2u32) { (item, p.right.n) };
                let (a, x) = u;
                let (b, y) = v;
                a + b + x + y
            });
            s as i32
        }''', 11)
        with self.assertRaisesRegex(KursError, "'p' overlaps another place the same call lends"):
            self.run_source(self.FIELDS + takes + '''fn main() -> i32 {
            var p = pair();
            with(@p.left, @|i| { p.right.n = take(|| p.right.n) + i; });
            0i32
        }''', 0)
