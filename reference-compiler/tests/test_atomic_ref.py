"""`AtomicRef`: atomics with no `unsafe`, taking the orderings the raw operations take, and the `Atomic` and
`AtomicInteger` premises and constant structs they rest on."""
import tempfile
import unittest
from pathlib import Path

from kursal.check import check_program
from kursal.infer import InferError
from kursal.lower import LowerError, lower
from kursal.resolve import LIB, resolve
from kursal.sigs import SigError, signatures
from tests.test_constant_runtime import run_with_std
from tests.test_lower import write

ORDERS = {'Relaxed': 'RELAXED', 'Acquire': 'ACQUIRE', 'Release': 'RELEASE', 'AcqRel': 'ACQ_REL', 'SeqCst': 'SEQ_CST'}
PRELUDE = '''use std::arena::Domain!;
use std::atomic::{AtomicRef, RELAXED, ACQUIRE, RELEASE, ACQ_REL, SEQ_CST};
use std::hash::Seed;
'''


def check_with_std(source: str) -> None:
    """Check `source`, a package that depends on the standard library, through the KURS checker."""
    with tempfile.TemporaryDirectory(prefix="kursal-atomic-ref-") as base:
        directory = Path(base)
        write(directory, {"lib.kur": source})
        with (directory / "kur.toml").open("a") as manifest:
            manifest.write(f'[dependencies.std]\npath="{LIB / "std"}"\n')
        resolver = resolve(directory)
        check_program(lower(resolver, signatures(resolver)))


def with_counter(*statements: str) -> str:
    """A program that runs `statements` on `n`, an `AtomicRef[u32, 'k]`, with the domain's context `cx`."""
    body = "\n    ".join(statements)
    return PRELUDE + f'''fn main() -> i32 {{
    let mut exists 'k. cx = Domain!::new(Seed::new(1u64, 2u64));
    let n = AtomicRef::new(&mut cx, 7u32);
    {body}
    Dispose::dispose(cx);
    0i32
}}'''


@unittest.skipUnless((LIB / "std" / "kur.toml").exists(), "needs the standard library")
class AtomicRefTests(unittest.TestCase):
    def test_each_operation_takes_the_orderings_the_raw_one_takes(self):
        allowed = {
            'load': ({'Relaxed', 'Acquire', 'SeqCst'}, 'let v = n.load(&cx, {});'),
            'store': ({'Relaxed', 'Release', 'SeqCst'}, 'n.store(&cx, 9u32, {});'),
            'swap': (set(ORDERS), 'let v = n.swap(&cx, 9u32, {});'),
            'fetch_add': (set(ORDERS), 'let v = n.fetch_add(&cx, 1u32, {});'),
        }
        for op, (orders, statement) in allowed.items():
            with self.subTest(op=op):
                check_with_std(with_counter(*(statement.format(ORDERS[o]) for o in sorted(orders))))
            for order in set(ORDERS) - orders:
                with self.subTest(op=op, order=order), self.assertRaisesRegex(InferError, f'no instance of .*{order}'):
                    check_with_std(with_counter(statement.format(ORDERS[order])))

    def test_compare_exchange_takes_the_pairs_the_raw_one_takes(self):
        allowed = {'Relaxed': {'Relaxed'}, 'Acquire': {'Relaxed', 'Acquire'}, 'Release': {'Relaxed'},
                   'AcqRel': {'Relaxed', 'Acquire'}, 'SeqCst': {'Relaxed', 'Acquire', 'SeqCst'}}
        statement = 'let (v{0}, ok{0}) = n.compare_exchange(&cx, 7u32, 9u32, {1}, {2});'
        pairs = [(s, f) for s in ORDERS for f in allowed[s]]
        check_with_std(with_counter(*(statement.format(i, ORDERS[s], ORDERS[f]) for i, (s, f) in enumerate(pairs))))
        for success, failure in (('Relaxed', 'Acquire'), ('Release', 'Release'), ('Acquire', 'SeqCst'), ('SeqCst', 'AcqRel')):
            with self.subTest(success=success, failure=failure), self.assertRaisesRegex(InferError, 'no instance of ExchangeOrder'):
                check_with_std(with_counter(statement.format(0, ORDERS[success], ORDERS[failure])))

    def test_results_and_updates(self):
        self.assertEqual(run_with_std(PRELUDE + '''fn main() -> i32 {
            let mut exists 'k. cx = Domain!::new(Seed::new(1u64, 2u64));
            let n = AtomicRef::new(&mut cx, 5u32);
            let flag = AtomicRef::new(&mut cx, false);
            n.store(&cx, 7u32, RELEASE);
            let old = n.fetch_add(&cx, 3u32, ACQ_REL);
            let (seen, swapped) = n.compare_exchange(&cx, 10u32, 20u32, SEQ_CST, ACQUIRE);
            let (missed, failed) = n.compare_exchange(&cx, 10u32, 30u32, ACQUIRE, RELAXED);
            let was = flag.swap(&cx, true, RELAXED);
            let masked = n.fetch_and(&cx, 6u32, RELAXED);
            let v = n.load(&cx, ACQUIRE);
            Dispose::dispose(cx);
            if old == 7u32 && seen == 10u32 && swapped && missed == 20u32 && !failed && !was && masked == 20u32 && v == 4u32 {
                7i32
            } else { 1i32 }
        }'''), 7)

    def test_the_value_is_an_integer_bool_or_raw_pointer(self):
        with self.assertRaisesRegex(InferError, r'no instance of Atomic\[P\]: an integer, bool or raw pointer is needed'):
            check_with_std(with_counter('let p = AtomicRef::new(&mut cx, P.{ a: 1u32 });').replace('fn main()', 'struct P { a: u32 }\nfn main()'))
        with self.assertRaisesRegex(InferError, r'no instance of AtomicInteger\[bool\]: an integer is needed'):
            check_with_std(with_counter('let f = AtomicRef::new(&mut cx, false);', 'let v = f.fetch_add(&cx, true, RELAXED);'))

    def test_every_access_needs_a_token_of_the_domain(self):
        with self.assertRaisesRegex(InferError, "brand mismatch: 'static and 'k"):
            check_with_std(PRELUDE + "forall 'k.\nfn peek(n: AtomicRef[u32, 'k]) -> u32 { n.load(&(), RELAXED) }\nfn main() -> i32 { 0i32 }\n")


class AtomicPremiseTests(unittest.TestCase):
    def check(self, source: str) -> None:
        with tempfile.TemporaryDirectory(prefix="kursal-atomic-premise-") as base:
            directory = Path(base)
            write(directory, {"lib.kur": source + "\nfn main() -> i32 { 0i32 }\n"}, core=True)
            resolver = resolve(directory)
            check_program(lower(resolver, signatures(resolver)))

    def test_a_type_parameter_takes_atomics_under_its_premise(self):
        self.check('''forall T where AtomicInteger[T].
            unsafe fn bump(p: *T, by: T) -> T { unsafe p.fetch_add(by, core::atomic::Ordering::Relaxed) }
            forall T where Atomic[T].
            unsafe fn get(p: *T) -> T { unsafe p.atomic_load(core::atomic::Ordering::Acquire) }
            unsafe fn use_both(p: *u64, q: *bool) -> u64 { let flag = unsafe get(q); unsafe bump(p, 1u64) }''')

    def test_without_the_premise_a_type_parameter_takes_none(self):
        for premise, op, message in (('', 'p.atomic_load(core::atomic::Ordering::Relaxed)', 'or to a T with Atomic'),
                                     ('where Atomic[T]', 'p.fetch_add(x, core::atomic::Ordering::Relaxed)', 'or to a T with AtomicInteger')):
            with self.subTest(premise=premise), self.assertRaisesRegex(LowerError, message):
                self.check(f'forall T {premise}.\nunsafe fn f(p: *T, x: T) -> T {{ unsafe {op} }}')

    def test_no_type_declaration_takes_the_premise(self):
        with self.assertRaisesRegex(SigError, 'Atomic is a premise of functions and instances, not of a type declaration'):
            self.check('forall T where Atomic[T].\nstruct P { a: T }')

    def test_a_constant_struct_is_fieldless_and_has_no_parameters(self):
        self.check('exposed struct Unit {}\nconst U: Unit = Unit.{};\nfn take(u: Unit) -> u32 { 7u32 }\nfn f() -> u32 { take(U) }')
        for source in ('struct P { a: u32 }\nconst X: P = P.{ a: 1u32 };', 'forall T. struct P {}\nconst X: P[u32] = P.{};'):
            with self.subTest(source=source), self.assertRaisesRegex(SigError, 'a constant struct has no fields and no type parameters'):
                self.check(source)


if __name__ == "__main__":
    unittest.main()
