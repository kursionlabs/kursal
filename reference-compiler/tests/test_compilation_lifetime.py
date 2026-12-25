"""A compilation owns its interned types and the caches built on them (`core.new_compilation`): starting the
next one releases them, and the module constants stay the interned values."""

import gc
import tempfile
import unittest
from pathlib import Path

from kursal import core as C
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.entry import ARGV, I32
from kursal.infer import CONSTANTS
from kursal.kurs import parse_program, write_program
from kursal.lower import lower
from kursal.mangle import BRAND
from kursal.resolve import resolve
from kursal.sigs import signatures
from kursal.unify import Meta
from tests.test_lower import write

GENERIC = '''forall T. exposed struct Pair { a: T, b: T }
forall T where Copy[T]. fn first(p: Pair[T]) -> T { p.a }
fn main() -> i32 { let p = Pair.{ a: 1u32, b: 2u32 }; let q = Pair.{ a: 3i32, b: 4i32 }; first(p) as i32 + first(q) }
'''
OTHER = '''forall T. exposed struct Boxed { v: T }
forall T where Copy[T]. fn open(b: Boxed[T]) -> T { b.v }
fn main() -> i32 { open(Boxed.{ v: (1u8, 2u16) }).0 as i32 }
'''
FAILING = '''forall T. exposed struct Pair { a: T, b: T }
fn main() -> i32 { let p = Pair.{ a: 1u32, b: true }; 0i32 }
'''


def live_metas() -> int:
    gc.collect()
    return sum(1 for o in gc.get_objects() if isinstance(o, Meta))


class CompilationLifetimeTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.count = 0

    def package(self, source: str) -> Path:
        self.count += 1
        root = Path(self.directory.name) / f"p{self.count}"
        root.mkdir()
        write(root, {"lib.kur": source})
        return root

    def c_of(self, source: str) -> str:
        resolver = resolve(self.package(source))
        program = lower(resolver, signatures(resolver))
        return emit_c(program, check_program(program), program.entry)

    def test_repeated_compilations_keep_a_bounded_population(self):
        sizes = []
        for _ in range(3):
            self.c_of(GENERIC)
            sizes.append(len(C._MADE))
            self.assertGreater(live_metas(), 0)
            C.new_compilation()
            self.assertEqual(live_metas(), 0)
        self.assertEqual(sizes[0], sizes[1])
        self.assertEqual(sizes[1], sizes[2])

    def test_a_failed_compilation_releases_its_inference_variables(self):
        with self.assertRaises(Exception):
            self.c_of(FAILING)
        self.c_of(GENERIC)
        C.new_compilation()
        self.assertEqual(live_metas(), 0)

    def test_repeated_kurs_compilations_keep_a_bounded_population(self):
        resolver = resolve(self.package(GENERIC))
        lowered = lower(resolver, signatures(resolver))
        text, entry = write_program(lowered), lowered.entry
        sizes = []
        for _ in range(3):
            program = parse_program(text)
            emit_c(program, check_program(program), entry)
            sizes.append(len(C._MADE))
        self.assertEqual(sizes[0], sizes[1])
        self.assertEqual(sizes[1], sizes[2])

    def test_module_constants_stay_interned(self):
        self.c_of(GENERIC)
        C.new_compilation()
        self.assertIs(C.Prim("u32"), C.U32)
        self.assertIs(C.Prim("usize"), C.USIZE)
        self.assertIs(C.Prim("bool"), C.BOOL)
        self.assertIs(C.Tuple(()), C.UNIT)
        self.assertIs(C.Prim("i32"), I32)
        self.assertIs(C.Ptr(C.Ptr(C.Prim("u8"))), ARGV)
        self.assertIs(C.Skolem("_"), BRAND)
        self.assertIs(C.Never(), CONSTANTS["!"])

    def test_a_compilation_is_the_same_after_another(self):
        first = self.c_of(GENERIC)
        self.c_of(OTHER)
        self.assertEqual(self.c_of(GENERIC), first)


if __name__ == "__main__":
    unittest.main()
