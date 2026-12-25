"""A compilation owns its interned types and the caches built on them (`core.new_compilation`): starting the
next one, at `resolve` or at `parse_program`, releases them, and the module constants stay the interned
values."""

import gc
import tempfile
import unittest
import weakref
from pathlib import Path

from kursal import core as C
from kursal import mangle, types
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.entry import ARGV, I32
from kursal.infer import CONSTANTS, InferError
from kursal.kurs import parse_program, write_program
from kursal.lower import lower
from kursal.mangle import BRAND
from kursal.resolve import resolve
from kursal.sigs import signatures
from kursal.unify import Meta
from tests.test_lower import write


def generic(name: str) -> str:
    """A program with a generic struct `name`, a package type and specializations to mangle."""
    return f'''forall T. exposed struct {name} {{ a: T, b: T }}
forall 'a. exposed struct Tag {{ n: u32 }}
forall T where Copy[T]. fn first(p: {name}[T]) -> T {{ p.a }}
fn keep(t: exists 'a. Tag['a]) -> exists 'a. Tag['a] {{ t }}
fn main() -> i32 {{ let p = {name}.{{ a: 1u32, b: 2u32 }}; let q = {name}.{{ a: 3i32, b: 4i32 }}; first(p) as i32 + first(q) }}
'''


OTHER = '''forall T. exposed struct Boxed { v: T }
forall T where Copy[T]. fn open(b: Boxed[T]) -> T { b.v }
fn main() -> i32 { open(Boxed.{ v: (1u8, 2u16) }).0 as i32 }
'''
FAILING = '''forall T. exposed struct Pair { a: T, b: T }
fn main() -> i32 { let p = Pair.{ a: 1u32, b: true }; 0i32 }
'''


def metas() -> list:
    """Weak references to the current compilation's inference variables."""
    return [weakref.ref(t) for t in C._MADE if isinstance(t, Meta)]


def released(refs: list) -> bool:
    gc.collect()
    return all(r() is None for r in refs)


def caches() -> dict[str, dict]:
    """The caches keyed by interned values, named here rather than found through `core`'s registry, so that
    one left out of it is noticed."""
    return {"free names": types._FREE, "skolems": types._SKOLEMS, "package binders": types._EXISTS,
            "unbranded": mangle._UNBRANDED, "numbers": mangle._NUMBERS, "numbered": mangle._NUMBERED,
            "argument keys": mangle._ARGUMENT_KEYS}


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

    def lowered(self, source: str):
        resolver = resolve(self.package(source))
        return lower(resolver, signatures(resolver))

    def c_of(self, source: str) -> str:
        program = self.lowered(source)
        return emit_c(program, check_program(program), program.entry)

    def test_a_compilation_releases_the_last_ones_inference_variables(self):
        self.c_of(generic("Pair"))
        before = metas()
        self.assertTrue(before)
        self.c_of(OTHER)
        self.assertTrue(released(before))

    def test_a_failed_compilation_releases_its_inference_variables(self):
        with self.assertRaises(InferError):
            self.c_of(FAILING)
        before = metas()
        self.assertTrue(before)
        self.c_of(OTHER)
        self.assertTrue(released(before))

    def test_reading_kurs_starts_a_compilation(self):
        # Programs whose types differ by name: a cache or interned value kept from one would add up.
        texts, entries = [], []
        for name in ("PairA", "PairB", "PairC", "PairD"):
            program = self.lowered(generic(name))
            texts.append(write_program(program))
            entries.append(program.entry)
        sizes = []
        for text, entry in zip(texts, entries):
            program = parse_program(text)
            emit_c(program, check_program(program), entry)
            sizes.append((len(C._MADE), {name: len(cache) for name, cache in caches().items()}))
        self.assertEqual(sizes[1:], sizes[:-1])

    def test_an_empty_compilation_keeps_only_the_permanent_types(self):
        self.c_of(generic("Pair"))
        self.assertEqual([name for name, cache in caches().items() if not cache], [])
        parse_program("")
        self.assertEqual(set(C._MADE), set(C._PERMANENT))
        self.assertEqual([name for name, cache in caches().items() if cache], [])

    def test_module_constants_stay_interned(self):
        self.c_of(generic("Pair"))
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
        first = self.c_of(generic("Pair"))
        self.c_of(OTHER)
        self.assertEqual(self.c_of(generic("Pair")), first)


if __name__ == "__main__":
    unittest.main()
