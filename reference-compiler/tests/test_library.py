"""The standard library: every package lowers, passes the core checker, and becomes C that compiles."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from kursal import core as C
from kursal.cc import FLAGS, c_compiler
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.lower import lower
from kursal.resolve import LIB, resolve
from kursal.sigs import signatures
from kursal.types import children, free_names

PACKAGES = ("core", "alloc", "libc", "std", "toml")

# Types with a raw pointer to a value of a type parameter that carry no marker, and why none is owed
# (`lib/std/CONTRACTS.md`, section 0.5).
UNMARKED = {
    "core::mem::Ref": "a view of a domain's memory: owns nothing",
    "core::slice::Slice": "a view of a domain's memory: owns nothing",
    "core::sync::Mutex": "a Copy handle: the value in its cell is owed by the one Guarded!",
    "alloc::atomic::AtomicRef": "a view of a domain's memory, like a Ref: owns nothing",
    "alloc::collections::hashmap_impl::Table": "pointers into a map's table, owned by the HashMapIn! or DrainIn! that carries the marker",
}


class LibraryTests(unittest.TestCase):
    def test_every_package_compiles_to_c(self):
        sys.setrecursionlimit(20000)
        with tempfile.TemporaryDirectory(prefix="kursal-library-") as base:
            for name in PACKAGES:
                with self.subTest(package=name):
                    resolver = resolve(LIB / name)
                    program = lower(resolver, signatures(resolver))
                    c_file = Path(base) / f"{name}.c"
                    c_file.write_text(emit_c(program, check_program(program)))
                    built = subprocess.run([c_compiler(), *FLAGS, "-fsyntax-only", str(c_file)], capture_output=True, text=True)
                    self.assertEqual(built.returncode, 0, built.stderr[:500])

    def test_every_holder_behind_a_pointer_carries_a_marker(self):
        # The ownership-cycle check does not look through a pointer, so a type that owns or owes a value
        # behind one carries `Ownership` or `Obligation` for it, or an `Allocation!`, which does. A view
        # or handle owns nothing; each is listed in UNMARKED with the reason.
        sys.setrecursionlimit(20000)

        def nodes(ty: C.Type):
            yield ty
            for child in children(ty):
                yield from nodes(child)

        found = set()
        for name in PACKAGES:
            for decl in signatures(resolve(LIB / name)).types.values():
                params = {p.name for p in decl.params if p.kind != C.BRAND}
                if not any(isinstance(t, (C.Ptr, C.NonNull)) and free_names(t.inner) & params for t in nodes(decl.body)):
                    continue
                if any(isinstance(t, (C.Obligation, C.Ownership))
                       or isinstance(t, C.Named) and t.name == "alloc::owned::Allocation!" for t in nodes(decl.body)):
                    continue
                found.add(decl.name)
        self.assertEqual(found, set(UNMARKED))


if __name__ == "__main__":
    unittest.main()
