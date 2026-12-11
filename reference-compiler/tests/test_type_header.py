"""A type header: the C definitions of chosen types, for C and assembly that use their fields by name
(`cgen.type_header`, `python3 -m kursal --type-header`)."""

import os
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path

from kursal import core as C
from kursal.__main__ import main
from kursal.cc import FLAGS, c_compiler
from kursal.cgen import emit_c, type_header
from kursal.check import check_program
from kursal.kurs import parse_program
from kursal.sexpr import KursError

SOURCE = """
(type Segment (struct (base usize) (limit u32)))
(type Opt (forall (T) () (enum (None (tuple)) (Some T))))
(type Registers (struct (rax usize) (code Segment) (spill (array u32 4)) (next (ptr Registers)) (saved (Opt u32))
  (handler (fn (unsafe) (u32) u32))))
(type Mode (enum (User u32) (Kernel (tuple)) (Halted Segment)))
(type Pair (tuple u8 i16))
(type (in (module 0) abstract) Hidden (struct (x u32)))
(type (in (module 0) (exposed (module 0))) Within (struct (x u32)))
(type Empty (struct))
(type Box (forall (T) () (struct (t T))))
(type Maybe (enum (None (tuple)) (Some (non_null u8))))
"""

HEADER = """#ifndef KURSAL_TYPES_H
#define KURSAL_TYPES_H
#include <stddef.h>
#include <stdint.h>
typedef struct K_Registers K_Registers;
typedef struct K_Segment K_Segment;
typedef struct K_array K_array;
typedef struct K_Opt K_Opt;
typedef struct K_Mode K_Mode;
struct K_Segment { uintptr_t f_base; uint32_t f_limit; };
struct K_array { uint32_t items[4]; };
struct K_Opt { uint32_t tag; union { uint32_t v_Some; } payload; };
typedef uint32_t (*K_fn)(uint32_t);
struct K_Registers { uintptr_t f_rax; K_Segment f_code; K_array f_spill; K_Registers* f_next; K_Opt f_saved; K_fn f_handler; };
struct K_Mode { uint32_t tag; union { uint32_t v_User; K_Segment v_Halted; } payload; };
#endif
"""


class TypeHeaderTests(unittest.TestCase):
    def test_the_definitions_of_the_chosen_types_and_of_what_they_need(self):
        """The chosen types and the types their fields need, each defined as the program's C defines it,
        and nothing else of the program."""
        program = parse_program(SOURCE)
        header = type_header(program, check_program(program), ["Registers", "Mode"])
        self.assertEqual(header, HEADER)
        program.externs["probe"] = C.Extern("probe", C.U32, (C.Named("Registers"), C.Named("Mode")))
        whole = emit_c(program, check_program(program)).splitlines()
        for line in header.splitlines()[4:-1]:
            self.assertIn(line, whole)

    def test_c_reads_the_fields_by_name(self):
        program = parse_program(SOURCE)
        header = type_header(program, check_program(program), ["Registers", "Mode", "Pair"])
        user = header + ("_Static_assert(offsetof(K_Registers, f_code) == 8, \"code\");\n"
                         "_Static_assert(offsetof(K_Registers, f_spill) == 24, \"spill\");\n"
                         "_Static_assert(sizeof(K_Pair) == 4, \"pair\");\n"
                         "uint32_t limit(K_Mode *m) { return m->payload.v_Halted.f_limit; }\n")
        result = subprocess.run([c_compiler(), *FLAGS, "-x", "c", "-fsyntax-only", "-"], input=user, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_chosen_type_is_exposed_not_generic_and_has_a_struct(self):
        program = parse_program(SOURCE)
        checker = check_program(program)
        cases = (("Nope", "backend: no type Nope for the type header"),
                 ("Box", "backend: Box is generic; a type header holds only types that are not"),
                 ("Hidden", "backend: Hidden does not expose its shape, so it cannot be in a type header"),
                 ("Within", "backend: Within does not expose its shape, so it cannot be in a type header"),
                 ("Empty", "backend: Empty has no C struct of its own, so it cannot be in a type header"),
                 ("Maybe", "backend: Maybe has no C struct of its own, so it cannot be in a type header"))
        for name, message in cases:
            with self.subTest(name=name), self.assertRaises(KursError) as raised:
                type_header(program, checker, [name])
            self.assertEqual(str(raised.exception), message)

    def test_the_command_line_rewrites_a_header_only_when_it_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            kurs, header = Path(directory) / "p.kurs", Path(directory) / "types.h"
            kurs.write_text(SOURCE)
            args = [str(kurs), "--type-header", str(header), "--header-type", "Registers", "--header-type", "Mode"]
            self.assertEqual(main(args), 0)
            self.assertEqual(header.read_text(), HEADER)
            os.utime(header, (1_000_000_000, 1_000_000_000))
            self.assertEqual(main(args), 0)
            self.assertEqual(header.stat().st_mtime, 1_000_000_000)
            self.assertEqual(main(args[:-2]), 0)
            self.assertNotEqual(header.read_text(), HEADER)
            for half in (args[:3], [str(kurs), *args[3:]]):
                with self.subTest(args=half), redirect_stderr(StringIO()) as err, self.assertRaises(SystemExit) as raised:
                    main(half)
                self.assertEqual(raised.exception.code, 2)
                self.assertIn("--type-header and --header-type go together", err.getvalue())


if __name__ == "__main__":
    unittest.main()
