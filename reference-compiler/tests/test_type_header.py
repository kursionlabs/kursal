"""A type header: the C definitions of chosen types and the values of chosen constants, for C and assembly
that use their fields and the constants by name (`cgen.type_header`, `python3 -m kursal --type-header`)."""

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
from kursal.kurs import parse_program, write_program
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
(const (in (module 0 trap)) a::trap::RUN_SYSCALL usize 1)
(const (in (module 1)) b::RUN_SYSCALL usize 2)
(const a::BASE u64 18446742974197923840)
(const a::NEG i32 -5)
(const a::LOW i64 -9223372036854775808)
(const a::ON bool true)
(const a::OFF bool false)
(const a::P::N u8 7)
(const a::int u8 3)
(const a::UINT32_MAX u32 7)
(const a::uint8_t u8 1)
(const a::SIZE_MAX u8 1)
(const a::NULL u8 0)
(const a::_Hidden u8 1)
(const a::KURSAL_TYPES_H u8 1)
(const a::f_base u8 1)
(const a::K_Segment u8 1)
(const a::123 u8 1)
(const a::bad-name u8 1)
"""

# Constants whose names a `#define` would take from what the header includes or defines, with why
# (`cgen.header_clash`); `Registers` is in the header, so `Segment`'s field and type are.
CLASHES = (("a::UINT32_MAX", "which <stdint.h> declares"), ("a::uint8_t", "which <stdint.h> declares"),
           ("a::SIZE_MAX", "which <stdint.h> declares"), ("a::NULL", "which <stddef.h> declares"),
           ("a::_Hidden", "which C reserves for its implementation"),
           ("a::KURSAL_TYPES_H", "which the type header's definitions use"),
           ("a::f_base", "which the type header's definitions use"), ("a::K_Segment", "which the type header's definitions use"))

HEADER = """#ifndef KURSAL_TYPES_H
#define KURSAL_TYPES_H
#ifndef __ASSEMBLER__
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
#endif
"""

CONSTS = ("a::trap::RUN_SYSCALL", "a::BASE", "a::NEG", "a::LOW", "a::ON", "a::OFF", "a::P::N")
DEFINES = """#define RUN_SYSCALL 1
#define BASE 0xffffff0000000000
#define NEG (-5)
#define LOW (-9223372036854775807-1)
#define ON 1
#define OFF 0
#define N 7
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
        for line in header.splitlines()[5:-2]:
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

    def test_the_constants_for_c_and_assembly(self):
        """Each chosen constant is a `#define` by its last name, with a value that C and the assembler both
        read; the definitions of types are for C alone, so assembly includes the header too."""
        program = parse_program(SOURCE)
        header = type_header(program, check_program(program), ["Pair"], CONSTS)
        self.assertTrue(header.startswith("#ifndef KURSAL_TYPES_H\n#define KURSAL_TYPES_H\n" + DEFINES + "#ifndef __ASSEMBLER__\n"))
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, "types.h").write_text(header)
            Path(directory, "use.S").write_text('#include "types.h"\n.globl x\nx: .quad RUN_SYSCALL, BASE, NEG, LOW, ON, OFF, N\n')
            Path(directory, "use.c").write_text('#include "types.h"\n_Static_assert(BASE == 0xffffff0000000000u && NEG == -5 && '
                                                'LOW == INT64_MIN && ON && !OFF, "values");\nK_Pair pair;\n')
            for source in ("use.S", "use.c"):
                with self.subTest(source=source):
                    result = subprocess.run([c_compiler(), *FLAGS, "-c", source, "-o", source + ".o"], cwd=directory,
                                            text=True, capture_output=True)
                    self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_chosen_constant_has_a_value_and_its_own_name(self):
        program = parse_program(SOURCE)
        checker = check_program(program)
        cases = ((("a::GONE",), "backend: no integer or bool constant a::GONE with a value for the type header"),
                 (("a::trap::RUN_SYSCALL", "b::RUN_SYSCALL"),
                  "backend: the constants a::trap::RUN_SYSCALL and b::RUN_SYSCALL are both RUN_SYSCALL in the type header"),
                 (("a::int",), "backend: the constant a::int is named int, a C keyword"))
        for consts, message in cases:
            with self.subTest(consts=consts), self.assertRaises(KursError) as raised:
                type_header(program, checker, [], consts)
            self.assertEqual(str(raised.exception), message)

    def test_a_constant_takes_no_name_the_header_includes_or_defines(self):
        # `UINT32_MAX` would be 7 to assembly and 4294967295 to C, whose <stdint.h> defines it again.
        program = parse_program(SOURCE)
        checker = check_program(program)
        for path, why in CLASHES:
            name = path.rsplit("::", 1)[1]
            with self.subTest(path=path), self.assertRaises(KursError) as raised:
                type_header(program, checker, ["Registers"], [path])
            self.assertEqual(str(raised.exception), f"backend: the constant {path} is named {name}, {why}")
        # KURS takes a path as it is written; a `#define` takes a C identifier.
        for path, name in (("a::123", "123"), ("a::bad-name", "bad-name")):
            with self.subTest(path=path), self.assertRaises(KursError) as raised:
                type_header(program, checker, [], [path])
            self.assertEqual(str(raised.exception), f"backend: the constant {path} is named {name}, which is no C identifier")
        # Without `Registers`, nothing in the header is named `f_base`.
        self.assertIn("#define f_base 1\n", type_header(program, checker, ["Pair"], ["a::f_base"]))

    def test_kurs_carries_the_constants_with_a_known_value(self):
        """Lowering records each integer or bool constant whose value it knows, by its path; KURS reads and
        writes it, and the checker takes only an integer or bool and a literal of that type."""
        program = parse_program(SOURCE)
        self.assertEqual(parse_program(write_program(program)), program)
        self.assertEqual(program.consts["a::trap::RUN_SYSCALL"], C.Const("a::trap::RUN_SYSCALL", C.USIZE, "1", C.ModuleId(0, ("trap",))))
        for source, message in (("(const X f64 1.5)", "const X: const_scalar_type"), ("(const X u8 256)", "const X: invalid"),
                                ("(const X bool 1)", "const X: invalid"), ("(const X (ptr u8) 1)", "a const is"),
                                ("(const X u8 (1))", "a const is"), ("(const X u8)", "a const is")):
            with self.subTest(source=source), self.assertRaisesRegex(KursError, message):
                check_program(parse_program(source))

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
            self.assertEqual(main([str(kurs), "--type-header", str(header), "--header-const", "a::ON"]), 0)
            self.assertIn("#define ON 1\n", header.read_text())
            for half in (args[:3], [str(kurs), *args[3:]]):
                with self.subTest(args=half), redirect_stderr(StringIO()) as err, self.assertRaises(SystemExit) as raised:
                    main(half)
                self.assertEqual(raised.exception.code, 2)
                self.assertIn("--type-header goes with --header-type or --header-const", err.getvalue())


if __name__ == "__main__":
    unittest.main()
