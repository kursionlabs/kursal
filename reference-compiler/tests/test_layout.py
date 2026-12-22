"""Recursive types must have finite storage and a finite family of C names."""

import subprocess
import unittest

from kursal import core as C
from kursal.cc import FLAGS, c_compiler
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.kurs import parse_program, parse_type
from kursal.sexpr import read
from kursal.sexpr import KursError
from kursal.resolve import resolve
from kursal.sigs import signatures
from kursal.types import Types
from tests.test_resolve import manifest, tree


class LayoutTests(unittest.TestCase):
    def test_copy_query_does_not_accept_a_recursive_obligation(self):
        alias = C.Program(types={"A": C.TypeDecl("A", (), (), C.Named("A"))})
        wrapped = C.Program(types={"A": C.TypeDecl(
            "A", (), (), C.Struct((("self", C.Named("A")),)))})
        for program in (alias, wrapped):
            with self.subTest(body=program.types["A"].body):
                self.assertFalse(Types(program).is_copy(C.Named("A")))

        pointer = C.Program(types={"A": C.TypeDecl(
            "A", (), (), C.Struct((("next", C.Ptr(C.Named("A"))),)))})
        self.assertTrue(Types(pointer).is_copy(C.Named("A")))

    def rejects(self, source, message):
        with self.assertRaisesRegex(KursError, message):
            check_program(parse_program(source))

    def compiles(self, source, ty):
        # A foreign parameter of the type makes C name it; a function type in it is an `unsafe fn`.
        program = parse_program(source)
        program.externs["probe"] = C.Extern("probe", C.U32, (ty,))
        text = emit_c(program, check_program(program))
        result = subprocess.run([c_compiler(), *FLAGS, "-x", "c", "-fsyntax-only", "-"],
                                input=text, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr + "\n" + text)

    def test_direct_mutual_and_wrapped_value_cycles(self):
        for source in ("(type A (struct (self A)))",
                       "(type A (tuple B)) (type B (enum (Back A)))",
                       "(type Value (forall (T) () (struct (value T)))) (type A (Value A))",
                       "(type A (exists ($k) (tuple A (brand $k))))"):
            with self.subTest(source=source):
                self.rejects(source, "infinite by-value layout")

    def test_pointers_and_pointer_wrappers_break_storage_cycles(self):
        self.compiles("(type A (struct (next (ptr A))))", C.Named("A"))
        self.compiles("""
(type Ref (forall (T) () (struct (ptr (ptr T)))))
(type Node (forall (T) () (struct (value T) (next (Ref (Node T))))))
""", C.Named("Node", (C.U32,)))

    def test_function_fields_break_storage_cycles(self):
        self.compiles("(type A (struct (callback (fn (unsafe) (A) A))))", C.Named("A"))

    def test_generic_pointer_recursion_permits_permutations_and_fixed_resets(self):
        self.compiles("""(type Pair (forall (T U) ()
          (struct (next (ptr (Pair U T))))))""", C.Named("Pair", (C.U32, C.BOOL)))
        self.compiles("""(type Node (forall (T) ()
          (struct (next (ptr (Node u32))))))""", C.Named("Node", (C.BOOL,)))

    def test_growing_arguments_are_rejected_even_behind_pointers(self):
        self.rejects("""(type Node (forall (T) ()
          (struct (next (ptr (Node (tuple T T)))))))""", "recursive type expansion")
        self.rejects("""
(type A (forall (T) () (struct (p (ptr (B T))))))
(type B (forall (U) () (struct (p (ptr (A (tuple U U)))))))
""", "recursive type expansion")

    def test_foreach_cannot_hide_growth_in_a_fresh_binder(self):
        self.rejects("""(type A (forall (T) ()
          (foreach (F (tuple (tuple T T))) (ptr (A F)))))""",
                     "foreach components.*may grow")

    def test_foreach_sources_and_bodies_must_terminate(self):
        self.rejects("(type A (foreach (F A) u32))", "recursive foreach source")
        self.rejects("(type A (foreach ((ptr F) (ptr A)) u32))", "recursive foreach source")
        # Under the value pattern a pointer source is a leaf: its pointee's shape is not asked for.
        self.compiles("(type A (foreach (F (ptr A)) u32))", C.Named("A"))
        self.rejects("(type A (foreach (F (tuple u32)) (tuple A F)))", "infinite by-value layout")
        self.rejects("(type A (foreach (A (tuple u32)) A))", "A is a declared type, not a parameter name")

    def test_foreach_components_that_hold_the_foreach_by_value_are_infinite(self):
        # `*F` over `*T` binds F to each field type of T, so a declaration whose body is that foreach needs
        # its own shape first.
        self.rejects("(type T (foreach ((ptr F) (ptr T)) F))", "^recursive foreach source shape through T$")
        # Over a parameter the components are unknown; the use that chooses the argument is walked.
        self.rejects("""(type S! (forall (P) () (foreach ((ptr F) (ptr P)) (tuple F))))
          (type W! (S! W!))""", "^recursive foreach source shape through W!$")
        # An enum source gives its payloads, and a pointer pattern over a tuple of pointers the pointees.
        self.rejects("""(type E (enum (A (ptr T)) (B (ptr u32))))
          (type T (foreach ((ptr F) E) F))""", "^type T: infinite by-value layout$")
        self.rejects("(type T (foreach ((ptr F) (tuple (ptr T) (ptr u32))) F))",
                     "^type T: infinite by-value layout$")

    def test_foreach_components_behind_pointers_are_finite(self):
        self.compiles("""(type L (struct (next (ptr L)) (v u32)))
          (type M (foreach ((ptr F) (ptr L)) F))""", C.Named("M"))
        # A foreach in a component, a pointee and a type argument, and one whose body refers to its own
        # declaration behind a pointer.
        self.compiles("""(type L (struct (next (ptr L)) (v u32)))
          (type Box (forall (T) () (struct (t T))))
          (type N (struct (m (foreach ((ptr F) (ptr L)) (tuple F)))
                          (p (ptr (foreach (F (tuple u8 u16)) F)))
                          (b (Box (foreach (F (tuple u32)) (ptr N))))))""", C.Named("N"))

    def test_the_walk_covers_the_origin_of_a_stuck_pointer_source(self):
        # The rows of `*F` over `*(foreach G of X => Wrap![X])` are decided by X, and bind F to `Wrap![X]`
        # itself: the pointee, walked by value, reaches the declaration again.
        self.rejects("(type Wrap! (forall (X) () (struct (f (foreach ((ptr F) (ptr (foreach (G X) (Wrap! X)))) F)))))",
                     "^type Wrap!: infinite by-value layout$")
        # A decided source is walked by value, stopping at its pointer, and the expansion with the
        # foreach active: no pointee walk. `{f: u8}` is finite; `{f: F}` holds the foreach again.
        self.compiles("(type T (struct (f (foreach ((ptr F) (ptr T)) u8))))", C.Named("T"))
        self.rejects("(type T (struct (f (foreach ((ptr F) (ptr T)) F))))", "^type T: infinite by-value layout$")

    def test_a_stuck_pointer_pattern_needs_an_explicit_pointer_source(self):
        self.compiles("(type S! (forall (P) () (struct (f (foreach ((ptr F) (ptr P)) (ptr F))))))",
                      C.Named("S!", (C.U32,)))
        self.rejects("(type S (forall (P) () (struct (f (foreach ((ptr F) P) (ptr F))))))",
                     "^foreach \\*F needs a source written as a pointer \\*P, as a type parameter decides its shape "
                     "in type S$")

    def test_a_foreach_reached_again_behind_a_pointer_needs_a_name_between(self):
        # Finite in memory, but C names a type by its expanded structure, which never ends: a function's
        # parameter is a foreach whose expansion is a pointer to the function again.
        for param in ("(foreach ((ptr F) (ptr T)) (ptr F))", "(foreach ((ptr F) (ptr T)) (tuple (ptr F)))",
                      "(foreach ((ptr F) (ptr T)) (fn (F) u32))", "(foreach ((ptr F) (ptr T)) (B F))"):
            with self.subTest(param=param):
                self.rejects(f"(type B (forall (X) () (struct (b (ptr X))))) (type T (struct (f (fn ({param}) u32))))",
                             "^type T: recursive foreach needs a named type between$")

    def test_copy_query_of_a_foreach_holding_itself_ends(self):
        program = C.Program(types={"T": C.TypeDecl("T", (), (), C.Struct((
            ("f", C.Foreach("F", True, C.Ptr(C.Named("T")), C.Named("F"))),)))})
        self.assertFalse(Types(program).is_copy(C.Named("T")))

    def test_erased_arguments_do_not_store_their_types(self):
        self.compiles("(type Phantom (forall (T) () u32)) (type A (Phantom A))", C.Named("A"))

    def test_an_array_does_not_break_a_storage_cycle(self):
        self.rejects("(type A (array A 1)) (type B (struct (a A) (n u32)))", "infinite by-value layout")

    def test_recursive_aliases_require_an_aggregate_name(self):
        for body in ("A", "(ptr A)", "(fn () A)"):
            with self.subTest(body=body):
                self.rejects(f"(type A {body})", "infinite by-value layout|aggregate boundary")

    def test_an_enum_in_the_niche_layout_is_no_boundary(self):
        # Its C type is its NonNull payload's, so one that points to itself, through any number of such
        # enums, would be a pointer to itself; a type parameter beside the pointer may be zero-size.
        for source in ("(type Link (enum (End (tuple)) (Next (non_null Link))))",
                       "(type A (enum (End (tuple)) (Next (non_null B)))) (type B (enum (Next (non_null A)) (End (tuple))))",
                       "(type W (forall (T) () (enum (E T) (N (non_null (W T))))))",
                       # A package is its body, a brand of its own beside it.
                       "(type L (forall ($r) () (enum (End (brand $r)) (Next (exists ($k) (non_null (L $k)))))))"):
            with self.subTest(source=source):
                self.rejects(source, "an enum in the niche layout is its NonNull payload, so this one is a pointer to "
                                     "itself; hold the pointer in a struct$")
        # A struct between is a boundary, and so is a tagged enum: one whose other variant has bytes.
        self.compiles("(type Link (enum (End (tuple)) (Next (non_null Node)))) (type Node (struct (next Link)))",
                      C.Named("Link"))
        self.compiles("(type T (enum (X u32) (Y (non_null T))))", C.Named("T"))

    def test_function_alias_can_recur_through_a_named_aggregate(self):
        self.compiles("(type Callback (fn (unsafe) () Node)) (type Node (struct (run Callback)))",
                      C.Named("Callback"))

    def test_repeated_names_can_be_finite_nested_applications(self):
        self.compiles("""(type Option (forall (T) () (enum (Some T) (None (tuple)))))
          (type A (Option (Option u32)))""", C.Named("A"))

    def test_fresh_existential_brands_cannot_hide_a_storage_cycle(self):
        self.rejects("""(type A (forall ($k) ()
          (exists ($q) (struct (next (A $q))))))""", "infinite by-value layout")

    def test_surface_declarations_are_checked_before_inference(self):
        for source, error in (
            ("exposed struct Bad { inner: Bad }", "lib.kur:1:16: type p::Bad: infinite by-value layout$"),
            ("struct T { f: foreach *F of *T => F }", "lib.kur:1:8: type p::T: infinite by-value layout$"),
            ("struct T { f: foreach *F of *T => u8 }\nstruct Bad { b: Bad }", "lib.kur:2:8: type p::Bad: infinite by-value layout$"),
            ("forall X. struct Wrap! { f: foreach *F of *(foreach G of X => Wrap![X]) => F }\n"
             "fn f(p: *Wrap![(u8,)]) {}", "lib.kur:1:18: type p::Wrap!: infinite by-value layout$"),
            ("forall T. struct S! { f: foreach *F of T => F }",
             "lib.kur:1:18: foreach \\*F needs a source written as a pointer \\*P, as a type parameter decides "
             "its shape in type p::S!$"),
            ("forall T. exposed struct Bad { next: *Bad[(T, T)] }", "recursive type expansion"),
        ):
            with self.subTest(source=source):
                root = tree({"p/kur.toml": manifest("p"), "p/lib.kur": source})
                with self.assertRaisesRegex(KursError, error):
                    signatures(resolve(root / "p"))


class OwnershipCycleTests(unittest.TestCase):
    """No type holds an obligation for itself: one that reaches itself through an `Obligation` is rejected,
    one that reaches itself through `Ownership` alone is a tree (`layout.check_cycles`)."""

    # An owner and an obligation of the heap's shape: a pointer, beside the marker for what it points to.
    HEAP = """(type Box (forall (T) () (struct (ptr (ptr T)) (owns (ownership T)))))
              (type Debt (forall (T) () (struct (ptr (ptr T)) (owes (obligation T)))))
              (type Option (forall (T) () (enum (Some T) (None (tuple)))))
"""

    def rejects(self, source, message):
        with self.assertRaisesRegex(KursError, message):
            check_program(parse_program(self.HEAP + source))

    def accepts(self, source):
        check_program(parse_program(self.HEAP + source))

    def test_an_obligation_for_a_type_cannot_be_stored_inside_it(self):
        for source in ("(type Leak (struct (debt (Option (Debt Leak)))))",
                       "(type Leak (struct (debt (Option (exists ($r) (tuple (Debt Leak) (brand $r)))))))",
                       "(type Leak (struct (debt (Option (obligation Leak)))))"):
            with self.subTest(source=source):
                self.rejects(source, "^\\(Debt Leak\\)|^\\(obligation Leak\\)|cannot be stored inside Leak; "
                                     "break the cycle")

    def test_the_cycle_may_pass_through_owners_and_other_types(self):
        for source in (
                # Leak's block owns a W block, which holds the obligation for Leak's.
                "(type W (struct (debt (Option (Debt Leak))))) (type Leak (struct (w (Option (Box W)))))",
                # Each holds the obligation for the other.
                "(type A (struct (b (Option (Debt B))))) (type B (struct (a (Option (Debt A)))))",
                # A generic holder hides it until its argument is substituted.
                "(type Hold (forall (T) () (struct (x T)))) (type Leak (struct (h (Hold (Option (Debt Leak))))))",
                # An obligation for a pair still owes each half.
                "(type Map (forall (K V) () (struct (owes (obligation (tuple K V))))))"
                " (type Leak (struct (m (Option (Map u32 Leak)))))"):
            with self.subTest(source=source):
                self.rejects(source, "cannot be stored inside [AW]|cannot be stored inside Leak")

    def test_ownership_alone_is_a_tree(self):
        for source in ("(type Node (struct (value u32) (next (Option (Box Node)))))",
                       "(type Json (enum (Num u32) (List (Box Json))))",
                       "(type A (struct (b (Option (Box B))))) (type B (struct (a (Option (Box A)))))",
                       # An obligation for something else is no cycle.
                       "(type Node (struct (debt (Option (Debt u32))) (next (Option (Box Node)))))"):
            with self.subTest(source=source):
                self.accepts(source)

    def test_a_pointer_hides_what_it_points_to(self):
        # The check sees only the markers: a holder behind a pointer must carry one (`core::marker`).
        self.accepts("(type Raw (forall (T) () (struct (ptr (ptr T))))) (type Leak (struct (r (Raw (Debt Leak)))))")

    def test_markers_have_no_bytes_and_are_copy(self):
        types = Types(parse_program(self.HEAP))
        for written in ("(obligation u64)", "(ownership (array u64 4))"):
            with self.subTest(type=written):
                ty = parse_type(read(written)[0])
                self.assertEqual(types.layout(ty), (0, 1))
                self.assertTrue(types.is_copy(ty))


class SizeLimitTests(unittest.TestCase):
    """Every formed type is smaller than the 64-bit address space, 2^64 bytes, as the
    backend lays it out: zero-size parts erased, C's padding, a `uint32_t` tag beside a union."""

    def test_the_size_of_a_layout(self):
        types = Types(parse_program("""
            (type Opt (enum (none (tuple)) (some (non_null u8))))
            (type E (enum (a u8) (b (tuple u16 u8)) (c (tuple))))"""))
        for written, layout in (("u8", (1, 1)), ("(tuple u8 u64 u8)", (24, 8)), ("(tuple (brand $static) u16)", (2, 2)),
                                ("(array (tuple u32 u8) 3)", (24, 4)), ("Opt", (8, 8)), ("E", (8, 4)),
                                ("(enum (a (tuple)))", (4, 4)), ("(array (tuple) 4)", (0, 1))):
            with self.subTest(type=written):
                self.assertEqual(types.layout(parse_type(read(written)[0])), layout)

    def test_a_type_of_2_to_the_64_bytes_or_more_is_not_formed(self):
        oversized = "(array (array u8 9223372036854775808) 2)"
        for name, written in {
            "a nested array": oversized,
            "padding": "(tuple u8 (array u64 2305843009213693951))",
            "a tag": "(enum (a (array u8 18446744073709551615)) (b u8))",
            "a pointee": f"(ptr {oversized})",
            "a non-null pointee": f"(non_null {oversized})",
            "a function parameter": f"(fn ({oversized}) u32)",
            "a function result": f"(fn () {oversized})",
        }.items():
            with self.subTest(case=name), self.assertRaisesRegex(
                    KursError, "type formation: .* is too large: its size is not below 2\\^64 bytes$"):
                check_program(parse_program(f"(fun f usize () (entry () (= %n (sizeof {written})) (ret %n)))"))
        with self.assertRaisesRegex(KursError, "too large: its size is not below 2\\^64 bytes in type Big$"):
            check_program(parse_program(
                "(type Big (struct (a (array u8 9223372036854775808)) (b (array u8 9223372036854775808))))"))

    def test_generic_storage_checks_the_argument_and_the_outer_layout(self):
        decls = """
            (type Wrap (forall (T) () (struct (h (Handle T)))))
            (type Handle (forall (T) () (struct (p (non_null T)))))
            (type Pair (forall (T) () (struct (a T) (b T))))"""
        half = "(array u8 9223372036854775808)"
        oversized = "(array u64 2305843009213693952)"
        for ty, rejected in ((f"(Wrap {half})", None), (f"(Wrap {oversized})", oversized),
                             (f"(Pair {half})", f"(Pair {half})")):
            with self.subTest(ty=ty):
                program = parse_program(decls + f"(fun f usize () (entry () (= %n (sizeof {ty})) (ret %n)))")
                if rejected is None:
                    check_program(program)
                else:
                    with self.assertRaises(KursError) as error:
                        check_program(program)
                    self.assertIn(f"type formation: {rejected} is too large", str(error.exception))

    def test_a_type_just_below_the_limit_is_formed(self):
        check_program(parse_program("""
            (type Half (struct (a (array u8 9223372036854775808))))
            (fun f usize () (entry ()
              (= %a (sizeof (array (array u8 9223372036854775808) 1)))
              (= %b (sizeof (tuple (array u64 2305843009213693951))))
              (= %c (sizeof (ptr (array Half 1))))
              (ret %a)))"""))

    def test_a_specialization_is_sized_at_its_type_arguments(self):
        program = parse_program("""
            (fun g (forall (T) () usize () (entry () (= %n (sizeof (tuple T T))) (ret %n))))
            (fun main i32 () (entry ()
              (= %n (call (g (array u8 9223372036854775808)))) (= %r (const i32 0)) (ret %r)))""")
        checked = check_program(program)
        with self.assertRaisesRegex(KursError, "backend: .* is too large: its size is not below 2\\^64 bytes, "
                                               "in a specialization of g$"):
            emit_c(program, checked, "main")

    def test_a_specialization_checks_sizes_of_unused_values(self):
        program = parse_program("""
            (fun g (forall (T) () i32 ()
              (entry () (= %r (const i32 0)) (ret %r))
              (dead ((%large (tuple T T))) (= %stop (trap)) (unreachable))))
            (fun main i32 () (entry ()
              (= %r (call (g (array u8 9223372036854775808)))) (ret %r)))""")
        checked = check_program(program)
        with self.assertRaisesRegex(KursError, "backend: .* is too large: its size is not below 2\\^64 bytes, "
                                               "in a specialization of g$"):
            emit_c(program, checked, "main")
