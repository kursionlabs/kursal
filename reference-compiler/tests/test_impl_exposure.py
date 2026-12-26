"""The exposure of an impl block: where its methods and associated consts may be named (a bare block's
module, `exposed(scope)`'s scope, anywhere for `exposed`), in source and in KURS, which checks each
`call` and `fn` against its callee's exposure; and the inlining that keeps to it."""

import re
import unittest

from kursal.check import check_program
from kursal.inline import inline_calls
from kursal.kurs import parse_program, write_program
from kursal.core import operand_texts
from kursal.lower import lower
from kursal.resolve import resolve
from kursal.sexpr import KursError
from kursal.sigs import signatures
from tests.test_inline import calls
from tests.test_resolve import manifest, tree

# A package `lib` whose module `shapes` has an impl block of each exposure, and a module
# `shapes::inner` inside it; `app` depends on it.
SHAPES = """exposed struct Point { x: u32 }
impl Point { fn own(self) -> u32 { self.x } }
exposed(package::shapes) impl Point { fn near(self) -> u32 { self.x } }
exposed impl Point { fn get(self) -> u32 { self.x } const ORIGIN: u32 = 0u32; }
type Pt = Point;
fn here(p: Point) -> u32 { p.own() + Point::own(p) + p.near() }
"""


def package(files: dict[str, str]):
    """The program `files` make, `app` depending on `lib`, lowered and KURS-checked."""
    root = tree({"lib/kur.toml": manifest("lib", ("core",)), "lib/lib.kur": "use package::shapes;\nexport shapes;\n",
                 "lib/shapes.kur": SHAPES,
                 "app/kur.toml": manifest("app", ("core", "lib")), **files})
    resolver = resolve(root / ("app" if "app/lib.kur" in files else "lib"))
    program = lower(resolver, signatures(resolver))
    check_program(program)
    return program


class SourceTests(unittest.TestCase):
    def rejects(self, files: dict[str, str], message: str) -> None:
        with self.assertRaisesRegex(KursError, re.escape(message)):
            package(files)

    def test_a_bare_impl_is_its_modules_own(self):
        package({"lib/shapes/inner.kur": "fn f() -> u32 { 0u32 }\n"})
        inner = "use package::shapes::Point;\nfn f(p: Point) -> u32 { p.own() }\n"
        self.rejects({"lib/shapes/inner.kur": inner}, "Point::own is exposed only to lib::shapes")
        self.rejects({"lib/shapes/inner.kur": "use package::shapes::Point;\nfn f(p: Point) -> u32 { Point::own(p) }\n"},
                     "Point::own is exposed only to lib::shapes")

    def test_an_impl_exposed_to_a_scope_is_named_within_it(self):
        package({"lib/shapes/inner.kur": "use package::shapes::Point;\nfn f(p: Point) -> u32 { p.near() + Point::near(p) }\n"})
        self.rejects({"app/lib.kur": "use lib::shapes::Point;\nfn f(p: Point) -> u32 { p.near() }\n"},
                     "Point::near is exposed only within lib::shapes")

    def test_an_exposed_impl_is_named_anywhere(self):
        package({"app/lib.kur": "use lib::shapes::{Point, Pt};\n"
                                "fn f(p: Point) -> u32 { p.get() + Point::get(p) + Pt::get(p) + Point::ORIGIN }\n"
                                "fn g() -> fn(Point) -> u32 { Point::get }\n"})

    def test_every_way_of_naming_a_member_is_checked(self):
        # An alias path, a method value and an associated const, as well as calls.
        hidden = "impl Point { fn hid(self) -> u32 { 0u32 } const LIMIT: u32 = 1u32; }\n"
        files = {"lib/shapes/more.kur": "use package::shapes::Point;\n" + hidden}
        for body in ("p.hid()", "Point::hid(p)", "Pt::hid(p)", "Point::LIMIT", "{ let f = Point::hid; f(p) }"):
            with self.subTest(body=body):
                self.rejects({**files, "lib/shapes/user.kur": "use package::shapes::{Point, Pt};\n"
                                                              f"fn f(p: Point) -> u32 {{ {body} }}\n"},
                             "is exposed only to lib::shapes::more")

    def test_a_blanket_impl_is_exposed_as_its_block_is(self):
        blanket = ("forall Self.\ntrait Show { fn show(x: Self) -> u32; }\ninstance Show[u32] { fn show(x: u32) -> u32 { x } }\n"
                   "forall T where Show[T].\nimpl T { fn twice(self) -> u32 { Show::show(self) } }\n")
        files = {"lib/blanket.kur": blanket, "lib/lib.kur": "use package::shapes;\nuse package::blanket;\nexport shapes;\nexport blanket;\n"}
        self.rejects({**files, "app/lib.kur": "use lib::blanket::*;\nfn f() -> u32 { 1u32.twice() }\n"},
                     "T::twice is exposed only to lib::blanket")

    def test_a_dot_call_passes_over_methods_its_module_may_not_name(self):
        # `Point` has a module-private `size`, and the visible trait `Size` one: the dot call finds the trait's,
        # so a private helper breaks no caller; a hidden method alone is reported, not "no method".
        trait = ("use package::shapes::Point;\nforall Self.\ntrait Size { fn size(x: Self) -> u32; }\n"
                 "instance Size[Point] { fn size(x: Point) -> u32 { x.x } }\n")
        files = {"lib/sizes.kur": trait, "lib/shapes/more.kur": "use package::shapes::Point;\n"
                                                                "impl Point { fn size(self) -> u32 { 0u32 } }\n"}
        program = package({**files, "lib/user.kur": "use package::shapes::Point;\nuse package::sizes::Size;\n"
                                                    "fn f(p: Point) -> u32 { p.size() }\n"})
        call = program.funs["lib::user::f"].blocks[0].instrs[-1]
        self.assertEqual((call.op.text, operand_texts(call.args[:2])), ("trait_call", ("lib::sizes::Size", "size")))
        self.rejects({**files, "lib/user.kur": "use package::shapes::Point;\nfn f(p: Point) -> u32 { p.size() }\n"},
                     "Point::size is exposed only to lib::shapes::more")

    def test_a_member_imported_under_a_name_of_its_own_is_checked_where_named(self):
        hidden = "use package::shapes::Point;\nimpl Point { const OFFSET: u32 = 20u32; }\nexport Point::OFFSET as k;\n"
        self.rejects({"lib/shapes/detail.kur": hidden, "app/lib.kur": "fn f() -> u32 { lib::shapes::detail::k }\n",
                      "lib/shapes.kur": SHAPES + "use package::shapes::detail;\nexport detail;\n"},
                     "Point::OFFSET is exposed only to lib::shapes::detail")
        self.rejects({"lib/shapes/detail.kur": hidden,
                      "lib/shapes/user.kur": "use package::shapes::detail::k;\nfn f() -> u32 { k }\n"},
                     "Point::OFFSET is exposed only to lib::shapes::detail")

    def test_a_path_passes_over_members_its_module_may_not_name(self):
        # `bump` twice, once module-private: a path names the one it may, through the type or an alias, as
        # a dot call does; a hidden one alone is reported.
        files = {"lib/shapes/a.kur": "use package::shapes::Point;\nimpl Point { fn bump(self) -> u32 { 1u32 } }\n",
                 "lib/shapes/b.kur": "use package::shapes::Point;\nexposed impl Point { fn bump(self) -> u32 { 2u32 } }\n"}
        package({**files, "app/lib.kur": "use lib::shapes::{Point, Pt};\n"
                                         "fn f(p: Point) -> u32 { p.bump() + Point::bump(p) + Pt::bump(p) }\n"})
        for body in ("Point::bump(p)", "Pt::bump(p)", "p.bump()"):
            with self.subTest(body=body):
                self.rejects({"lib/shapes/a.kur": files["lib/shapes/a.kur"],
                              "app/lib.kur": f"use lib::shapes::{{Point, Pt}};\nfn f(p: Point) -> u32 {{ {body} }}\n"},
                             "Point::bump is exposed only to lib::shapes::a")

    def test_a_glob_brings_in_no_member_its_module_may_not_name(self):
        # `a` imports a private const as LIMIT; `b` declares one: through both globs, LIMIT is `b`'s.
        program = package({"lib/a.kur": "use package::shapes::Point;\nimpl Point { const INNER: u32 = 12u32; }\n"
                                        "use Point::INNER as LIMIT;\n",
                           "lib/b.kur": "const LIMIT: u32 = 42u32;\n",
                           "lib/user.kur": "use package::a::*;\nuse package::b::*;\nfn f() -> u32 { LIMIT }\n"})
        self.assertIn("lib::user::f", program.funs)

    def test_an_import_hint_names_no_trait_of_a_hidden_blanket_impl(self):
        blanket = ("forall Self.\ntrait Show { fn show(x: Self) -> u32; }\ninstance Show[u32] { fn show(x: u32) -> u32 { x } }\n"
                   "export Show;\nforall I where Show[I].\nimpl I { fn twice(self) -> u32 { 0u32 } }\n")
        with self.assertRaises(KursError) as raised:
            package({"lib/blanket.kur": blanket, "app/lib.kur": "fn f() -> u32 { 1u32.twice() }\n",
                     "lib/lib.kur": "use package::shapes;\nuse package::blanket;\nexport shapes;\nexport blanket;\n"})
        self.assertIn("u32 has no method twice", str(raised.exception))
        self.assertNotIn("Show", str(raised.exception))

    def test_an_exposure_scope_encloses_the_impl(self):
        self.rejects({"lib/shapes/inner.kur": "use package::shapes::Point;\nexposed(package::other) impl Point {}\n",
                      "lib/other.kur": ""},
                     "an exposure scope is an enclosing module of the impl")

    def test_a_methods_specializations_keep_its_exposure(self):
        # A method taking a lent closure is lowered only as specializations, each of which is the method.
        program = package({"lib/shapes/count.kur": "exposed struct Counter { n: i32 }\n"
                                                   "impl Counter { fn apply(self, &f: closure(i32) -> i32) -> i32 { f(self.n) } }\n"
                                                   "fn use_it(c: Counter) -> i32 { c.apply(&|x| x) }\n"})
        specials = [f for name, f in program.funs.items() if "Counter::apply#" in name]
        self.assertTrue(specials)
        for fun in specials:
            self.assertEqual(fun.exposure, ("owner", fun.module), fun.name)

    def test_an_instance_is_not_exposed(self):
        for head in ("exposed instance", "exposed(package) instance", "exposed unsafe instance"):
            with self.subTest(head=head):
                self.rejects({"lib/shapes/inner.kur": f"{head} Foo[u32] {{}}\n"},
                             "an instance is not exposed; its methods are the trait's")


# KURS: `get` is its module's own (`abstract`), `near` is exposed within module (0 a).
KURS = """
(fun (in (module 0 a) abstract) get u32 (u32) (entry ((%a u32)) (ret %a)))
(fun (in (module 0 a) (exposed (module 0 a)) unsafe) near u32 (u32) (entry ((%a u32)) (ret %a)))
(fun (in (module 0 a)) mine u32 (u32) (entry ((%a u32)) (= %b (call get %a)) (unsafe (= %c (call near %b))) (ret %c)))
"""


class KursTests(unittest.TestCase):
    def test_a_call_or_fn_is_checked_against_the_callees_exposure(self):
        check_program(parse_program(KURS))
        inside = "(fun (in (module 0 a b)) sub u32 (u32) (entry ((%a u32)) (unsafe (= %b (call near %a))) (ret %b)))"
        check_program(parse_program(KURS + inside))
        for body in ("(= %b (call get %a))", "(= %f (fn get)) (= %b (call %f %a))", "(unsafe (= %b (call near %a)))"):
            with self.subTest(body=body), self.assertRaisesRegex(KursError, "function_not_exposed"):
                check_program(parse_program(KURS + f"(fun (in (module 0 c)) other u32 (u32) (entry ((%a u32)) {body} (ret %b)))"))

    def test_the_clause_reads_back_as_written(self):
        program = parse_program(KURS)
        self.assertEqual(program.funs["get"].exposure[0], "owner")
        self.assertTrue(program.funs["near"].unsafe)
        again = parse_program(write_program(program))
        self.assertEqual({n: (f.exposure, f.unsafe) for n, f in again.funs.items()},
                         {n: (f.exposure, f.unsafe) for n, f in program.funs.items()})

    def test_a_forwarder_to_a_hidden_method_stays_a_call(self):
        # `fwd` is exposed and forwards to `get`, its module's own: inlined into module (0 c), its body would
        # call `get` there, so it stays a call; inlined into module (0 a), it does not.
        source = KURS + """
(fun (in (module 0 a)) fwd u32 (u32) (entry ((%a u32)) (= %r (call get %a)) (ret %r)))
(fun (in (module 0 c)) far u32 (u32) (entry ((%a u32)) (= %r (call fwd %a)) (ret %r)))
(fun (in (module 0 a)) close u32 (u32) (entry ((%a u32)) (= %r (call fwd %a)) (ret %r)))"""
        program = parse_program(source)
        out, _ = inline_calls(program, check_program(program).typed)
        check_program(parse_program(write_program(out)))
        self.assertEqual(calls(out.funs["far"]), ["fwd"])
        self.assertEqual(calls(out.funs["close"]), ["get"])


if __name__ == "__main__":
    unittest.main()
