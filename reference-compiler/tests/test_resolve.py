"""Packages and name resolution, on small package trees written per test."""

import os
import re
import shutil
import tempfile
import unittest
from unittest import mock
from multiprocessing import util
from pathlib import Path

from kursal.core import ModuleId
from kursal.resolve import LIB as LIBRARIES, Decl, ResolveError, resolve, runtime_of

# The directory of this process's trees, made on first use and removed when the process exits: a
# multiprocessing finalizer runs at the exit of the main process and of a pool's worker alike (where
# `atexit` does not), and only in the process that made it.
_roots: dict[int, Path] = {}


def tree(files):
    """Write {relative path: text} into a fresh directory, removed when the process exits; returns its path."""
    parent = _roots.get(os.getpid())
    if parent is None:
        # resolved, as where the temporary directory is a symlink (macOS) the code names the real path
        parent = _roots[os.getpid()] = Path(tempfile.mkdtemp(prefix="kursal-resolve-")).resolve()
        util.Finalize(None, shutil.rmtree, args=(parent,), kwargs={"ignore_errors": True}, exitpriority=0)
    root = Path(tempfile.mkdtemp(dir=parent))
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    return root


def manifest(name, deps=(), entry=None):
    text = f'[package]\nname="{name}"\nsource_root="."\n'
    if entry:
        text += f'kind="executable"\nentry="{entry}"\n'
    for dep in deps:
        text += f'[dependencies.{dep}]\npath="{LIBRARIES / "core" if dep == "core" else "../" + dep}"\n'
    return text


LIB = {
    "lib/kur.toml": manifest("lib"),
    "lib/lib.kur": "use package::shapes;\nexport shapes;\n",
    "lib/shapes.kur": "exposed struct Point { x: u32 }\nfn make(a: u32) -> Point { Point.{ x: a } }\n"
                      "enum Shape { Dot(Point), Empty }\nexposed impl Point { fn get(self) -> u32 { 0 } }\n",
    "lib/hidden.kur": "fn secret() -> u32 { 0 }\n",
}


def app(source, extra=None):
    files = dict(LIB, **{"app/kur.toml": manifest("app", ["lib"]), "app/lib.kur": source}, **(extra or {}))
    return tree(files) / "app"


def body_of(resolver, name):
    return resolver.scopes[ModuleId(0)].decls[name].node.body


def kernel(core_source, source=""):
    """Resolve `app`, whose lib.kur is `source`, against a toolchain whose core is only `core_source`,
    imported as `kernel`."""
    root = tree({"lib/core/kur.toml": manifest("core"), "lib/core/lib.kur": core_source,
                 "app/kur.toml": '[package]\nname="app"\nsource_root="."\n[dependencies.kernel]\npath="../lib/core"\n',
                 "app/lib.kur": source})
    with mock.patch("kursal.resolve.LIB", root / "lib"):
        return resolve(root / "app")


class BuiltinTests(unittest.TestCase):
    """Only package core names builtins (`builtin::name`); every other package imports them from it."""

    def test_core_exports_builtins_under_their_names(self):
        r = kernel("export builtin::{Brand, NonNull, fresh};\n",
                   "use kernel::{Brand, NonNull};\n"
                   "forall 'k. fn f(b: Brand['k], p: NonNull[u32]) -> u32 { let exists 'a. w = kernel::fresh(); 0u32 }\n")
        fn = r.scopes[ModuleId(0)].decls["f"].node
        self.assertEqual([p.type.ref for p in fn.params], [("builtin", "Brand"), ("builtin", "NonNull")])

    def test_only_core_names_builtins(self):
        for source in ("fn bad(x: builtin::Brand['static]) -> () { () }\n", "fn bad() -> u32 { builtin::fresh(); 0u32 }\n",
                       "use builtin::fresh;\nfn bad() -> u32 { fresh(); 0u32 }\n", "export builtin::Brand;\n"):
            with self.subTest(source=source), self.assertRaisesRegex(ResolveError, "only package core names builtins"):
                kernel("", source)

    def test_unknown_builtins(self):
        for type_name in ("builtin", "builtin::Brand::Extra['static]", "builtin::Phantom"):
            with self.subTest(type_name=type_name), self.assertRaisesRegex(ResolveError, "unknown builtin"):
                kernel(f"fn bad(x: {type_name}) -> () {{ () }}\n")

    def test_a_builtin_value_is_not_a_type(self):
        with self.assertRaisesRegex(ResolveError, "fresh is not a type"):
            kernel("export builtin::fresh;\n", "use kernel::fresh;\nfn bad(x: fresh) -> () { () }\n")


class GraphTests(unittest.TestCase):

    def test_manifest_values_are_validated_before_building_typed_packages(self):
        flags = "link_flags must be an array of nonempty strings without NUL"
        manifests = (
            ('[package]\nname=12\nsource_root="."\n', "manifest name must be a string"),
            ('[package]\nname="p"\nsource_root=false\n', "manifest source_root must be a string"),
            ('[package]\nname="p"\nsyntax=12\n', "unknown manifest key syntax"),
            ('[package]\nname="p"\nsyntax=12\n[extra]\n', "unknown manifest keys extra and syntax"),
            ('[package]\nname="p"\nsyntax=12\nversion="1"\n[extra]\n', "unknown manifest keys extra, syntax and version"),
            ('dependencies=[]\n[package]\nname="p"\nsource_root="."\n', "dependencies: expected a table"),
            (manifest("p") + '[dependencies.x]\npath=3\n', "manifest path must be a string"),
            # A dependency names only its path, and the manifest is rejected before the dependency is read.
            (manifest("p") + '[dependencies.x]\npath="../missing"\nversion="1"\n', "unknown manifest key version"),
            ('[package]\nname="p"\nedition=1\n[dependencies.x]\npath="../missing"\noptional=true\n',
             "unknown manifest keys edition and optional"),
            # Only an executable has an entry.
            ('[package]\nname="p"\nsource_root="."\nentry="package::main"\n', 'manifest entry is only for kind "executable"'),
            ('[package]\nname="p"\nsource_root="."\nkind="library"\nentry="package::main"\n[dependencies.x]\npath="../missing"\n',
             'manifest entry is only for kind "executable"'),
            ('[package]\nname="p"\nsource_root="."\nlink_flags="-lm"\n', f"manifest {flags}"),
            ('[package]\nname="p"\nsource_root="."\nlink_flags=["-lm", 3]\n', f"manifest {flags}"),
            ('[package]\nname="p"\nsource_root="."\nlink_flags=[""]\n', f"manifest {flags}"),
            ('[package]\nname="p"\nsource_root="."\nlink_flags=["-l\\u0000x"]\n', f"manifest {flags}"),
            ('[package]\nname="p"\nsource_root="."\nc_sources="native.c"\n', "manifest c_sources must be an array"),
            ('[package]\nname="p"\nsource_root="."\nc_sources=[""]\n', "manifest c_sources must be an array"),
            # A runtime names C functions for the hooks C's `main` calls, and nothing else.
            ('[package]\nname="p"\nsource_root="."\nruntime="libc"\n', "package.runtime: expected a table"),
            ('[package]\nname="p"\nsource_root="."\n[package.runtime]\nbegin="f"\nstart="g"\n', "unknown manifest key begin"),
            ('[package]\nname="p"\nsource_root="."\n[package.runtime]\nstart=3\n', "manifest start must be a string"),
            ('[package]\nname="p"\nsource_root="."\n[package.runtime]\ntrap="on trap"\n',
             "manifest runtime trap must be a C identifier"),
            ('[package]\nname="p"\nsource_root="."\n[package.runtime]\nexit="9exit"\n',
             "manifest runtime exit must be a C identifier"),
            # A heap names a C function for each of its three roles, and nothing else.
            ('[package]\nname="p"\nsource_root="."\nheap="libc"\n', "package.heap: expected a table"),
            ('[package]\nname="p"\nsource_root="."\n[package.heap]\nallocate="a"\nreallocate="r"\nfree="f"\nsize="s"\n',
             "unknown manifest key size"),
            ('[package]\nname="p"\nsource_root="."\n[package.heap]\nallocate="a"\nfree="f"\n',
             "manifest reallocate must be a string"),
            ('[package]\nname="p"\nsource_root="."\n[package.heap]\nallocate="a"\nreallocate=3\nfree="f"\n',
             "manifest reallocate must be a string"),
            ('[package]\nname="p"\nsource_root="."\n[package.heap]\nallocate="my alloc"\nreallocate="r"\nfree="f"\n',
             "manifest heap allocate must be a C identifier"),
        )
        for source, message in manifests:
            with self.subTest(source=source):
                root = tree({"p/kur.toml": source, "p/lib.kur": ""})
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(f"{(root / 'p/kur.toml').resolve()}: {message}")):
                    resolve(root / "p")

    def test_link_flags_follow_dependency_packages_in_order(self):
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\nlink_flags=["-lapp"]\n'
                                      '[dependencies.dep]\npath="../dep"\ntrusted=true\n',
                     "app/lib.kur": "", "dep/kur.toml": '[package]\nname="dep"\nsource_root="."\n'
                                                          'link_flags=["-lfirst", "-lsecond"]\n',
                     "dep/lib.kur": ""})
        packages = resolve(root / "app").packages
        self.assertEqual([package.link_flags for package in packages], [["-lapp"], ["-lfirst", "-lsecond"]])

    def test_c_sources_are_relative_to_the_declaring_package(self):
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\n'
                                      '[dependencies.dep]\npath="../dep"\ntrusted=true\n',
                     "app/lib.kur": "", "dep/kur.toml": '[package]\nname="dep"\nsource_root="."\n'
                                                          'c_sources=["native/bridge.c"]\n',
                     "dep/lib.kur": "", "dep/native/bridge.c": ""})
        packages = resolve(root / "app").packages
        self.assertEqual(packages[1].c_sources, [(root / "dep/native/bridge.c").resolve()])

    def test_one_package_of_a_build_supplies_its_runtime(self):
        # The toolchain's `libc` supplies the runtime of a program on `std`; one on `core` alone has none;
        # and a build whose packages supply two is rejected, whichever would be used.
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\n[dependencies.std]\n', "app/lib.kur": "",
                     "bare/kur.toml": '[package]\nname="bare"\nsource_root="."\n[dependencies.core]\n', "bare/lib.kur": ""})
        self.assertEqual(runtime_of(resolve(root / "app").packages)["start"], "kur_libc_process_start")
        self.assertEqual(runtime_of(resolve(root / "bare").packages), {})
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\n[package.runtime]\nstart="app_start"\n'
                                      '[dependencies.std]\n', "app/lib.kur": ""})
        with self.assertRaisesRegex(ResolveError, r"^packages app and libc both supply a runtime \(\[package.runtime\]\)$"):
            resolve(root / "app")

    def test_one_package_of_a_build_supplies_its_heap(self):
        # The toolchain's `libc` supplies the heap of a program on `std`, C's own; one on `core` alone has
        # none; and a build whose packages supply two is rejected, whichever would be used.
        heap = '[package.heap]\nallocate="app_allocate"\nreallocate="app_reallocate"\nfree="app_free"\n'
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\n[dependencies.std]\n', "app/lib.kur": "",
                     "bare/kur.toml": '[package]\nname="bare"\nsource_root="."\n[dependencies.core]\n', "bare/lib.kur": "",
                     "own/kur.toml": '[package]\nname="own"\nsource_root="."\n' + heap + '[dependencies.alloc]\n',
                     "own/lib.kur": ""})
        functions = runtime_of(resolve(root / "app").packages)
        self.assertEqual((functions["allocate"], functions["reallocate"], functions["free"]), ("malloc", "realloc", "free"))
        self.assertEqual(runtime_of(resolve(root / "bare").packages), {})
        self.assertEqual(runtime_of(resolve(root / "own").packages),
                         {"allocate": "app_allocate", "reallocate": "app_reallocate", "free": "app_free"})
        root = tree({"app/kur.toml": '[package]\nname="app"\nsource_root="."\n' + heap + '[dependencies.std]\n',
                     "app/lib.kur": ""})
        with self.assertRaisesRegex(ResolveError, r"^packages app and libc both supply a heap \(\[package.heap\]\)$"):
            resolve(root / "app")

    def test_a_package_is_a_library_or_an_executable(self):
        for kind in ("executabl", "Library", ""):
            with self.subTest(kind=kind):
                root = tree({"p/kur.toml": f'[package]\nname="p"\nsource_root="."\nkind="{kind}"\nentry="package::main"\n',
                             "p/lib.kur": "fn main() -> i32 { 0i32 }\n"})
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                        f"{(root / 'p/kur.toml').resolve()}: manifest kind must be \"library\" or \"executable\"") + "$"):
                    resolve(root / "p")
        root = tree({"p/kur.toml": '[package]\nname="p"\nsource_root="."\n', "p/lib.kur": ""})
        self.assertIsNone(resolve(root / "p").packages[0].entry)

    def test_a_package_name_is_one_package_s(self):
        # Names are qualified by package name, and core is known by its: two packages under one name, or
        # under a toolchain library's, would be told apart by nothing.
        root = tree({"app/kur.toml": manifest("app", ["x", "y"]), "app/lib.kur": "",
                     "x/kur.toml": manifest("util"), "x/lib.kur": "", "y/kur.toml": manifest("util"), "y/lib.kur": ""})
        with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                f"packages {(root / 'x/kur.toml').resolve()} and {(root / 'y/kur.toml').resolve()} are both named util") + "$"):
            resolve(root / "app")
        for name in ("core", "std", "alloc"):
            with self.subTest(name=name):
                root = tree({"p/kur.toml": manifest(name), "p/lib.kur": "", f"{name}.kur": "fn main() -> i32 { 0i32 }\n"})
                for path in (root / "p", root / f"{name}.kur"):
                    manifest_path = (root / "p/kur.toml").resolve() if path.is_dir() else path.resolve()
                    with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                            f"{manifest_path}: package {name} has the name of the toolchain's library in "
                            f"{(LIBRARIES / name).resolve()}") + "$"):
                        resolve(path)

    def test_a_dependency_without_a_path_is_found_by_name(self):
        # By name: the toolchain's names first, which no root shadows; then $KURSAL_PATH, then the
        # roots the build's root manifest lists, then the toolchain's library for any other package. A dependency's own named dependencies are
        # found in the same roots, so one build has one answer for each name.
        def named(name, deps=(), roots=()):
            text = f'[package]\nname="{name}"\nsource_root="."\n'
            if roots:
                text += "[packages]\nroots = [" + ", ".join(f'"{r}"' for r in roots) + "]\n"
            return text + "".join(f"[dependencies.{d}]\n" for d in deps)

        files = {"app/kur.toml": named("app", ["util", "core"], ["../vendor"]), "app/lib.kur": "",
                 "vendor/util/kur.toml": named("util", ["helper"]), "vendor/util/lib.kur": "",
                 "vendor/helper/kur.toml": named("helper"), "vendor/helper/lib.kur": "",
                 "vendor/core/kur.toml": named("core"), "vendor/core/lib.kur": "",
                 "local/util/kur.toml": named("util", ["helper"]), "local/util/lib.kur": ""}
        root = tree(files)
        with mock.patch.dict(os.environ, {"KURSAL_PATH": ""}):
            packages = {p.name: p.root for p in resolve(root / "app").packages}
        self.assertEqual(packages["util"], (root / "vendor/util").resolve())
        self.assertEqual(packages["helper"], (root / "vendor/helper").resolve())
        self.assertEqual(packages["core"], (LIBRARIES / "core").resolve())
        # $KURSAL_PATH comes first: it overrides the manifest's roots.
        with mock.patch.dict(os.environ, {"KURSAL_PATH": f"/nonexistent:{root / 'local'}"}):
            packages = {p.name: p.root for p in resolve(root / "app").packages}
        self.assertEqual(packages["util"], (root / "local/util").resolve())
        self.assertEqual(packages["helper"], (root / "vendor/helper").resolve())
        app_manifest = (root / "app/kur.toml").resolve()
        cases = (
            ({"app/kur.toml": named("app", ["util"], ["../vendor", "../local"])},
             f"{app_manifest}: package util is in both {(root / 'vendor').resolve()} and {(root / 'local').resolve()}; give its path"),
            ({"app/kur.toml": named("app", ["missing"], ["../vendor"])},
             f"{app_manifest}: no package missing in KURSAL_PATH, the package roots or the toolchain's library"),
            ({"vendor/helper/kur.toml": named("helping")},
             f"{(root / 'vendor/helper/kur.toml').resolve()}: package helping was found as helper; name its directory "
             f"helping, or give its path"),
        )
        for changed, message in cases:
            with self.subTest(message=message), mock.patch.dict(os.environ, {"KURSAL_PATH": ""}):
                case = tree(dict(files, **changed))
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(message.replace(str(root), str(case))) + "$"):
                    resolve(case / "app")

    def test_another_package_beside_the_toolchain_comes_last(self):
        # `toml` is installed in the toolchain's library but is not part of the toolchain: any root has
        # it first, and another package may be named `toml`.
        text = '[package]\nname="{}"\nsource_root="."\n'
        files = {"app/kur.toml": text.format("app") + '[packages]\nroots = ["../vendor"]\n[dependencies.toml]\n',
                 "app/lib.kur": ""}
        vendored = {"vendor/toml/kur.toml": text.format("toml"), "vendor/toml/lib.kur": ""}
        for extra, where in (({}, LIBRARIES / "toml"), (vendored, None)):
            with self.subTest(vendored=bool(extra)), mock.patch.dict(os.environ, {"KURSAL_PATH": ""}):
                root = tree(dict(files, **extra))
                packages = {p.name: p.root for p in resolve(root / "app").packages}
                self.assertEqual(packages["toml"], (where or root / "vendor/toml").resolve())

    def test_a_module_or_dependency_is_named_as_a_path_writes_it(self):
        # A module named `my-mod`, `i32` or `match` is one no path can reach.
        for rel, segment in (("my-mod.kur", "my-mod"), ("i32.kur", "i32"), ("package.kur", "package"),
                             ("match/lib.kur", "match"), ("a.b.kur", "a.b"), ("ok/self.kur", "self")):
            with self.subTest(rel=rel):
                path = app("", {f"app/{rel}": ""})
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                        f"{(path / rel).resolve()}: module {segment} cannot be named in a path; it must be a name, "
                        f"and neither a keyword nor compiler-sealed") + "$"):
                    resolve(path)
        for alias in ("fn", "my-lib", "u8"):
            with self.subTest(alias=alias):
                path = tree(dict(LIB, **{"app/lib.kur": "", "app/kur.toml": f'[package]\nname="app"\nsource_root="."\n'
                                                                           f'[dependencies."{alias}"]\npath="../lib"\n'})) / "app"
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                        f"{(path / 'kur.toml').resolve()}: dependency {alias} cannot be named in a path; it must be a "
                        f"name, and neither a keyword nor compiler-sealed") + "$"):
                    resolve(path)

    def test_a_module_name_is_one_thing(self):
        # `a` would be the module in a path from the root and the declaration in a path from elsewhere.
        cases = (("fn a() -> u32 { 0 }\n", {"app/a.kur": ""}, "1:1: a is both a declaration and a module; rename one"),
                 ("use lib::shapes as a;\n", {"app/a.kur": ""}, "1:5: a is both an import and a module; rename one"),
                 ("exposed struct lib { x: u32 }\n", {}, "1:1: lib is both a declaration and a dependency; rename one"),
                 ("", {"app/lib/x.kur": ""}, "kur.toml: lib is both a module and a dependency; rename one"),
                 ("", {"app/a.kur": "fn b() -> u32 { 0 }\n", "app/a/b.kur": ""},
                  "a.kur:1:1: b is both a declaration and a module; rename one"))
        for source, extra, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(ResolveError, re.escape(message) + "$"):
                resolve(app(source, extra))
        resolve(app("use package::a;\nexport a;\n", {"app/a.kur": ""}))

    def test_each_name_a_package_is_found_by_is_its_name(self):
        # Two names that find one directory, through a link: the wrong one is reported whichever comes first.
        for order in (("wrong", "right"), ("right", "wrong")):
            with self.subTest(order=order), mock.patch.dict(os.environ, {"KURSAL_PATH": ""}):
                root = tree({"app/kur.toml": f'[package]\nname="app"\nsource_root="."\n[packages]\nroots = [".."]\n'
                                             + "".join(f"[dependencies.{d}]\n" for d in order), "app/lib.kur": "",
                             "right/kur.toml": '[package]\nname="right"\nsource_root="."\n', "right/lib.kur": ""})
                (root / "wrong").symlink_to(root / "right")
                with self.assertRaisesRegex(ResolveError, "^" + re.escape(
                        f"{(root / 'right/kur.toml').resolve()}: package right was found as wrong; name its directory "
                        f"right, or give its path") + "$"):
                    resolve(root / "app")

    def test_a_single_file_resolves_through_any_spelling_of_the_library(self):
        # A single file's `std` is known by its resolved directory, as a manifest's dependencies are, so
        # a library path through `..` or a link is still the toolchain's.
        root = tree({"three.kur": "fn main() -> i32 { 3i32 }\n", "sub/.keep": ""})
        (root / "link").symlink_to(LIBRARIES)
        for library in (root / "link", root / "sub" / ".." / "link"):
            with self.subTest(library=library), mock.patch("kursal.resolve.LIB", library):
                packages = resolve(root / "three.kur").packages
                self.assertEqual(packages[packages[0].deps["std"]].root, (LIBRARIES / "std").resolve())

    def test_modules_follow_paths(self):
        root = tree({"p/kur.toml": manifest("p"), "p/lib.kur": "", "p/a.kur": "", "p/b/lib.kur": "", "p/b/c.kur": ""})
        r = resolve(root / "p")
        self.assertEqual({m.path for m in r.scopes}, {(), ("a",), ("b",), ("b", "c")})

    def test_two_files_for_one_module(self):
        root = tree({"p/kur.toml": manifest("p"), "p/m.kur": "", "p/m/lib.kur": ""})
        with self.assertRaises(ResolveError):
            resolve(root / "p")

    def test_entry(self):
        root = tree({"p/kur.toml": manifest("p", ("core",), entry="package::run::main"), "p/lib.kur": "",
                     "p/run.kur": "fn main() -> i32 { 0i32 }\n"})
        self.assertEqual(resolve(root / "p").packages[0].entry_decl.name, "main")

    def test_an_entry_may_start_with_package(self):
        # A leading `package::` is the package itself, as in a path: `server::run::main` is in server/run.kur.
        root = tree({"p/kur.toml": manifest("p", ("core",), entry="package::server::run::main"), "p/lib.kur": "",
                     "p/server.kur": "fn main() -> i32 { 7i32 }\n",
                     "p/server/run.kur": "fn main() -> i32 { 19i32 }\n"})
        entry = resolve(root / "p").packages[0].entry_decl
        self.assertEqual((entry.module.path, entry.name), (("server", "run"), "main"))


class NameTests(unittest.TestCase):
    def test_references_resolve_across_packages(self):
        r = resolve(app("use lib::shapes::{Point, make as mk};\n"
                        "fn f(a: u32) -> Point { let p = mk(a); let n = p.x; Point::get(p) ; mk(n) }\n"))
        body = body_of(r, "f")
        call = body.stmts[0].value
        self.assertEqual((call.callee.ref[0], call.callee.ref[1].name), ("decl", "make"))
        self.assertEqual(call.args[0].ref, ("local", "a"))
        method = body.stmts[2].value.callee.ref[1]
        self.assertEqual((method.kind, method.name), ("method", "Point::get"))

    def test_variants_and_match_binders(self):
        r = resolve(app("use lib::shapes;\nfn f(s: shapes::Shape) -> u32 {\n"
                        "  match s { shapes::Shape::Dot(p) => 1u32, shapes::Shape::Empty => 0u32 } }\n"))
        arm = body_of(r, "f").tail.arms[0]
        kind, enum, variant = arm.cases[0].path.ref
        self.assertEqual((kind, enum.name, variant), ("variant", "Shape", "Dot"))

    def test_type_parameters_and_brands(self):
        r = resolve(tree({"app/kur.toml": manifest("app", ["core"]),
                          "app/lib.kur": "forall T, 'k. fn f(x: T, b: core::cap::Brand['k], n: u32) -> T { x }\n"}) / "app")
        fn = r.scopes[ModuleId(0)].decls["f"].node
        self.assertEqual([p.type.ref for p in fn.params], [("param", "T"), ("builtin", "Brand"), ("prim", "u32")])

    def test_shadowing_locals(self):
        r = resolve(app("fn g() -> u32 { 0u32 }\nfn f() -> u32 { let g = 1u32; g }\n"))
        self.assertEqual(body_of(r, "f").tail.ref, ("local", "g"))

    def test_glob_import(self):
        r = resolve(app("use lib::shapes::*;\nfn f(a: u32) -> Point { make(a) }\n"))
        self.assertIsInstance(body_of(r, "f").tail.callee.ref[1], Decl)

    def test_modules_that_glob_each_other(self):
        a = {"app/a.kur": "use package::*;\nfn y() -> u32 { x() }\n"}
        r = resolve(app("use package::a::*;\nfn x() -> u32 { 0u32 }\nfn f() -> u32 { y() }\n", a))
        self.assertEqual(body_of(r, "f").tail.callee.ref[1].name, "y")
        with self.assertRaisesRegex(ResolveError, "2:17: unknown name X$"):
            resolve(app("use package::a::*;\nfn f() -> u32 { X() }\n", {"app/a.kur": "use package::*;\n"}))

    def test_unknown_name(self):
        with self.assertRaises(ResolveError):
            resolve(app("fn f() -> u32 { nothing() }\n"))

    def test_a_linear_type_is_named_with_its_bang(self):
        lin = {"app/a.kur": "exposed struct L! { x: u32 }\nenum E! { A, B }\nexposed impl L! { fn new() -> L! { L!.{ x: 0 } } }\n"}
        r = resolve(app("use package::a::{L!, E! as F!};\nfn f(l: L!) -> L! { let { x } = l; L!::new() }\n"
                        "fn g(e: F!) -> u32 { match e { F!::A => 0, F!::B => 1 } }\n", lin))
        self.assertEqual(r.scopes[ModuleId(0, ("a",))].decls["L!"].name, "L!")
        cases = (
            ("use package::a::L;\nfn f(l: L) -> u32 { 0 }\n", "unknown or private member L of a; the linear type is L!"),
            ("use package::a::*;\nfn f(l: L) -> u32 { 0 }\n", "unknown name L; the linear type is L!"),
            ("use package::a::L!;\nfn f() -> u32 { L::new().x }\n", "unknown name L::new; the linear type is L!"),
            ("use package::a::E!;\nfn f(e: E!) -> u32 { match e { E::A => 0, _ => 1 } }\n",
             "unknown name E::A; the linear type is E!"),
            ("use lib::shapes::Point!;\nfn f(p: Point!) -> u32 { 0 }\n", "unknown or private member Point! of shapes; Point is not a linear type"),
            ("use lib::shapes::Point;\nfn f(p: Point!) -> u32 { 0 }\n", "unknown name Point!; Point is not a linear type"),
            ("fn f() -> u32 { nothing!() }\n", "unknown name nothing!$"),
            ("use package::a::L! as M;\n", "the alias M of L! must end with !"),
            ("use lib::shapes::Point as Q!;\n", "the alias Q! of Point must not end with !"),
        )
        for source, message in cases:
            with self.subTest(source=source), self.assertRaisesRegex(ResolveError, message):
                resolve(app(source, lin))

    def test_packages_that_depend_on_each_other(self):
        """Two packages may depend on each other, and a package on itself: each package is loaded once
        and keeps its own namespace, and a module it keeps private stays private to the other."""
        files = {"a/kur.toml": manifest("a", ["b", "a"]), "b/kur.toml": manifest("b", ["a"]),
                 "a/lib.kur": "struct T { n: u32 }\nfn one() -> u32 { 1 }\nfn f() -> u32 { b::g() + a::one() }\nexport T;\nexport one;\n",
                 "a/hidden.kur": "fn secret() -> u32 { 0 }\n",
                 "b/lib.kur": "use a::T;\nfn g() -> u32 { a::one() }\nfn h(t: T) -> T { t }\nexport g;\n"}
        r = resolve(tree(files) / "a")
        self.assertEqual([(p.name, p.deps) for p in r.packages], [("a", {"b": 1, "a": 0}), ("b", {"a": 0})])
        self.assertEqual(body_of(r, "f").tail.left.callee.ref[1].module, ModuleId(1))
        g = r.scopes[ModuleId(1)].decls["g"].node.body
        self.assertEqual(g.tail.callee.ref[1].module, ModuleId(0))
        files["b/lib.kur"] = "fn peek() -> u32 { a::hidden::secret() }\n"
        with self.assertRaisesRegex(ResolveError, "unknown or private member hidden of a$"):
            resolve(tree(files) / "a")

    def test_private_module_of_a_dependency(self):
        with self.assertRaises(ResolveError):
            resolve(app("fn f() -> u32 { lib::hidden::secret() }\n"))

    def test_duplicate_alias(self):
        with self.assertRaisesRegex(ResolveError, "2:5: duplicate import Point$"):
            resolve(app("use lib::shapes::Point;\nuse lib::shapes::Point;\n"))

    def test_sealed_alias(self):
        with self.assertRaisesRegex(ResolveError, "1:5: Copy is compiler-sealed$"):
            resolve(app("use lib::shapes::Point as Copy;\n"))

    def test_a_declaration_takes_no_sealed_name(self):
        # A builtin trait, `Never` or a primitive is the compiler's in every module: a declaration under
        # its name would mean the builtin in some positions and itself in others.
        for source, message in (("trait Sized { fn a(x: i32) -> i32; }\n", "1:1: Sized is compiler-sealed$"),
                                ("exposed struct Never { x: i32 }\n", "1:1: Never is compiler-sealed$"),
                                ("exposed struct u8 { x: i32 }\n", "1:1: u8 is compiler-sealed$"),
                                ("fn Atomic() -> i32 { 0 }\n", "1:1: Atomic is compiler-sealed$"),
                                ("use lib::shapes::Point as bool;\n", "1:5: bool is compiler-sealed$"),
                                # nor is a type parameter one
                                ("forall u8. fn f(x: u8) -> u8 { x }\n", "1:12: u8 is compiler-sealed$"),
                                ("forall T, Never. exposed struct P { x: T }\n", "1:18: Never is compiler-sealed$"),
                                ("exposed struct P { x: u32 }\nforall Copy. impl P { fn f(self) -> u32 { 0 } }\n",
                                 "2:14: Copy is compiler-sealed$")):
            with self.subTest(source=source), self.assertRaisesRegex(ResolveError, message):
                resolve(app(source))

    def test_a_name_two_globs_bring_in_is_ambiguous(self):
        # Which of two globbed names a use means would depend on the order of the `use`s, and a library
        # adding an item could change what an unrelated name means; a name only one glob has, a local
        # declaration, and two globs that bring in the same item stay as they were.
        two = {"app/a.kur": "fn f() -> u32 { 1u32 }\nfn only_a() -> u32 { 5u32 }\n", "app/b.kur": "fn f() -> u32 { 2u32 }\n"}
        globs = "use package::a::*;\nuse package::b::*;\n"
        with self.assertRaisesRegex(ResolveError, "3:17: f is ambiguous: the globs at 1:5 and 2:5 both bring one in; "
                                                  "import the one meant by name$"):
            resolve(app(globs + "fn g() -> u32 { f() }\n", two))
        for source, extra in ((globs + "fn g() -> u32 { only_a() }\n", {}),
                              (globs + "fn f() -> u32 { 7u32 }\nfn g() -> u32 { f() }\n", {}),
                              (globs + "fn g() -> u32 { f() }\n", {"app/b.kur": "use package::a::f;\n"})):
            with self.subTest(source=source, extra=extra):
                resolve(app(source, dict(two, **extra)))

    def test_alias_cycle(self):
        with self.assertRaisesRegex(ResolveError, "2:17: import cycle at X$"):
            resolve(app("use package::a::X;\nfn f() -> u32 { X.() }\n",
                        {"app/a.kur": "use package::X;\n"}))

    def test_struct_literal_needs_a_struct(self):
        with self.assertRaises(ResolveError):
            resolve(app("use lib::shapes::make;\nfn f() -> u32 { make.{ x: 1u32 } }\n"))

    def test_an_inherent_impl_is_in_the_package_of_its_type(self):
        resolve(app("struct Mine { x: u32 }\nimpl Mine { fn get(self) -> u32 { 0u32 } }\n"
                    "trait Show { fn show(x: Self) -> u32; }\nforall M where Show[M]. impl M { fn twice(self) -> u32 { 0u32 } }\n"))
        cases = (
            ("use lib::shapes::Point;\nimpl Point { fn other(self) -> u32 { 0u32 } }\n",
             "2:6: an inherent impl of Point belongs in the package that declares it$"),
            ("impl u32 { fn twice(self) -> u32 { self } }\n", "1:6: an inherent impl of u32 belongs in core$"),
        )
        for source, message in cases:
            with self.subTest(source=source), self.assertRaisesRegex(ResolveError, message):
                resolve(app(source))

    def test_only_a_tuple_or_a_variant_is_constructed_and_never_called(self):
        pair = {"app/a.kur": "tuple Pair(u32, u32);\n"}
        resolve(app("use package::a::Pair;\nuse lib::shapes::{Shape, make};\n"
                    "fn f() -> Pair { let s = Shape::Dot.(make(1u32)); Pair.(1u32, 2u32) }\n", pair))
        cases = (
            ("use package::a::Pair;\nfn f() -> Pair { Pair(1u32, 2u32) }\n",
             "2:18: `Pair` is a constructor; write `Pair\\.\\(\\.\\.\\.\\)`$"),
            ("use lib::shapes;\nfn f(p: shapes::Point) -> u32 { let s = shapes::Shape::Dot(p); 0u32 }\n",
             "2:41: `shapes::Shape::Dot` is a constructor; write `shapes::Shape::Dot\\.\\(\\.\\.\\.\\)`$"),
            ("use lib::shapes::make;\nfn f() -> u32 { let p = make.(1u32); 0u32 }\n",
             "2:25: `make` is not a tuple or an enum variant; write `make\\(\\.\\.\\.\\)`$"),
            ("fn f(g: fn(u32) -> u32) -> u32 { g.(1u32) }\n",
             "1:34: `g` is not a tuple or an enum variant; write `g\\(\\.\\.\\.\\)`$"),
        )
        for source, message in cases:
            with self.subTest(source=source), self.assertRaisesRegex(ResolveError, message):
                resolve(app(source, pair))


def error_of(path):
    try:
        resolve(path)
    except ResolveError as error:
        return str(error)
    raise AssertionError("resolution succeeded")


class DiagnosticTests(unittest.TestCase):
    def test_an_impl_target_error_names_its_file(self):
        # An `impl` of a linear type spelled without its `!`, in a module other than lib.kur: the error
        # used to carry no file. Its methods still reach the type, so their uses report nothing more.
        path = app("use package::a;\n", {"app/a.kur": "struct L! { x: u32 }\nimpl L { fn get(self) -> u32 { 0 } }\n"
                                                      "fn f(l: L!) -> u32 { L!::get(l) }\n"})
        self.assertEqual(error_of(path), f"{path / 'a.kur'}:2:6: unknown name L; the linear type is L!")

    def test_errors_are_reported_together_in_source_order(self):
        path = app("use package::a;\nfn f(x: Nothing) -> u32 { nothing() }\n",
                   {"app/a.kur": "struct L! { x: u32 }\nstruct S { l: L, m: Missing }\n"})
        self.assertEqual(error_of(path).splitlines(), [
            f"{path / 'a.kur'}:2:15: unknown name L; the linear type is L!",
            f"{path / 'a.kur'}:2:21: unknown name Missing",
            f"{path / 'lib.kur'}:2:9: unknown name Nothing",
            f"{path / 'lib.kur'}:2:27: unknown name nothing",
        ])

    def test_errors_past_the_limit_are_counted(self):
        lines = error_of(app("".join(f"fn f{i}() -> u32 {{ g{i}() }}\n" for i in range(23)))).splitlines()
        self.assertEqual((len(lines), lines[-1]), (21, "and 3 more errors"))

    def test_every_use_names_something_used_or_not(self):
        a = {"app/a.kur": "struct X { x: u32 }\n"}
        path = app("use package::a::{X, Missing};\n", a)
        self.assertEqual(error_of(path), f"{path / 'lib.kur'}:1:21: unknown or private member Missing of a")
        path = app("use package::nowhere::*;\nuse package::a::X::*;\n", a)
        self.assertEqual(error_of(path).splitlines(), [
            f"{path / 'lib.kur'}:1:5: unknown or private member nowhere of app",
            f"{path / 'lib.kur'}:2:5: package::a::X is not a module",
        ])
        path = app("export absent;\n")
        self.assertEqual(error_of(path), f"{path / 'lib.kur'}:1:8: unknown name absent")

    def test_a_source_is_utf8_and_readable(self):
        path = app("fn f() -> u32 { 0 }\n", {"app/a.kur": ""})
        (path / "a.kur").write_bytes(b"fn g() -> u32 { 0 } // \xff\n")
        self.assertEqual(error_of(path), f"{path / 'a.kur'} is not valid UTF-8")
        directory = tree({}) / "x.kur"
        directory.mkdir()
        self.assertEqual(error_of(directory), f"cannot read {directory}")

    def test_a_hint_names_the_use_that_imports_the_other_spelling(self):
        path = app("use package::a::X;\nfn f(x: X!) -> u32 { 0 }\nfn g(x: X) -> u32 { 0 }\n", {"app/a.kur": "enum X! { V }\n"})
        self.assertEqual(error_of(path).splitlines(), [
            f"{path / 'lib.kur'}:1:5: unknown or private member X of a; the linear type is X!",
            f"{path / 'lib.kur'}:2:9: unknown name X!; the linear type is X!, imported as X at {path / 'lib.kur'}:1:5",
            f"{path / 'lib.kur'}:3:9: unknown or private member X of a; the linear type is X!, imported as X at "
            f"{path / 'lib.kur'}:1:5",
        ])


if __name__ == "__main__":
    unittest.main()
