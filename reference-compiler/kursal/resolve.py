"""Packages and names: load the package graph, assign each source file its
module, and resolve every type and value path to what it names.

Each resolved node gets a `ref` attribute:
  ("decl", Decl)              a declaration (struct, enum, tuple, fn, extern, trait, const, method)
  ("variant", Decl, name)     an enum variant
  ("trait_method", Decl, name)  a trait's method, `Trait::method`
  ("assoc", param, name)      a member of a type parameter, found by inference
  ("param", name)             a type parameter in scope
  ("local", name)             a local value
  ("prim", name)              a primitive type
  ("builtin", name)           a name the compiler gives meaning: `Copy`, `Exposed`, `Sized`, `Atomic`,
                              `AtomicInteger`, `Never`, and what
                              `builtin::name` names in package core (`Brand`, `fresh`, ...)
"""

from __future__ import annotations

import os
import re
import tomllib
from collections.abc import Callable, Iterator, Sequence, Set
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Literal, Never, cast, Optional
from pathlib import Path
from . import syntax as S
from .sexpr import KursError, Position, counted, located
from .core import BIT_COUNTS, FLOAT_OPS, ModuleId, new_compilation
from .parser import KEYWORDS
from .lang import CORE, LANG_ITEMS, PRELUDE, canonical, needs_core

PRIMS = {"i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize", "f32", "f64", "bool"}
# Always in scope, like the primitives: the type `Never` and the traits.
NEVER = "Never"

BUILTIN_TRAITS = {"Copy", "Exposed", "Sized", "Atomic", "AtomicInteger"}
# What `builtin::name` names. Only package `core` writes such a path, and it exports each builtin from
# the module it belongs to (`export builtin::NonNull;` in core::ptr); everyone else imports it from there.
BUILTIN_TYPES = {"Brand", "NonNull", "Obligation", "Ownership"}
BUILTIN_VALUES = {"fresh", "static_brand", "obligation", "ownership", "sizeof", "alloca", "enum_variant", "fence", "load_volatile", "store_volatile",
                  "trap", *BIT_COUNTS, *FLOAT_OPS}


def sealed(name: str) -> bool:
    """Whether `name` is the compiler's in every module, so that no declaration or import takes it: a
    name resolution reads before any scope (`package`, `builtin`, a primitive, `Never`, a builtin
    trait). A declaration under it would mean the builtin in some positions and itself in others."""
    return name in ("package", "builtin", NEVER) or name in PRIMS or name in BUILTIN_TRAITS


def nameable(name: str) -> bool:
    """Whether a path can name a module or package `name`: a name, and neither a keyword nor sealed."""
    return (re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) is not None and name not in KEYWORDS and not sealed(name)
            and name not in PRELUDE)


NOT_NAMEABLE = "it must be a name, and neither a keyword nor compiler-sealed"

# The builtin types an impl may give methods, as it may a primitive: `impl NonNull[T]` in core::ptr.
OWNED_BUILTINS = {"NonNull"}
# Resolution, and then signatures, report at most this many errors, in source order, and how many more they found.
ERROR_LIMIT = 20
LIB = Path(os.environ.get("KURSAL_LIB") or Path(__file__).resolve().parents[2] / "lib")


class ResolveError(KursError):
    pass


class AmbiguousError(ResolveError):
    """A name two glob imports bring in, naming different things: an error wherever it is used, which
    no glob search skips past as it skips a glob that lacks the name."""


@dataclass(eq=False)
class Decl:
    kind: str              # struct enum tuple alias premise fn extern trait const method
    module: ModuleId
    name: str              # a method's name is `Target::method`
    node: NamedItem
    impl: Optional[S.Impl] = None    # a method's or associated const's Impl
    # A method's or associated const's exposure, its impl's: ("owner", its module) for a bare impl,
    # ("within", scope) for `exposed(scope)`, None for `exposed` and for every other declaration.
    exposure: Optional[tuple[Literal["owner", "within"], ModuleId]] = None

    def __repr__(self) -> str:
        return f"Decl({self.kind} {self.module.package}:{'::'.join(self.module.path)}::{self.name})"


@dataclass
class Package:
    id: int
    name: str
    root: Path             # its directory
    source_root: Path
    deps: dict[str, int]             # alias -> package id
    entry: Optional[S.NamePath] = None    # an executable's entry path
    files: dict[ModuleId, Path] = field(default_factory=dict)  # ModuleId -> source path
    entry_decl: Optional[Decl] = None
    manifest: Optional[Path] = None    # its kur.toml, or its one .kur file
    link_flags: list[str] = field(default_factory=list)  # C compiler arguments after the source files
    c_sources: list[Path] = field(default_factory=list)  # package-relative C sources linked into executables
    # The C functions this package's `[package.runtime]` names, by hook (`RUNTIME_HOOKS`), if it has one.
    runtime: Optional[dict[str, str]] = None
    # The C functions this package's `[package.heap]` names, by role (`HEAP_FUNCTIONS`), if it has one.
    heap: Optional[dict[str, str]] = None
    # The dependencies its manifest trusts (`trusted = true`), by package id.
    trusts: set[int] = field(default_factory=set)
    # Whether its manifest gives up trust (`[package] trusted = false`).
    gives_up: bool = False
    # The C hooks its manifest uses (`TRUST_HOOKS`), in that order.
    hooks: list[str] = field(default_factory=list)
    # Whether it may contain `unsafe` and `extern` and use the C hooks (`trust`).
    trusted: bool = False


@dataclass
class Scope:
    """One module's namespace."""
    module: ModuleId
    decls: dict[str, Decl] = field(default_factory=dict)     # name -> Decl
    imports: dict[str, S.NamePath] = field(default_factory=dict)   # alias -> path
    import_pos: dict[str, Position] = field(default_factory=dict)  # alias -> where its `use` names it
    globs: list[S.NamePath] = field(default_factory=list)     # paths
    glob_pos: list[Position] = field(default_factory=list)    # where each glob's `use` starts
    exports: set[str] = field(default_factory=set)
    items: list[S.Item] = field(default_factory=list)


type NamedItem = (S.Struct | S.EnumDecl | S.TupleDecl | S.TypeAlias | S.PremiseDecl | S.Fn | S.Extern | S.TraitDecl
                  | S.Const)
type Target = Decl | ModuleId | S.VariantRef | S.TraitMethodRef | S.BuiltinRef
type LookupKey = (
    tuple[Literal["path"], ModuleId, S.NamePath]
    | tuple[Literal["import"], ModuleId, str]
    | tuple[Literal["export"], ModuleId, str]
)


def fail(message: str, pos: Optional[Position] = None) -> Never:
    raise ResolveError(message, pos)


def listed(names: Sequence[str]) -> str:
    """`names` as a message lists them: `a`, `a and b`, `a, b and c`."""
    return names[0] if len(names) == 1 else f"{', '.join(names[:-1])} and {names[-1]}"


# ------------------------------------------------------------ the graph --

def _table(value: object, where: str) -> dict[str, object]:
    if not isinstance(value, dict):
        fail(f"{where}: expected a table")
    entries = cast(dict[object, object], value)
    result: dict[str, object] = {}
    for key, item in entries.items():
        if not isinstance(key, str):
            fail(f"{where}: expected a string key")
        result[key] = item
    return result


def _string(table: dict[str, object], manifest: Path, key: str, default: Optional[str] = None) -> str:
    value = table.get(key, default)
    if not isinstance(value, str):
        fail(f"{manifest}: manifest {key} must be a string")
    return value


# The hooks a package's `[package.runtime]` may name, each a C function an executable's C `main` calls:
# `start` first, `exit` with the exit status instead of returning it, and `trap` with the function's
# name when a check fails instead of the trap instruction alone. The packages of a build decide its
# runtime, and at most one supplies it; a hook no package names is left out.
RUNTIME_HOOKS = ("start", "exit", "trap")


def _runtime(info: dict[str, object], manifest: Path) -> Optional[dict[str, str]]:
    if "runtime" not in info:
        return None
    table = _table(info["runtime"], f"{manifest}: package.runtime")
    unknown = sorted(set(table) - set(RUNTIME_HOOKS))
    if unknown:
        fail(f"{manifest}: unknown manifest key{'s' if len(unknown) > 1 else ''} {listed(unknown)}")
    hooks = {hook: _string(table, manifest, hook) for hook in RUNTIME_HOOKS if hook in table}
    for hook, name in hooks.items():
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
            fail(f"{manifest}: manifest runtime {hook} must be a C identifier")
    return hooks


# The functions a package's `[package.heap]` names, all three, each a C function `alloc::heap` calls
# as C's `malloc`, `realloc` and `free` are called: `allocate` with a size, never 0, for a block aligned
# for any type, or null; `reallocate` with such a block and a new size, never 0, for the block moved
# or not, or null with the block left as it was; `free` with such a block. The packages of a build
# decide its heap, and at most one supplies it.
HEAP_FUNCTIONS = ("allocate", "reallocate", "free")


def _heap(info: dict[str, object], manifest: Path) -> Optional[dict[str, str]]:
    if "heap" not in info:
        return None
    table = _table(info["heap"], f"{manifest}: package.heap")
    unknown = sorted(set(table) - set(HEAP_FUNCTIONS))
    if unknown:
        fail(f"{manifest}: unknown manifest key{'s' if len(unknown) > 1 else ''} {listed(unknown)}")
    functions = {role: _string(table, manifest, role) for role in HEAP_FUNCTIONS}
    for role, name in functions.items():
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
            fail(f"{manifest}: manifest heap {role} must be a C identifier")
    return functions


def runtime_of(packages: list[Package]) -> dict[str, str]:
    """The hooks of the runtime the package that supplies one names, and the functions of the heap the
    package that supplies one names (`HEAP_FUNCTIONS`), by hook or role; none for either that no package
    supplies."""
    supplied = [package for package in packages if package.runtime is not None]
    if len(supplied) > 1:
        fail(f"packages {supplied[0].name} and {supplied[1].name} both supply a runtime ([package.runtime])")
    heaps = [package for package in packages if package.heap is not None]
    if len(heaps) > 1:
        fail(f"packages {heaps[0].name} and {heaps[1].name} both supply a heap ([package.heap])")
    return {**(supplied[0].runtime or {} if supplied else {}), **(heaps[0].heap or {} if heaps else {})}


def _strings(table: dict[str, object], manifest: Path, key: str) -> list[str]:
    values = table.get(key, [])
    if not isinstance(values, list) or any(not isinstance(value, str) or not value or "\x00" in value for value in values):
        fail(f"{manifest}: manifest {key} must be an array of nonempty strings without NUL")
    return cast(list[str], values)


def _flag(table: dict[str, object], manifest: Path, key: str) -> bool:
    value = table.get(key, False)
    if not isinstance(value, bool):
        fail(f"{manifest}: manifest {key} must be true or false")
    return value


# The toolchain packages, trusted in every build: the packages in these directories of the toolchain's
# library, and no others installed there.
TOOLCHAIN = ("core", "alloc", "libc", "std")

# The manifest keys of the C hooks, which only a trusted package may use, each with how a message names it.
TRUST_HOOKS = {"runtime": "[package.runtime]", "heap": "[package.heap]", "link_flags": "link_flags",
               "c_sources": "c_sources"}


# The C names only the toolchain declares externs under: `alloc::heap`'s `kur_heap_allocate`, which the
# backend defines as the build's heap function, and the C the toolchain links.
TOOLCHAIN_C_PREFIX = "kur_"


def is_toolchain(package: Package) -> bool:
    return any(package.root == (LIB / name).resolve() for name in TOOLCHAIN)


def trusted_ids(packages: list[Package], grants: Set[tuple[int, int]] = frozenset()) -> set[int]:
    """The packages trusted: the package built unless it gives up trust, the toolchain, and each package a
    trusted package's manifest trusts unless it gives up trust. `grants` adds, as pairs of ids, trust its
    manifests do not give."""
    pending = [p.id for p in packages[:1] if not p.gives_up] + [p.id for p in packages if is_toolchain(p)]
    trusted: set[int] = set()
    while pending:
        id = pending.pop()
        if id in trusted:
            continue
        trusted.add(id)
        given = packages[id].trusts | {d for p, d in grants if p == id}
        pending.extend(d for d in sorted(given) if not packages[d].gives_up)
    return trusted


def trust(packages: list[Package]) -> None:
    """Sets which packages are trusted (`trusted_ids`)."""
    for id in trusted_ids(packages):
        packages[id].trusted = True


def refusal(packages: list[Package], package: Package, what: str) -> str:
    """Why the untrusted `package` may not use `what`, and what would let it."""
    if package.gives_up:
        note = f"{package.manifest} gives up trust with trusted = false"
    else:
        dependents = [q for q in packages if package.id in q.deps.values()]
        trusting = [q for q in dependents if q.trusted]
        if trusting:
            alias = min(a for a, d in trusting[0].deps.items() if d == package.id)
            note = f"set trusted = true under [dependencies.{alias}] in {trusting[0].manifest}"
        else:
            names = [q.name for q in dependents]
            note = f"no trusted package depends on it, and {listed(names)} {'is' if len(names) == 1 else 'are'} not trusted"
    return f"package {package.name} is not trusted, so it cannot use {what}; {note}"


def read_source(path: Path) -> str:
    """The text of the file at `path`, which must be UTF-8."""
    try:
        data = path.read_bytes()
    except OSError:
        fail(f"cannot read {path}")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        fail(f"{path} is not valid UTF-8")


def _manifest(path: Path) -> dict[str, object]:
    text = read_source(path)
    try:
        # tomllib returns dynamic values. Validate them as objects at this boundary.
        document = cast(object, tomllib.loads(text))
    except tomllib.TOMLDecodeError as error:
        # Its message ends `(at line N, column M)`, or `(at end of document)`: the last line.
        where = str(error).rsplit("(at line ", 1)
        line = int(where[1].split(",")[0]) if len(where) == 2 else text.replace("\r\n", "\n").count("\n") + 1
        fail(f"{path}:{line}: invalid manifest")
    return _table(document, str(path))


def _exists(path: Path) -> bool:
    """Whether `path` names anything. An error other than its absence (ENOENT, ENOTDIR) stops resolution:
    the file may be there."""
    try:
        path.stat()
    except (FileNotFoundError, NotADirectoryError):
        return False
    except OSError as error:
        fail(f"cannot read {path} (error {error.errno})")
    return True


def package_roots(manifest: Optional[Path]) -> list[list[Path]]:
    """Where a dependency written by name is looked for, in tiers searched in order: the directories
    of `$KURSAL_PATH` (separated by `:`), then the `roots` the build's root manifest lists under
    `[packages]`. The toolchain's library comes before both for the toolchain's names, and after both
    for any other package installed there."""
    env = [Path(d).resolve() for d in os.environ.get("KURSAL_PATH", "").split(":") if d]
    listed_roots: list[Path] = []
    if manifest is not None and _exists(manifest):
        config = _manifest(manifest)
        table = _table(config.get("packages", {}), f"{manifest}: packages")
        listed_roots = [(manifest.parent / d).resolve() for d in _strings(table, manifest, "roots")]
    return [env, listed_roots]


def find_package(name: str, manifest: Path, roots: list[list[Path]]) -> Path:
    """The directory of the package a dependency names without a path: for a toolchain package, the
    toolchain's library's, which no root may shadow; else the one in the first tier of `roots` that has
    it, and last the toolchain's library's, where two roots of one tier that both have it are an error."""
    library = LIB / name
    if name in TOOLCHAIN and _exists(library / "kur.toml"):
        return library.resolve()
    for tier in [*roots, [LIB]]:
        found: list[Path] = []
        for root in tier:
            candidate = (root / name).resolve()
            if _exists(candidate / "kur.toml") and candidate not in found:
                found.append(candidate)
        if len(found) > 1:
            fail(f"{manifest}: package {name} is in both {found[0].parent} and {found[1].parent}; give its path")
        if found:
            return found[0]
    fail(f"{manifest}: no package {name} in KURSAL_PATH, the package roots or the toolchain's library")


def load(path: str | Path, enforce: bool = True) -> list[Package]:
    """The package graph rooted at a package directory, its kur.toml, or one .kur file. A single file
    depends on the standard library `std` when one is installed (KURSAL_LIB). A dependency with a
    `path` is the package there; one without is found by its name (`package_roots`). Which packages are
    trusted is set (`trust`), and unless `enforce` is false an untrusted package's manifest may use no C
    hook; its source is the resolver's to check."""
    path = Path(path).resolve()
    packages: list[Package] = []
    by_dir: dict[Path, int] = {}
    root_manifest = None if path.suffix == ".kur" else path if path.suffix == ".toml" else path / "kur.toml"
    roots = package_roots(root_manifest)
    by_name: list[tuple[int, str]] = []          # each package found by name, with each name it was found by

    def add(manifest: Path, name: Optional[str] = None, source_root: Optional[Path] = None,
            deps: Optional[dict[str, Path]] = None, entry: Optional[S.NamePath] = None) -> int:
        root = manifest.parent
        if root in by_dir and manifest.suffix == ".toml":
            return by_dir[root]
        package = Package(len(packages), name or root.name, root, source_root or root, {}, entry, manifest=manifest)
        packages.append(package)
        if manifest.suffix == ".toml":
            by_dir[root] = package.id
            config = _manifest(manifest)
            info = _table(config.get("package", {}), f"{manifest}: package")
            specs = {alias: _table(spec, f"{manifest}: {alias}")
                     for alias, spec in _table(config.get("dependencies", {}), f"{manifest}: dependencies").items()}
            packages_table = _table(config.get("packages", {}), f"{manifest}: packages")
            unknown = (set(config) - {"package", "dependencies", "packages"}
                       | set(info) - {"name", "kind", "source_root", "entry", "link_flags", "c_sources", "runtime", "heap",
                                     "trusted"}
                       | set(packages_table) - {"roots"}
                       | {key for spec in specs.values() for key in spec if key not in ("path", "trusted")})
            if unknown:
                fail(f"{manifest}: unknown manifest key{'s' if len(unknown) > 1 else ''} {listed(sorted(unknown))}")
            for alias in specs:
                if not nameable(alias):
                    fail(f"{manifest}: dependency {alias} cannot be named in a path; {NOT_NAMEABLE}")
            package.name = _string(info, manifest, "name")
            package.source_root = (root / _string(info, manifest, "source_root", "src")).resolve()
            package.link_flags = _strings(info, manifest, "link_flags")
            package.c_sources = [(root / source).resolve() for source in _strings(info, manifest, "c_sources")]
            package.runtime = _runtime(info, manifest)
            package.heap = _heap(info, manifest)
            if _flag(info, manifest, "trusted"):
                fail(f"{manifest}: a package cannot trust itself; [package] trusted can only be false")
            package.gives_up = "trusted" in info
            package.hooks = [key for key in TRUST_HOOKS if key in info]
            trusted = {alias for alias, spec in specs.items() if _flag(spec, manifest, "trusted")}
            kind = _string(info, manifest, "kind", "library")
            if kind not in ("library", "executable"):
                fail(f"{manifest}: manifest kind must be \"library\" or \"executable\"")
            if kind == "executable":
                # `package::` before the path, as code may write it, is the package itself.
                written = _string(info, manifest, "entry").split("::")
                package.entry = tuple(written[1:] if written[0] == "package" else written)
                if not package.entry:
                    fail(f"{manifest}: manifest entry names no function")
            elif "entry" in info:
                fail(f"{manifest}: manifest entry is only for kind \"executable\"")
            _strings(packages_table, manifest, "roots")
            deps = {alias: (root / _string(spec, manifest, "path")).resolve() if "path" in spec
                    else find_package(alias, manifest, roots) for alias, spec in specs.items()}
            named_deps = {alias for alias, spec in specs.items() if "path" not in spec}
        else:
            named_deps = set(deps or {})
            trusted = set()
        for alias, target in (deps or {}).items():
            manifest_path = target if target.suffix == ".toml" else target / "kur.toml"
            package.deps[alias] = add(manifest_path)
            if alias in named_deps:
                by_name.append((package.deps[alias], alias))
            if alias in trusted:
                if is_toolchain(packages[package.deps[alias]]):
                    fail(f"{manifest}: {alias} is a toolchain package, which is always trusted; remove its trusted = true")
                package.trusts.add(package.deps[alias])
        return package.id

    if path.suffix == ".kur":
        items = S.parse(read_source(path), str(path))
        main = any(isinstance(i, S.Fn) and i.name == "main" for i in items)
        std = {"std": find_package("std", path, roots)} if _exists(LIB / "std" / "kur.toml") else {}
        add(path, path.stem, path.parent, std, ("main",) if main else None)
        packages[0].files[ModuleId(0)] = path
    else:
        add(path if path.suffix == ".toml" else path / "kur.toml")
    for package in packages:
        if not package.files:
            package.files = discover(package)
            if ModuleId(package.id) not in package.files:
                fail(f"package {package.name} has no lib.kur in {package.source_root}")
    # A package is known by its name: in every qualified name, and `core` by its privileges and lang
    # items. So the name is one path segment, no two packages share one, and a toolchain package's name
    # is that package's alone, whether or not the toolchain's library has it.
    for id, name in by_name:
        if packages[id].name != name:
            fail(f"{packages[id].manifest}: package {packages[id].name} was found as {name}; name its directory "
                 f"{packages[id].name}, or give its path")
    named: dict[str, Package] = {}
    for package in packages:
        if not nameable(package.name):
            fail(f"{package.manifest}: package {package.name} cannot be named in a path; {NOT_NAMEABLE}")
        other = named.setdefault(package.name, package)
        if other is not package:
            fail(f"packages {other.manifest} and {package.manifest} are both named {package.name}")
        library = (LIB / package.name).resolve()
        if package.name in TOOLCHAIN and package.root != library:
            fail(f"{package.manifest}: package {package.name} has the name of the toolchain's library in {library}")
    trust(packages)
    for package in packages:
        if enforce and not package.trusted and package.hooks:
            fail(f"{package.manifest}: {refusal(packages, package, TRUST_HOOKS[package.hooks[0]])}")
    runtime_of(packages)
    return packages


def trust_uses(package: Package) -> list[str]:
    """What in `package` only a trusted package may use: how many `unsafe` and `extern` tokens, then its C
    hooks."""
    from .parser import TRUST_TOKENS, tokens
    counts = dict.fromkeys(TRUST_TOKENS, 0)
    for file in package.files.values():
        for token in tokens(read_source(file), str(file)):
            if token.kind in counts:
                counts[token.kind] += 1
    return [f"{n} {word}" for word, n in counts.items() if n] + [TRUST_HOOKS[h] for h in package.hooks]


def trust_report(path: str | Path) -> str:
    """What `kursal trust` prints: the build's packages as a tree of dependencies, each with its directory,
    why it is or is not trusted, and what in it only a trusted package may use. A package reached again is
    named, not shown again. Nothing is checked past the tokens."""
    packages = load(path, enforce=False)
    uses = {package.id: trust_uses(package) for package in packages}

    def line(package: Package) -> str:
        if package.id == 0:
            why = "build root"
        elif is_toolchain(package):
            why = "toolchain"
        elif package.trusted:
            why = "trusted by " + listed([q.name for q in packages if q.trusted and package.id in q.trusts])
        else:
            why = "untrusted"
        if package.gives_up:
            why += ", gave up trust"
        if uses[package.id]:
            why += "; uses " + ", ".join(uses[package.id]) + ("" if package.trusted else ", which it may not")
        # A trusted package's grants are trust it exercises, as its own `unsafe` is.
        delegates = [q.name for q in packages if package.trusted and q.id in package.trusts and q.trusted]
        if delegates:
            why += "; delegates trust to " + listed(delegates)
        elif not uses[package.id] and package.trusted and package.id != 0 and not is_toolchain(package):
            why += "; uses none of it"
        return f"{package.name} {package.root}: {why}"

    out = [line(packages[0])]
    shown = {0}

    def children(package: Package, prefix: str) -> None:
        deps = sorted(package.deps.items())
        for k, (alias, id) in enumerate(deps):
            last = k == len(deps) - 1
            dep = packages[id]
            out.append(prefix + ("\u2514\u2500\u2500 " if last else "\u251c\u2500\u2500 ")
                       + (f"{dep.name}: see above" if id in shown else line(dep)))
            if id not in shown:
                shown.add(id)
                children(dep, prefix + ("    " if last else "\u2502   "))
    children(packages[0], "")
    trusted = [p for p in packages if p.trusted]
    outside = [p for p in trusted if not is_toolchain(p)]
    out.append(f"{len(trusted)} trusted ({len(outside)} outside the toolchain), {len(packages) - len(trusted)} untrusted")
    return "\n".join(out) + "\n"


def discover(package: Package) -> dict[ModuleId, Path]:
    """Each .kur file under the source root, by the module its path assigns."""
    files = {}
    for directory, subdirs, names in os.walk(package.source_root):
        here = Path(directory)
        if here != package.source_root and _exists(here / "kur.toml"):
            subdirs.clear()
            continue
        subdirs.sort()
        for name in sorted(names):
            if not name.endswith(".kur"):
                continue
            rel = (here / name).relative_to(package.source_root).with_suffix("").parts
            path = rel[:-1] if rel[-1] == "lib" else rel
            for segment in path:
                if not nameable(segment):
                    fail(f"{here / name}: module {segment} cannot be named in a path; {NOT_NAMEABLE}")
            module = ModuleId(package.id, tuple(path))
            if module in files:
                fail(f"two files define module {'::'.join(path)} of {package.name}")
            files[module] = here / name
    return files


# ------------------------------------------------------------ namespaces --

class Resolver:
    def __init__(self, packages: list[Package]) -> None:
        self.packages = packages
        # The build's package core, whose lang items (`lang.LANG_ITEMS`) language features need.
        self.core = next((p.id for p in packages if p.name == CORE), None)
        self.scopes: dict[ModuleId, Scope] = {}
        self.children: dict[ModuleId, dict[str, ModuleId]] = {}
        self.instances: list[tuple[ModuleId, S.InstanceDecl]] = []          # (ModuleId, InstanceDecl)
        self.attached: dict[tuple[Optional[Decl | str], str], list[Decl]] = {}           # (Decl or prim name, member) -> [Decl]
        self.cache: dict[LookupKey, Target] = {}
        self.active: set[LookupKey] = set()
        self.globbing: set[tuple[ModuleId, S.NamePath]] = set()
        self.searching: set[tuple[ModuleId, str]] = set()
        # The errors reported so far, each with where it sorts in source order: 0 for a manifest's and 1 more
        # than its module's place among the modules for a source file's, then its position, then the order it
        # was found in.
        self.errors: dict[str, tuple[int, int, int, int]] = {}
        self.order: dict[ModuleId, int] = {}
        for package in packages:
            self.children.setdefault(ModuleId(package.id), {})
            # An untrusted package's first `unsafe` or `extern` token is an error; the files go on being read.
            refused = package.trusted
            for module, file in package.files.items():
                self.order[module] = len(self.order)

                def refuse(word: str, pos: Position, module: ModuleId = module, package: Package = package) -> None:
                    nonlocal refused
                    if not refused:
                        refused = True
                        self.report(ResolveError(refusal(packages, package, f"`{word}`"), pos), module)
                self.collect(module, S.parse(read_source(file), str(file), None if refused else refuse))
                for k in range(len(module.path)):
                    parent = ModuleId(module.package, module.path[:k])
                    self.children.setdefault(parent, {})[module.path[k]] = parent.child(module.path[k])
                    self.children.setdefault(parent.child(module.path[k]), {})
        for module, scope in self.scopes.items():
            self.distinct(module, scope)
        for scope in self.scopes.values():
            self.attach(scope)

    def collect(self, module: ModuleId, items: list[S.Item]) -> None:
        scope = self.scopes[module] = Scope(module, items=items)
        kinds = {S.Struct: "struct", S.EnumDecl: "enum", S.TupleDecl: "tuple", S.TypeAlias: "alias",
                 S.PremiseDecl: "premise", S.Fn: "fn", S.Extern: "extern", S.TraitDecl: "trait", S.Const: "const"}
        for item in items:
            match item:
                case S.Use():
                    self.use(scope, (), item.tree, item.export)
                case S.InstanceDecl():
                    self.instances.append((module, item))
                case S.Struct() | S.EnumDecl() | S.TupleDecl() | S.TypeAlias() | S.PremiseDecl() | S.Fn() | S.Extern() \
                        | S.TraitDecl() | S.Const():
                    with self.reporting(module, item.pos):
                        self.declare(scope, Decl(kinds[type(item)], module, item.name, item))

    def declare(self, scope: Scope, decl: Decl) -> None:
        if sealed(decl.name):
            fail(f"{decl.name} is compiler-sealed", decl.node.pos)
        if decl.name in PRELUDE and not (decl.module.package == self.core and decl.module.path == LANG_ITEMS[decl.name][0][:-1]):
            fail(prelude_taken(decl.name), decl.node.pos)
        if isinstance(decl.node, S.Extern) and decl.name.startswith(TOOLCHAIN_C_PREFIX) \
                and not is_toolchain(self.packages[decl.module.package]):
            fail(f"extern {decl.name}: a C name that starts with {TOOLCHAIN_C_PREFIX} is the toolchain's", decl.node.pos)
        if decl.name in scope.decls or decl.name in scope.imports:
            fail(f"duplicate name {decl.name}", decl.node.pos)
        scope.decls[decl.name] = decl

    def use(self, scope: Scope, prefix: S.NamePath, tree: S.UseTree, export: bool) -> None:
        """The names a `use` tree imports; its errors are at where the tree starts."""
        names, star, children, alias, start = tree
        path = prefix + names
        with self.reporting(scope.module, start):
            if path[0] == "builtin":
                self.builtin_package(scope.module)
            if star and export:
                fail("an export names what it publishes; `export ...::*` would publish nothing, so name the items")
            if star:
                scope.globs.append(path)
                scope.glob_pos.append(start)
            elif children:
                for child in children:
                    self.use(scope, path, child, export)
            else:
                name = alias or path[-1]
                if alias and alias.endswith("!") != path[-1].endswith("!"):
                    # Still imported under the alias, so that its uses report nothing more.
                    self.report(ResolveError(f"the alias {alias} of {path[-1]} must "
                                             f"{'' if path[-1].endswith('!') else 'not '}end with !", start), scope.module)
                if export and path == (name,):  # `export name;` publishes an existing name
                    scope.exports.add(name)
                    return
                if sealed(name):
                    fail(f"{name} is compiler-sealed")
                if name in scope.imports or name in scope.decls:
                    fail(f"duplicate import {name}")
                scope.imports[name] = path
                scope.import_pos[name] = start
                if export:
                    scope.exports.add(name)

    def distinct(self, module: ModuleId, scope: Scope) -> None:
        """No name of a module is both a declaration or import of it and its child module, nor, in a package's
        root, a dependency: a path would mean one of them here and the other there."""
        children = self.children.get(module, {})
        deps = self.packages[module.package].deps if module.path == () else {}
        for name, decl in scope.decls.items():
            other = "module" if name in children else "dependency" if name in deps else None
            if other:
                self.report(ResolveError(f"{name} is both a declaration and a {other}; rename one", decl.node.pos), module)
        for name, at in scope.import_pos.items():
            other = "module" if name in children else "dependency" if name in deps else None
            if other and scope.imports[name] not in (("package", *module.path, name), (name,)):    # but itself
                self.report(ResolveError(f"{name} is both an import and a {other}; rename one", at), module)
        for name in sorted(children):
            if name in deps:
                self.report(ResolveError(f"{name} is both a module and a dependency; rename one"), module,
                            file=self.packages[module.package].manifest)

    def attach(self, scope: Scope) -> None:
        """Methods and associated consts are declared by their impl's module
        and attached to the impl's target type for `Target::name` lookup."""
        for item in scope.items:
            if not isinstance(item, S.Impl):
                continue
            target = item.type
            if not isinstance(target, S.TName):
                self.report(ResolveError("an impl target must be a named type", item.pos), scope.module)
                continue
            owner: Optional[Decl | str]
            params = item.forall.params if item.forall else ()
            label = target.path[-1]
            if len(target.path) == 1 and target.path[0] in PRIMS:
                owner = target.path[0]
            elif len(target.path) == 1 and target.path[0] in params:
                owner = None  # a blanket impl: its methods are found by method calls only
            else:
                owner = self.impl_owner(scope.module, target)
                if isinstance(owner, Decl) and owner.kind == "premise":
                    continue  # reported where names are resolved
                if isinstance(owner, Decl) and owner.kind == "alias":
                    try:
                        owner = self.aliased(owner)
                    except ResolveError as error:
                        self.report(error, scope.module, target.pos)
                        continue
                    if owner is None:
                        continue
                    label = owner if isinstance(owner, str) else owner.name
            self.impl_home(scope.module, owner, target)
            try:
                exposure = self.impl_exposure(scope.module, item)
            except ResolveError as error:
                self.report(error, scope.module, item.pos)
                continue
            for member in item.items:
                kind = "method" if isinstance(member, S.Fn) else "const"
                decl = Decl(kind, scope.module, f"{label}::{member.name}", member, item, exposure)
                with self.reporting(scope.module, member.pos):
                    self.declare(scope, decl)
                    self.attached.setdefault((owner, member.name), []).append(decl)

    def impl_exposure(self, module: ModuleId, impl: S.Impl) -> Optional[tuple[Literal["owner", "within"], ModuleId]]:
        """Where the members of `impl`, declared in `module`, may be named: its module alone when it is
        bare, `scope` and the modules in it for `exposed(scope)`, anywhere (None) for `exposed`. The
        scope encloses the impl's module, as a type's does."""
        if impl.exposed is None:
            return ("owner", module)
        if impl.exposed.scope is None:
            return None
        target = self.lookup(module, impl.exposed.scope)
        if not isinstance(target, ModuleId) or not module.within(target):
            fail("an exposure scope is an enclosing module of the impl")
        return ("within", target)

    def module_text(self, module: ModuleId) -> str:
        """A module's path from its package's name: `alloc::collections::vec`."""
        return "::".join((self.packages[module.package].name, *module.path))

    def exposed_to(self, decl: Decl, module: ModuleId) -> bool:
        """Whether the method or associated const `decl` may be named in `module` (`impl_exposure`)."""
        if decl.exposure is None:
            return True
        mode, scope = decl.exposure
        return module == scope if mode == "owner" else module.within(scope)

    def require_exposed(self, decl: Decl, module: ModuleId, pos: Optional[Position] = None) -> None:
        """Fails unless the method or associated const `decl` may be named in `module`."""
        if self.exposed_to(decl, module) or decl.exposure is None:
            return
        mode, scope = decl.exposure
        fail(f"{decl.name} is exposed only {'to' if mode == 'owner' else 'within'} {self.module_text(scope)}", pos)

    def aliased(self, alias: Decl) -> Optional[Decl | str]:
        """What an impl written through the type alias `alias` gives methods: the type declaration, or the
        primitive or builtin type, that the alias stands for. None when an alias on the way refers to
        itself, which is reported where it is declared."""
        seen: set[Decl] = set()
        found: Target = alias
        while isinstance(found, Decl) and found.kind == "alias":
            if found in seen:
                return None
            seen.add(found)
            node = found.node
            assert isinstance(node, S.TypeAlias)
            body = node.body
            if not isinstance(body, S.TName):
                fail("an impl target must be a named type")
            params = node.forall.params if node.forall else ()
            if len(body.path) == 1 and body.path[0] in params:
                fail("an impl target must name a type declaration")
            if len(body.path) == 1 and body.path[0] in PRIMS:
                return body.path[0]
            try:
                found = self.lookup(found.module, body.path)
            except ResolveError:
                fail("an impl target must name a type declaration")
        if isinstance(found, tuple) and found[0] == "builtin" and found[1] in OWNED_BUILTINS:
            return found[1]
        if isinstance(found, Decl) and found.kind in ("struct", "enum", "tuple"):
            return found
        fail("an impl target must name a type declaration")

    def impl_home(self, module: ModuleId, owner: Optional[Decl | str], target: S.TName) -> None:
        """An inherent impl is in the package that declares its type, and one of a primitive or builtin type
        is in core: no other package adds a method to a type, which could clash with the type's own."""
        if isinstance(owner, str) and self.packages[module.package].name != CORE:
            self.report(ResolveError(f"an inherent impl of {owner} belongs in core", target.pos), module)
        if isinstance(owner, Decl) and owner.module.package != module.package:
            self.report(ResolveError(f"an inherent impl of {owner.name} belongs in the package that declares it",
                                     target.pos), module)

    def impl_owner(self, module: ModuleId, target: S.TName) -> Optional[Decl | str]:
        """What `impl target` gives methods. When `target` names nothing but its other spelling names a type,
        the error is reported and the methods go to that type, so that their uses report nothing more."""
        try:
            found = self.lookup(module, target.path, target.pos)
        except ResolveError as error:
            self.report(error, module)
            try:
                found = self.lookup(module, (*target.path[:-1], respelling(target.path[-1])))
            except ResolveError:
                return None
            return found if isinstance(found, Decl) else None
        if isinstance(found, tuple) and found[0] == "builtin" and found[1] in OWNED_BUILTINS:
            return found[1]
        if isinstance(found, Decl):
            return found
        self.report(ResolveError("an impl target must name a type declaration", target.pos), module)
        return None

    # ---- path lookup
    def file(self, module: ModuleId) -> Path:
        return self.packages[module.package].files[module]

    @contextmanager
    def located(self, module: ModuleId, pos: Optional[Position]) -> Iterator[None]:
        """Errors raised inside name `module`'s file and, when they have no position, `pos`."""
        try:
            yield
        except KursError as error:
            raise located(error, self.file(module), pos) from None

    @contextmanager
    def reporting(self, module: ModuleId, pos: Optional[Position]) -> Iterator[None]:
        """A resolution error raised inside is reported, in `module`'s file and, when it has no position, at
        `pos`, and the rest of the block is skipped."""
        try:
            yield
        except ResolveError as error:
            self.report(error, module, pos)

    def report(self, error: KursError, module: ModuleId, pos: Optional[Position] = None,
               file: Optional[Path] = None) -> None:
        """Keeps `error` for `stop`, in `module`'s file (or `file`) and at `pos` when it has no position.
        An error reported twice is kept once."""
        found = located(error, file or self.file(module), pos)
        line, col = found.pos or (0, 0)
        self.errors.setdefault(str(found), (0 if file else self.order[module] + 1, line, col, len(self.errors)))

    def stop(self, kind: type[KursError]) -> None:
        """Raises the errors reported, in source order, as a `kind`: the first ERROR_LIMIT, and how many more
        there are."""
        if not self.errors:
            return
        found = sorted(self.errors, key=self.errors.__getitem__)
        more = len(found) - ERROR_LIMIT
        shown = found[:ERROR_LIMIT] + ([f"and {more} more error{'s' if more > 1 else ''}"] if more > 0 else [])
        raise kind("\n".join(shown))

    def lookup(self, module: ModuleId, path: S.NamePath, pos: Optional[Position] = None) -> Target:
        """What `path` names from `module`: a Decl or a ModuleId."""
        try:
            return self.solve(("path", module, tuple(path)))
        except ResolveError as e:
            if e.pos is None and pos is not None:
                raise ResolveError(str(e), pos) from None
            raise

    def solve(self, key: LookupKey) -> Target:
        if key in self.cache:
            return self.cache[key]
        if key in self.active:
            fail(f"import cycle at {'::'.join(key[2]) if key[0] == 'path' else key[2]}")
        self.active.add(key)
        try:
            if key[0] == "import":
                value = self.resolve_path(key[1], self.scopes[key[1]].imports[key[2]], importing=key[2])
            elif key[0] == "export":
                value = self.resolve_path(key[1], (key[2],))
            else:
                value = self.resolve_path(key[1], key[2])
        finally:
            self.active.discard(key)
        self.cache[key] = value
        return value

    def resolve_path(self, module: ModuleId, path: S.NamePath, importing: Optional[str] = None,
                     hint: bool = True) -> Target:
        """What `path` names from `module`; with `hint`, a first name that names nothing is reported with
        what its other spelling names (`respelled`)."""
        first, rest = path[0], path[1:]
        scope = self.scopes[module]
        target: Optional[Target]
        if first == "builtin":
            return self.builtin(module, path)
        if first == "package":
            target = ModuleId(module.package)
        elif first in PRELUDE:
            target = self.lang(first)
        elif first in scope.decls:
            target = scope.decls[first]
        elif first in scope.imports and first != importing:
            try:
                target = self.solve(("import", module, first))
            except ResolveError as error:
                misspelled = self.misspelled_import(module, first) if hint else ""
                if not misspelled:
                    raise
                raise ResolveError(error.message + misspelled, error.pos) from None
        elif first in self.children.get(module, {}):
            target = self.children[module][first]
        else:
            target = self.dependency(module, first) or self.glob(module, first)
            if target is None:
                fail(f"unknown name {'::'.join(path)}{self.unknown_hint(module, first, importing) if hint else ''}")
        for k, name in enumerate(rest):
            if isinstance(target, Decl):
                return self.associated(target, "::".join(rest[k:]), module)
            if isinstance(target, tuple) and target[0] == "builtin" and target[1] in OWNED_BUILTINS:
                return self.attached_to(target[1], "::".join(rest[k:]), module)
            if not isinstance(target, ModuleId):
                fail(f"{'::'.join(path[:k + 1])} is not a module")
            target = self.member(module, target, name)
        if isinstance(target, Decl):
            # a member imported or exported under a name of its own is named here all the same
            self.require_exposed(target, module)
        return target

    def builtin(self, module: ModuleId, path: S.NamePath) -> S.BuiltinRef:
        """`builtin::name`, which only package core writes."""
        self.builtin_package(module)
        if len(path) != 2 or path[1] not in BUILTIN_TYPES | BUILTIN_VALUES:
            fail(f"unknown builtin {'::'.join(path)}")
        return ("builtin", path[1])

    def builtin_package(self, module: ModuleId) -> None:
        if self.packages[module.package].name != CORE:
            fail("only package core names builtins; import them from core")

    def attached_to(self, owner: str, name: str, module: ModuleId, pos: Optional[Position] = None) -> Decl:
        """`Owner::name` of a primitive or builtin type, named in `module`: a method or const an impl of it
        declares (`exposed_member`)."""
        found = self.attached.get((owner, name), [])
        if not found:
            fail(f"unknown {owner}::{name}", pos)
        return self.exposed_member(found, module, f"{owner}::{name}", pos)

    def exposed_member(self, found: list[Decl], module: ModuleId, shown: str, pos: Optional[Position] = None,
                       owner_module: Optional[ModuleId] = None) -> Decl:
        """The one member of `found`, all named `shown`, that `module` may name: those it may not are no
        candidates, as for a dot call, and are reported only when every one is hidden. Of several, one
        in `owner_module`, the type's own, is preferred."""
        visible = [d for d in found if self.exposed_to(d, module)]
        if found and not visible:
            self.require_exposed(found[0], module, pos)
        own = [d for d in visible if d.module == owner_module] or visible
        if len(own) != 1:
            fail(f"{'unknown' if not own else 'ambiguous'} associated name {shown}", pos)
        return own[0]

    def dependency(self, module: ModuleId, name: str) -> Optional[ModuleId]:
        """The root of the dependency `name` of `module`'s package, in scope in each of its modules."""
        package = self.packages[module.package]
        return ModuleId(package.deps[name]) if name in package.deps else None

    def glob(self, module: ModuleId, name: str) -> Optional[Target]:
        """`name` through the module's glob imports, in order. Globs that lead back to a search already
        under way for `name` in `module` offer nothing more there."""
        if (module, name) in self.searching:
            return None
        self.searching.add((module, name))
        try:
            return self.globbed(module, name)
        finally:
            self.searching.discard((module, name))

    def globbed(self, module: ModuleId, name: str) -> Optional[Target]:
        """What every glob of the module that has `name` brings in: one thing, or none; two globs that
        bring in different things make the name ambiguous, whatever order their `use`s are in. A glob
        whose own path is being resolved offers nothing more: its path's first name is unknown in the
        module itself."""
        scope = self.scopes[module]
        found: Optional[tuple[Target, Position]] = None
        for path, at in zip(scope.globs, scope.glob_pos):
            if (module, path) in self.globbing:
                continue
            self.globbing.add((module, path))
            try:
                source = self.resolve_path(module, path)
            finally:
                self.globbing.discard((module, path))
            if not isinstance(source, ModuleId):
                fail(f"{'::'.join(path)} is not a module")
            try:
                target = self.member(module, source, name, hint=False)
            except AmbiguousError:
                raise
            except ResolveError:
                continue
            if isinstance(target, Decl) and not self.exposed_to(target, module):
                continue  # a member the module may not name is no candidate, as in a lookup by path
            if found is None:
                found = (target, at)
            elif found[0] != target:
                raise AmbiguousError(f"{name} is ambiguous: the globs at {found[1][0]}:{found[1][1]} and "
                                     f"{at[0]}:{at[1]} both bring one in; import the one meant by name")
        return None if found is None else found[0]

    def member(self, caller: ModuleId, module: ModuleId, name: str, hint: bool = True) -> Target:
        """`module::name`, seen from `caller`: its own declarations, but across packages those of a root
        only when it exports them; within one package also its children and imports; across packages
        only exports. With `hint`, as `resolve_path`."""
        scope = self.scopes.get(module)
        if scope and name in scope.decls and (caller.package == module.package or module.path
                                              or name in scope.exports):
            return scope.decls[name]
        if caller.package == module.package:
            if name in self.children.get(module, {}):
                return self.children[module][name]
            if scope and name in scope.imports:
                return self.solve(("import", module, name))
            if scope:
                found = self.glob(module, name)
                if found is not None:
                    return found
        elif scope and name in scope.exports:
            return self.solve(("export", module, name))
        respelled = self.respelled(name, lambda other: self.member(caller, module, other, hint=False)) if hint else ""
        fail(f"unknown or private member {name} of {'::'.join(module.path) or self.packages[module.package].name}"
             f"{respelled}")

    @staticmethod
    def respelled(name: str, find: Callable[[str], Target]) -> str:
        """For a name that names nothing: what its other spelling, with or without the `!` of a linear
        type, names, when it names something."""
        other = respelling(name)
        try:
            find(other)
        except ResolveError:
            return ""
        return spelled_as(other)

    def unknown_hint(self, module: ModuleId, name: str, importing: Optional[str]) -> str:
        """For a first name that names nothing in `module`: what its other spelling names there, or, when
        that is an import that names nothing, what the import names respelled (`misspelled_import`)."""
        other = respelling(name)
        if other in self.scopes[module].imports and other != importing:
            misspelled = self.misspelled_import(module, other)
            if misspelled:
                return spelled_as(respelling(self.scopes[module].imports[other][-1])) + misspelled
        return self.respelled(name, lambda other: self.resolve_path(module, (other,), hint=False))

    def misspelled_import(self, module: ModuleId, alias: str) -> str:
        """For an import that names nothing: where its `use` names it, when the import's last name respelled,
        with or without the `!` of a linear type, names something."""
        path = self.scopes[module].imports[alias]
        try:
            self.resolve_path(module, (*path[:-1], respelling(path[-1])), importing=alias, hint=False)
        except ResolveError:
            return ""
        line, col = self.scopes[module].import_pos[alias]
        return f", imported as {path[-1]} at {self.file(module)}:{line}:{col}"

    def associated(self, owner: Decl, name: str, module: ModuleId) -> Decl | S.VariantRef | S.TraitMethodRef:
        """`Owner::name` named in `module`: an enum variant, or a method or const attached to `Owner`."""
        if owner.kind == "alias":
            fail(alias_names_a_type(owner))
        if owner.kind == "premise":
            fail(premise_misplaced(owner))
        if isinstance(owner.node, S.EnumDecl) and name in (v for v, _ in owner.node.variants):
            return ("variant", owner, name)
        if isinstance(owner.node, S.TraitDecl) and name in (m.name for m in owner.node.methods):
            return ("trait_method", owner, name)
        return self.exposed_member(self.attached.get((owner, name), []), module, f"{owner.name}::{name}",
                                   owner_module=owner.module)

    def alias_method(self, alias: Decl, name: str, module: ModuleId, pos: Optional[Position]) -> Decl:
        """`Alias::name` in an expression: the method `name` of the struct, enum or tuple declaration the type
        alias `alias` stands for, through any aliases on the way. Nothing else is named through an alias."""
        try:
            owner = self.aliased(alias)
        except ResolveError:
            owner = None
        if not isinstance(owner, Decl):
            fail(f"type alias {alias.name} stands for no struct, enum or tuple declaration, so it names no method", pos)
        if isinstance(owner.node, S.EnumDecl) and name in (v for v, _ in owner.node.variants):
            fail(f"{alias.name}::{name} is a variant; a type alias names only its type's methods", pos)
        member = self.exposed_member(self.attached.get((owner, name), []), module, f"{alias.name}::{name}", pos,
                                     owner.module)
        if member.kind != "method":
            fail(f"{alias.name}::{name} is a {member.kind}; a type alias names only its type's methods", pos)
        return member

    def lang(self, item: str, pos: Optional[Position] = None) -> Target:
        """The lang item `item` (`lang.LANG_ITEMS`): its declaration in the build's package core, by its
        path there, whatever the using module's scope names."""
        if self.core is None:
            fail(needs_core(item), pos)
        return self.lookup(ModuleId(self.core), ("package", *LANG_ITEMS[item][0]), pos)


ARROW_ON_NON_TRAIT = "only a trait's type arguments take ->, where its outputs start"


def prelude_taken(name: str) -> str:
    """The error for a declaration, type parameter or import that takes a prelude name."""
    return f"{name} is the prelude's {canonical(name)}; no other declaration, parameter or import takes the name"


def alias_names_a_type(alias: Decl) -> str:
    """The error for a type alias written where a value, a constructor or a namespace belongs."""
    return f"{alias.name} is a type alias; it stands only where a type is written"


def premise_misplaced(declared: Decl) -> str:
    """The error for a named premise written where a type, a value or a namespace belongs."""
    return f"{declared.name} is a premise; it stands only where a premise is written"


def premise_implemented(declared: Decl) -> str:
    """The error for an impl or an instance of a named premise."""
    return f"premise {declared.name} cannot be implemented; implement each of its traits"


def respelling(name: str) -> str:
    """`name` with the `!` of a linear type added or removed."""
    return name.removesuffix("!") if name.endswith("!") else name + "!"


def spelled_as(name: str) -> str:
    """The end of the message for a name whose other spelling, `name`, names something."""
    return f"; the linear type is {name}" if name.endswith("!") else f"; {name} is not a linear type"


# ---------------------------------------------------------- references --

class Names:
    """Resolve every path in every item of every module."""

    def __init__(self, resolver: Resolver) -> None:
        self.r = resolver

    def run(self) -> Resolver:
        for module, scope in self.r.scopes.items():
            self.module = module
            for item in scope.items:
                self.item_pos = item.pos
                with self.r.located(module, item.pos):
                    self.item(item, frozenset())
        self.r.stop(ResolveError)
        return self.r

    @contextmanager
    def reporting(self) -> Iterator[None]:
        """A resolution error raised inside is reported, at the item's position when it has none of its own,
        and the walk goes on after the block."""
        with self.r.reporting(self.module, self.item_pos):
            yield

    def params(self, forall: Optional[S.Forall]) -> frozenset[str]:
        """The type parameters a `forall` names, none of them a name the compiler has sealed."""
        names = tuple(p for p in (forall.params + forall.determined if forall else ()) if not p.startswith("'"))
        for name in names:
            if sealed(name):
                with self.reporting():
                    fail(f"{name} is compiler-sealed")
            if name in PRELUDE:
                with self.reporting():
                    fail(prelude_taken(name))
        return frozenset(names)

    def premises(self, forall: Optional[S.Forall], types: Set[str]) -> None:
        self.premise_list(forall.premises if forall else (), types)

    def premise_list(self, premises: Sequence[tuple[S.NamePath, S.TypeArgs]], types: Set[str]) -> None:
        """Each premise names a builtin trait, a trait or a named premise."""
        for trait, args in premises:
            with self.reporting():
                trait_ref: S.DeclRef | tuple[Literal["builtin"], str] = (
                    ("builtin", trait[0]) if len(trait) == 1 and trait[0] in BUILTIN_TRAITS else self.decl(trait, "where", args.pos))
                args.ref = trait_ref
            for a in args.args:
                self.type(a, types)

    def implemented(self, ty: S.Type, types: Set[str]) -> None:
        """The head `ty` of an impl or an instance names no named premise, which is never implemented."""
        if not isinstance(ty, S.TName) or len(ty.path) == 1 and ty.path[0] in types:
            return
        try:
            target = self.r.lookup(self.module, ty.path)
        except ResolveError:
            return
        if isinstance(target, Decl) and target.kind == "premise":
            fail(premise_implemented(target), ty.pos)

    def item(self, item: S.Item, types: Set[str]) -> None:
        if isinstance(item, S.Use):
            self.use(item.tree, (), item.export)
            return
        forall = item.forall
        types = types | self.params(forall)
        self.premises(forall, types)
        match item:
            case S.Struct(fields=fields):
                for _, t in fields:
                    self.type(t, types)
            case S.TupleDecl(elems=elems):
                for t in elems:
                    self.type(t, types)
            case S.EnumDecl(variants=variants):
                for _, payload in variants:
                    for t in payload:
                        self.type(t, types)
            case S.Fn():
                self.fn(item, types)
            case S.Extern(params=params, ret=ret):
                for p in params:
                    assert p.type is not None
                    self.type(p.type, types)
                if ret is not None:
                    self.type(ret, types)
            case S.Const(type=ty, value=value):
                self.type(ty, types)
                self.expr(value, types, frozenset())
            case S.TypeAlias(body=body):
                self.type(body, types)
            case S.PremiseDecl(premises=premises):
                self.premise_list(premises, types)
            case S.Impl(type=ty, items=members):
                with self.reporting():
                    self.implemented(ty, types)
                    self.type(ty, types)
                for member in members:
                    self.item(member, types)
            case S.TraitDecl(methods=methods, forall=forall):
                trait_types = types | ({"Self"} if not forall else frozenset())
                for m in methods:
                    self.fn(m, trait_types)
            case S.InstanceDecl(type=ty, methods=methods):
                with self.reporting():
                    self.implemented(ty, types)
                    self.type(ty, types, trait=True)
                for m in methods:
                    self.item(m, types)

    def use(self, tree: S.UseTree, prefix: S.NamePath, export: bool) -> None:
        """Each name a `use` or `export` tree imports or publishes names something, used or not, and each
        glob names a module; an error is at where its tree starts."""
        names, star, children, alias, start = tree
        path = prefix + names
        for child in children:
            self.use(child, path, export)
        if children:
            return
        name = alias or path[-1]
        with self.r.reporting(self.module, start):
            if star:
                if not isinstance(self.r.resolve_path(self.module, path), ModuleId):
                    fail(f"{'::'.join(path)} is not a module")
            elif export and path == (name,):
                if self.module.path and name in self.r.scopes[self.module].decls:
                    fail(f"{name} is declared here; a module's declarations go with it, and only the package "
                         "root exports its own")
                self.r.solve(("export", self.module, name))
            elif self.r.scopes[self.module].import_pos.get(name) == start:
                target = self.r.solve(("import", self.module, name))
                if name in PRELUDE:
                    try:
                        item: Optional[Target] = self.r.lang(name)
                    except ResolveError:
                        item = None
                    if target != item:
                        fail(prelude_taken(name))

    def fn(self, fn: S.Fn | S.Extern, types: Set[str]) -> None:
        types = types | self.params(fn.forall) if isinstance(fn, S.Fn) else types
        if isinstance(fn, S.Fn):
            self.premises(fn.forall, types)
        for p in fn.params:
            if p.type is not None:
                self.type(p.type, types)
        if fn.ret is not None:
            self.type(fn.ret, types)
        if isinstance(fn, S.Fn) and fn.body is not None:
            self.expr(fn.body, types, frozenset(p.name for p in fn.params))

    def decl(self, path: S.NamePath, kind: Optional[str] = None, pos: Optional[Position] = None) -> S.DeclRef:
        target = self.r.lookup(self.module, path, pos)
        if isinstance(target, Decl) and target.kind == "alias" and kind not in (None, "alias"):
            fail(alias_names_a_type(target), pos)
        if isinstance(target, Decl) and target.kind == "premise" and kind != "where":
            fail(premise_misplaced(target), pos)
        if kind == "where":
            if not isinstance(target, Decl) or target.kind not in ("trait", "premise"):
                fail(f"{'::'.join(path)} is not a trait", pos)
            return ("decl", target)
        if not isinstance(target, Decl) or kind and target.kind != kind:
            fail(f"{'::'.join(path)} is not a {kind or 'declaration'}", pos)
        return ("decl", target)

    # ---- types
    def type(self, type_expr: S.Type, types: Set[str], trait: bool = False) -> None:
        match type_expr:
            case S.TName(path=path, args=args):
                name = path[0] if len(path) == 1 else None
                if name is not None and name in types:
                    type_expr.ref = ("param", name)
                elif name in PRIMS:
                    type_expr.ref = ("prim", name)
                elif name == NEVER:
                    type_expr.ref = ("builtin", name)
                else:
                    with self.reporting():
                        type_expr.ref = self.named_type(path, trait, type_expr.pos)
                for a in args:
                    self.type(a, types)
            case S.TPtr(inner=inner):
                self.type(inner, types)
            case S.TTuple(elems=elems):
                for e in elems:
                    self.type(e, types)
            case S.TArray(elem=elem, length=length):
                self.type(elem, types)
                self.expr(length, types, frozenset())
            case S.TFn(params=params, ret=ret):
                for _, p in params:
                    self.type(p, types)
                self.type(ret, types)
            case S.TClosure(env=env, params=params, ret=ret):
                for _, p in params:
                    self.type(p, types)
                self.type(ret, types)
                if env is not None:
                    self.type(env, types)
            case S.TExists(body=body):
                self.type(body, types)
            case S.TForeach(source=source, body=body):
                self.type(source, types)
                self.type(body, types | {type_expr.binder})

    def named_type(self, path: S.NamePath, trait: bool, pos: Optional[Position]) -> S.DeclRef | S.BuiltinRef:
        """What the type, or with `trait` the trait, written `path` at `pos` names."""
        builtin = None if trait else self.builtin_type(path, pos)
        if builtin is not None:
            return builtin
        ref = self.decl(path, "trait" if trait else None, pos)
        if not trait and ref[1].kind not in ("struct", "enum", "tuple", "alias"):
            fail(f"{'::'.join(path)} is not a type", pos)
        return ref

    def builtin_type(self, path: S.NamePath, pos: Optional[Position]) -> Optional[S.BuiltinRef]:
        """What `path` names when that is a builtin: a builtin type, else an error."""
        target = self.r.lookup(self.module, path, pos)
        if not (isinstance(target, tuple) and target[0] == "builtin"):
            return None
        if target[1] not in BUILTIN_TYPES:
            fail(f"{'::'.join(path)} is not a type", pos)
        return ("builtin", target[1])

    # ---- expressions
    def expr(self, expr: S.Expr, types: Set[str], values: Set[str]) -> None:
        """Resolve `expr`; returns nothing. `values` are the locals in scope."""
        match expr:
            case S.Path(): self.path(expr, types, values)
            case S.Block(): self.block(expr, types, values)
            case S.StructLit(): self.expr_struct_lit(expr, types, values)
            case S.ForeachLit(): self.expr_foreach_lit(expr, types, values)
            case S.Match(): self.expr_match(expr, types, values)
            case S.Closure(): self.expr_closure(expr, types, values)
            case S.Foreach(): self.expr_foreach(expr, types, values)
            case S.Cast(): self.expr_cast(expr, types, values)
            case S.While(): self.expr_while(expr, types, values)
            case S.For(): self.expr_for(expr, types, values)
            case S.Call(): self.expr_call(expr, types, values)
            case S.Lit(): pass
            case S.Binop(): self.expr_binop(expr, types, values)
            case _:
                for child in children(expr):
                    self.expr(child, types, values)

    def field_values(self, fields: Sequence[tuple[str, Optional[S.Expr]]], pos: Optional[Position], types: Set[str],
                     values: Set[str]) -> None:
        """The fields of a literal: each value written, then each shorthand field (`S.{ x }`), which names a
        local."""
        for _, v in fields:
            if v is not None:
                self.expr(v, types, values)
        for name, v in fields:
            if v is None and name not in values:
                with self.reporting():
                    fail(f"unknown local {name}", pos)

    def expr_struct_lit(self, expr: S.StructLit, types: Set[str], values: Set[str]) -> None:
        with self.reporting():
            expr.path.ref = self.decl(expr.path.names, "struct", expr.pos)
        self.segment_args(expr.path, types)
        self.field_values(expr.fields, expr.pos, types, values)

    def expr_foreach_lit(self, expr: S.ForeachLit, types: Set[str], values: Set[str]) -> None:
        self.type(expr.type, types)
        self.field_values(expr.fields or (), expr.pos, types, values)
        for e in expr.elems or ():
            self.expr(e, types, values)

    def expr_match(self, expr: S.Match, types: Set[str], values: Set[str]) -> None:
        """Each arm's body sees the binders of its cases."""
        self.expr(expr.scrutinee, types, values)
        for arm in expr.arms:
            bound: set[str] = set()
            for case in arm.cases:
                bound |= self.case_binders(case, types)
            self.expr(arm.body, types, values | bound)

    def case_binders(self, case: S.Case, types: Set[str]) -> set[str]:
        """The locals a match case binds: a variant case's binders, but `_`."""
        if case.kind != "variant":
            return set()
        assert case.path is not None
        # A bare label names a variant of the scrutinee's sum, which inference knows.
        if len(case.path.segments) == 1:
            if case.path.segments[0][1]:
                fail("a variant label takes no type arguments", case.path.pos)
        else:
            with self.reporting():
                self.variant(case.path)
        self.segment_args(case.path, types)
        return {b for b in case.binders or () if b != "_"}

    def expr_closure(self, expr: S.Closure, types: Set[str], values: Set[str]) -> None:
        """The body sees the parameters."""
        for _, _, t in expr.params:
            if t is not None:
                self.type(t, types)
        if expr.ret is not None:
            self.type(expr.ret, types)
        self.expr(expr.body, types, values | {name for _, name, _ in expr.params})

    def expr_foreach(self, expr: S.Foreach, types: Set[str], values: Set[str]) -> None:
        """The body sees the item, and the binder naming its type."""
        self.expr(expr.source, types, values)
        self.expr(expr.body, types | ({expr.binder} if expr.binder else set()), values | {expr.name})

    def expr_cast(self, expr: S.Cast, types: Set[str], values: Set[str]) -> None:
        self.expr(expr.value, types, values)
        self.type(expr.type, types)

    def expr_while(self, expr: S.While, types: Set[str], values: Set[str]) -> None:
        self.expr(expr.cond, types, values)
        self.expr(expr.body, types, values)

    def expr_for(self, expr: S.For, types: Set[str], values: Set[str]) -> None:
        """The body sees the item."""
        self.expr(expr.iterator, types, values)
        self.expr(expr.body, types, values | {expr.name})

    def expr_call(self, expr: S.Call, types: Set[str], values: Set[str]) -> None:
        """A callee that is a path may construct a struct or variant (`S.(...)`), which it must name."""
        self.expr(expr.callee, types, values)
        for arg in expr.args:
            self.expr(arg, types, values)
        if isinstance(expr.callee, S.Path):
            with self.reporting():
                self.construction(expr.callee, expr.construct)

    def expr_binop(self, expr: S.Binop, types: Set[str], values: Set[str]) -> None:
        # A chain `a + b - c ...` nests to the left; a loop walks its links rather than recursion.
        rights = []
        left: S.Expr = expr
        while isinstance(left, S.Binop):
            rights.append(left.right)
            left = left.left
        self.expr(left, types, values)
        for right in reversed(rights):
            self.expr(right, types, values)

    def block(self, block: S.Block, types: Set[str], values: Set[str]) -> None:
        for s in block.stmts:
            values = self.stmt(s, types, values)
        if block.tail is not None:
            self.expr(block.tail, types, values)

    def stmt(self, stmt: S.Statement, types: Set[str], values: Set[str]) -> Set[str]:
        match stmt:
            case S.Let(pattern=pattern, type=ty, value=value):
                self.expr(value, types, values)
                if ty is not None:
                    self.type(ty, types)
                return values | bound(pattern)
            case S.Const(name=name, type=ty, value=value):
                self.type(ty, types)
                self.expr(value, types, values)
                return values | {name}
            case S.Assign(target=target, value=value):
                self.expr(target, types, values)
                self.expr(value, types, values)
            case S.ExprStmt(value=value):
                self.expr(value, types, values)
        return values

    def segment_args(self, path: S.Path, types: Set[str], *, value: bool = False) -> None:
        """The type arguments on a path's segments; only a value's path names a trait, `Trait[A -> B]::f`, whose
        arguments take `->`."""
        for _, args in path.segments:
            for a in args:
                self.type(a, types)
        if path.determined and not value:
            with self.reporting():
                fail(ARROW_ON_NON_TRAIT, path.pos)

    def path(self, expr: S.Path, types: Set[str], values: Set[str]) -> None:
        names = expr.names
        self.segment_args(expr, types, value=True)
        if len(names) == 1 and names[0] in values:
            expr.ref = ("local", names[0])
            # Whatever the local's use, a value, a place or a lent closure called.
            if expr.segments[0][1]:
                with self.reporting():
                    fail("explicit type arguments on local values are not supported; specialize the named function before binding", expr.pos)
        elif len(names) == 2 and names[0] in PRIMS:
            with self.reporting():
                expr.ref = ("decl", self.r.attached_to(names[0], names[1], self.module, expr.pos))
        elif len(names) == 2 and names[0] in types:
            expr.ref = ("assoc", names[0], names[1])  # a member of a type parameter, found by inference
        else:
            with self.reporting():
                qualifier = self.alias_qualifier(names)
                if qualifier is not None:
                    expr.qualifier = qualifier
                    method = self.r.alias_method(qualifier, names[-1], self.module, expr.pos)
                    expr.ref = ("decl", method)
                else:
                    target = self.r.lookup(self.module, names, expr.pos)
                    if isinstance(target, ModuleId):
                        fail(f"{'::'.join(names)} is a module, not a value", expr.pos)
                    if isinstance(target, Decl) and target.kind == "alias":
                        fail(alias_names_a_type(target), expr.pos)
                    if isinstance(target, Decl) and target.kind == "premise":
                        fail(premise_misplaced(target), expr.pos)
                    expr.ref = target if isinstance(target, tuple) else ("decl", target)
        if expr.ref is not None:
            with self.reporting():
                self.arrows(expr)

    def arrows(self, expr: S.Path) -> None:
        """A `->` among type arguments starts a trait's outputs, so in an expression it is written only on the
        trait of `Trait[A -> B]::method`, after all of the trait's inputs and before all of its outputs. Without
        one, the arguments are none or all of its inputs."""
        ref, owner = expr.ref, len(expr.segments) - 2
        # Counted only on the trait's own name: arguments on a namespace, `package[A]::method`, are inference's
        # to reject.
        trait = ref[1] if isinstance(ref, tuple) and ref[0] == "trait_method" and owner >= 0 else None
        on_trait = isinstance(trait, Decl) and self.names_decl(expr.names[:owner + 1], trait)
        if isinstance(trait, Decl) and on_trait:
            forall = trait.node.forall
            inputs, outputs = (len(forall.params), len(forall.determined)) if forall else (1, 0)
            written = len(expr.segments[owner][1])
            after = expr.determined[owner] if expr.determined else 0
            if not after and not outputs and written and written != inputs:
                fail(f"{trait.name} takes {counted(inputs, 'type argument')}, got {written}", expr.pos)
            if (written - after != inputs or after != outputs) if after else written and written != inputs:
                fail(f"trait {trait.name} takes {counted(inputs, 'argument')} before -> and "
                     f"{counted(outputs, 'argument')} after it", expr.pos)
        for index, after in enumerate(expr.determined):
            if after and not (index == owner and on_trait):
                fail(ARROW_ON_NON_TRAIT, expr.pos)

    def names_decl(self, path: S.NamePath, decl: Decl) -> bool:
        """Whether `path` names `decl` from this module."""
        try:
            return self.r.lookup(self.module, path) is decl
        except ResolveError:
            return False

    def alias_qualifier(self, names: S.NamePath) -> Optional[Decl]:
        """The type alias that qualifies the last name of an expression path, `Count::make`, if one does."""
        if len(names) < 2:
            return None
        try:
            owner = self.r.lookup(self.module, names[:-1])
        except ResolveError:
            return None
        return owner if isinstance(owner, Decl) and owner.kind == "alias" else None

    def construction(self, callee: S.Path, construct: bool) -> None:
        """`Name.(args)` constructs a tuple or a variant, which a call `Name(args)` never does."""
        ref, name = callee.ref, "::".join(callee.names)
        if ref is None:
            return
        constructor = ref[0] == "variant" or ref[0] == "decl" and ref[1].kind == "tuple"
        if constructor and not construct:
            fail(f"`{name}` is a constructor; write `{name}.(...)`", callee.pos)
        if construct and not constructor:
            fail(f"`{name}` is not a tuple or an enum variant; write `{name}(...)`", callee.pos)

    def variant(self, path: S.Path) -> None:
        target = self.r.lookup(self.module, path.names, path.pos)
        if not (isinstance(target, tuple) and target[0] == "variant"):
            fail(f"{'::'.join(path.names)} is not an enum variant", path.pos)
        path.ref = target


def bound(pattern: S.Pattern) -> set[str]:
    match pattern:
        case S.PBind(name=name):
            return {name}
        case S.PTuple(elems=elems) | S.PArray(elems=elems):
            return set().union(*(bound(p) for p in elems))
        case S.PStruct(fields=fields, rest=rest):
            return set().union(*(bound(p) for _, p in fields)) | ({rest} if rest else set())
    return set()


def children(expr: S.Expr) -> Sequence[S.Expr]:
    """The subexpressions of the expression forms with no binding structure, but for a binary operator, whose
    chains `expr` walks itself."""
    match expr:
        case S.Tuple(elems=elems) | S.Array(elems=elems):
            return elems
        case S.FStr(parts=parts):
            return [p for p in parts if not isinstance(p, str)]
        case S.If(cond=cond, then=then, other=other):
            return [cond, then] + ([other] if other is not None else [])
        case S.Return(value=value):
            return [value] if value is not None else []
        case S.Break() | S.Continue():
            return []
        case S.Pack(value=value):
            return [value]
        case S.Unary(operand=operand):
            return [operand]
        case S.UnsafeStore(pointer=pointer, value=value):
            return [pointer, value]
        case S.Field(value=value) | S.Index(value=value) | S.Try(value=value):
            return [value]
    raise AssertionError(f"Names.expr takes a {type(expr).__name__} apart itself")


def resolve(path: str | Path) -> Resolver:
    """The resolved package graph rooted at `path`, which starts a compilation (`core.new_compilation`)."""
    new_compilation()
    resolver = Resolver(load(path))
    # Every executable's entry, a dependency's too; its result is an exit status through core's ExitStatus.
    for package in resolver.packages:
        if package.entry:
            try:
                target = resolver.lookup(ModuleId(package.id), package.entry)
                if not isinstance(target, Decl) or target.kind != "fn" or target.module.package != package.id:
                    fail("an executable's entry must be a function of its own package")
                package.entry_decl = target
                resolver.lang("ExitStatus")
            except ResolveError as error:
                resolver.report(error, ModuleId(package.id), file=package.manifest)
    return Names(resolver).run()
