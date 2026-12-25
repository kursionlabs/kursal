#!/usr/bin/env python3
"""Marks impl blocks with the exposure their uses need, for the change that makes a bare `impl`
block private to its module.

    reference-compiler/.venv/bin/python scripts/migrate_exposed_impls.py --root DIR... PACKAGE...

Each PACKAGE (a package directory, a `kur.toml`, or a `.kur` file) is resolved, given signatures and
lowered by the reference compiler, which names every method and associated constant its code uses;
each member a name resolves to is recorded, every member taken as exposed everywhere (`record`). Then every impl block in a `.kur` file under a ROOT is
marked from the uses recorded of its members:

- `exposed` when code of another package names one;
- `exposed(package)` when only code of other modules of its own package does;
- nothing, private to its module, when only its own module does, or nothing does.

A block already marked is left as it is. Modules are compared by package name and path, so a
package built on its own and as a dependency counts as one. Build every package whose code uses the roots' methods, the
roots' own packages included: a use the builds do not see leaves its block marked too narrowly, which
the compiler then reports where the method is named. `--dry-run` prints each block's mark and
changes no file."""

from __future__ import annotations

import argparse
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "reference-compiler"))

from kursal import syntax as S  # noqa: E402
from kursal.core import ModuleId  # noqa: E402
from kursal.infer import FnInfer, Infer  # noqa: E402
from kursal.lower import lower  # noqa: E402
from kursal.resolve import Decl, Resolver, resolve  # noqa: E402
from kursal.sigs import signatures  # noqa: E402

# A module, the same in every build: its package's name and its path (a ModuleId's package index is
# the build's own).
Module = tuple[str, tuple[str, ...]]
# Where an impl block starts: its file, and the line and column of its `impl` keyword.
Block = tuple[Path, int, int]


def record(packages: list[str]) -> tuple[dict[Block, set[Module]], dict[Block, Module]]:
    """The modules that name members of each impl block in `packages`, and each block seen that has no
    exposure written yet, with its module."""
    uses: dict[Block, set[Module]] = defaultdict(set)
    blocks: dict[Block, Module] = {}

    def module_of(r: Resolver, module: ModuleId) -> Module:
        return (r.packages[module.package].name, module.path)

    def use(r: Resolver, found: object, module: ModuleId) -> None:
        """Records `found`, what a name in `module` resolved to, when it is an impl's member."""
        if suspended or not isinstance(found, Decl) or found.impl is None or found.impl.pos is None:
            return
        line, col = found.impl.pos
        uses[(r.packages[found.module.package].files[found.module].resolve(), line, col)].add(module_of(r, module))

    # Every member is taken as exposed everywhere, as it was before blocks had exposures; recorded are only
    # the members names resolve to (a path, through imports and re-exports, or a type's or alias's member)
    # and the methods dot calls choose, not every candidate looked at, nor what the scan of a module's
    # visible traits resolves.
    suspended = False
    lookup, resolve_path, exposed_member = Resolver.lookup, Resolver.resolve_path, Resolver.exposed_member
    find_method, visible_traits = FnInfer.find_method, Infer.visible_traits

    def resolving(self: Resolver, module: ModuleId, path: tuple[str, ...], *rest: object, **named: object) -> object:
        found = resolve_path(self, module, path, *rest, **named)  # type: ignore[arg-type]
        use(self, found, module)
        return found

    def looking(self: Resolver, module: ModuleId, *rest: object, **named: object) -> object:
        found = lookup(self, module, *rest, **named)  # type: ignore[arg-type]
        use(self, found, module)  # a lookup is cached, so its path may not be resolved again
        return found

    def choosing(self: Resolver, found: list[Decl], module: ModuleId, *rest: object, **named: object) -> Decl:
        chosen = exposed_member(self, found, module, *rest, **named)  # type: ignore[arg-type]
        use(self, chosen, module)
        return chosen

    def finding(self: FnInfer, *args: object) -> object:
        lookup = find_method(self, *args)  # type: ignore[arg-type]
        if lookup[0] == "method":
            use(self.r, lookup[1].decl, self.module)
        return lookup

    def scanning(self: Infer, module: ModuleId) -> object:
        nonlocal suspended
        was, suspended = suspended, True
        try:
            return visible_traits(self, module)
        finally:
            suspended = was

    Resolver.exposed_to = lambda self, decl, module: True  # type: ignore[method-assign]
    Resolver.lookup, Resolver.resolve_path, Resolver.exposed_member = looking, resolving, choosing  # type: ignore[method-assign,assignment]
    FnInfer.find_method, Infer.visible_traits = finding, scanning  # type: ignore[method-assign,assignment]
    for package in packages:
        print(f"building {package}", file=sys.stderr)
        try:
            resolver = resolve(Path(package))
            lower(resolver, signatures(resolver))
        except Exception as error:  # a package that does not build records nothing; say so and go on
            print(f"  {package} does not build: {error}", file=sys.stderr)
            continue
        for scope in resolver.scopes.values():
            file = resolver.packages[scope.module.package].files[scope.module].resolve()
            for item in scope.items:
                if isinstance(item, S.Impl) and item.pos is not None and item.exposed is None:
                    blocks[(file, *item.pos)] = module_of(resolver, scope.module)
    return uses, blocks


def mark(home: Module, users: set[Module]) -> str:
    if any(package != home[0] for package, _ in users):
        return "exposed"
    if any(module != home for module in users):
        return "exposed(package)"
    return ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", action="append", required=True, help="a directory whose impl blocks to mark")
    parser.add_argument("--dry-run", action="store_true", help="print the marks, change nothing")
    parser.add_argument("packages", nargs="+", help="the packages whose uses to record")
    args = parser.parse_args()
    roots = [Path(r).resolve() for r in args.root]
    uses, blocks = record(args.packages)
    edits: dict[Path, list[tuple[int, int, str]]] = defaultdict(list)
    for (file, line, col), home in sorted(blocks.items()):
        if any(file.is_relative_to(r) for r in roots):
            edits[file].append((line, col, mark(home, uses.get((file, line, col), set()))))
    for file, marks in sorted(edits.items()):
        text = file.read_text().split("\n")
        # from the last, so that a mark does not move the columns of the ones before it on its line
        for line, col, word in sorted(marks, reverse=True):
            shown = file.relative_to(ROOT) if file.is_relative_to(ROOT) else file
            at = text[line - 1]
            if not at.startswith("impl", col - 1):
                print(f"{shown}:{line}:{col}: no `impl` where the block starts; left as it is", file=sys.stderr)
                continue
            if args.dry_run:
                print(f"{shown}:{line}:{col}: {word or '(module)'}")
            elif word:
                text[line - 1] = at[:col - 1] + f"{word} " + at[col - 1:]
        if not args.dry_run:
            file.write_text("\n".join(text))
    return 0


if __name__ == "__main__":
    sys.exit(main())
