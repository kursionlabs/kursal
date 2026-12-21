#!/usr/bin/env python3
"""Rewrite Kursal sources for the library's types and traits taking their brands last.

The types of core and std that took a brand before their other parameters now take it after them,
as every other type of the library does, and the traits Allocate and Mutate name their brand after
the result:

    Mutex['m, V, P]       -> Mutex[V, P, 'm]           (and std::sync::Mutex['m, V] -> Mutex[V, 'm])
    Held!['m, V, P]       -> Held![V, P, 'm]
    Guarded!['m, V, P, S] -> Guarded![V, P, S, 'm]
    Condvar['m, 'c, P]    -> Condvar[P, 'm, 'c]
    Occupied!['c, S]      -> Occupied![S, 'c]
    Counted!['k, 'p, S]   -> Counted![S, 'k, 'p]        (Shared! alike)
    SliceIter![T, 'k, C]  -> SliceIter![T, C, 'k]       (ListIter! alike)
    Allocate[C -> 'k, R]  -> Allocate[C -> R, 'k]       (Mutate alike)

Each written argument list of these names has its brands moved after its other arguments, keeping
their order. A file outside the library (any but those `--all` is given for) is rewritten only for
the names it imports from core, alloc or std, or writes with such a path, so that a type of its own
of the same name is left alone. A name it uses only through a glob import is not seen.

    python3 scripts/migrate_brands_last.py [--check] [--all] PATH...

PATH is a file or a directory, whose .kur, .md and .py files are rewritten. --check prints what would
change without writing. Running it twice changes nothing.
"""

import argparse
import os
import re
import sys
from pathlib import Path

TYPES = ("Mutex", "Held!", "Guarded!", "Condvar", "Occupied!", "Counted!", "Shared!", "SliceIter!", "ListIter!")
TRAITS = ("Allocate", "Mutate")
LIBRARY = r"(?:core|alloc|std)"


def names_imported(text: str) -> set[str]:
    """The names of TYPES and TRAITS this file takes from the library."""
    found: set[str] = set()
    for name in (*TYPES, *TRAITS):
        word = re.escape(name) + (r"" if name.endswith("!") else r"\b")
        imported = rf"^\s*(?:pub\s+)?use\s+{LIBRARY}::[^;]*(?<![\w!]){word}"
        qualified = rf"\b{LIBRARY}::(?:\w+::)*{word}\["
        if re.search(imported, text, re.M) or re.search(qualified, text):
            found.add(name)
    return found


def close(text: str, start: int) -> int:
    """The index of the `]` closing the `[` at `start`, or -1."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] in "[(":
            depth += 1
        elif text[i] in "])":
            depth -= 1
            if depth == 0:
                return i if text[i] == "]" else -1
    return -1


def split_top(text: str, sep: str) -> list[str]:
    parts, depth, last = [], 0, 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[last:i])
            last = i + len(sep)
            i = last
            continue
        i += 1
    parts.append(text[last:])
    return parts


def brands_last(args: str) -> str:
    parts = split_top(args, ",")
    if len(parts) < 2:
        return args
    items = [p.strip() for p in parts]
    brands = [p for p in items if re.fullmatch(r"'\w+", p)]
    if not brands or not any(p.strip() for p in items):
        return args
    others = [p for p in items if not re.fullmatch(r"'\w+", p)]
    reordered = others + brands
    if reordered == items:
        return args
    return ", ".join(reordered)


def rewrite(text: str, names: set[str]) -> str:
    if not names:
        return text
    alternatives = "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))
    pattern = re.compile(rf"(?<![\w!])({alternatives})\[")
    out, pos = [], 0
    for m in pattern.finditer(text):
        if m.start() < pos:
            continue
        name, open_at = m.group(1), m.end() - 1
        end = close(text, open_at)
        if end < 0:
            continue
        args = text[open_at + 1:end]
        if name in TRAITS:
            sides = split_top(args, "->")
            if len(sides) != 2:
                continue
            new = sides[0] + "-> " + brands_last(sides[1].strip())
            if brands_last(sides[1].strip()) == sides[1].strip():
                new = args
        else:
            new = brands_last(args)
        # The arguments may hold another of the names: rewrite them first.
        new = rewrite(new, names)
        out.append(text[pos:open_at + 1])
        out.append(new)
        pos = end
    out.append(text[pos:])
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="print the files that would change; write nothing")
    parser.add_argument("--all", action="store_true",
                        help="rewrite every use of the names, imported or not: for the library's own sources")
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    files: list[Path] = []
    for path in args.paths:
        if path.is_dir():
            for directory, subdirectories, names in os.walk(path):
                # Hidden directories and build outputs hold no sources.
                subdirectories[:] = sorted(d for d in subdirectories if not d.startswith(".") and not d.endswith(".build")
                                           and d not in ("node_modules", "target", "__pycache__"))
                files += [Path(directory) / n for n in sorted(names) if n.endswith((".kur", ".md", ".py"))]
        else:
            files.append(path)
    changed = 0
    for file in files:
        if file.resolve() == Path(__file__).resolve():
            continue
        text = file.read_text()
        names = set(TYPES + TRAITS) if args.all else names_imported(text)
        new = rewrite(text, names)
        if new != text:
            changed += 1
            lines = sum(a != b for a, b in zip(text.splitlines(), new.splitlines()))
            print(f"{file}: {lines} line{'s' if lines != 1 else ''}")
            if not args.check:
                file.write_text(new)
    print(f"{changed} file{'s' if changed != 1 else ''} {'would change' if args.check else 'changed'}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
