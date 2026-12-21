#!/usr/bin/env python3
"""Rewrites Kursal sources for maps generic over their hash (`core::hash::BuildHash`).

    python3 scripts/migrate_hasher.py [--check] [--import-from MODULE] PATH...

Every `.kur` file under each PATH is rewritten in place (`--check` only reports what would change),
and the Kursal in the string literals of a `.py` file under a `tests` directory, for its map types
alone (the builder written `std::hash::Seed`):

- a map type written with today's arguments gains the builder `Seed`, SipHash's, before its brand:
  `ArenaMap[K, V, 'k]`, `ArenaSet[K, 'k]`, `HashMap![K, V, 'k]` and `OwnedMap![K, V]` become
  `ArenaMap[K, V, Seed, 'k]`, `ArenaSet[K, Seed, 'k]`, `HashMap![K, V, Seed, 'k]` and
  `OwnedMap![K, V, Seed]` (a map written with one more type argument already has its
  builder), and a file that does so and does not import `Seed` gets
  `use std::hash::Seed;` (`--import-from core::hash` for a package below `std`);
- a `Hash` instance, and a function whose signature threads a `HashState` (a helper an instance
  calls), become generic over the state: `HashState` becomes `H`, the `forall` gains `H` and
  `Hasher[H]`, and every `Hash[T, C]` in it becomes `Hash[T, C, H]`;
- any other `HashState` becomes `SipHash`, and an import of `HashState` imports `Hasher` (and
  `SipHash`, where the file still names it).

Running it twice changes nothing the second time. It edits text, not syntax trees: read its diff.
"""

from __future__ import annotations

import argparse
import difflib
import re
import sys
from pathlib import Path

# Each map and the number of its type arguments (brands aside) before the builder.
MAPS = {"ArenaMap": 2, "ArenaSet": 1, "HashMap!": 2, "OwnedMap!": 2,
        # Constructors called with explicit type arguments give the impl's, the builder's too.
        "HashMap!::new": 2, "HashMap!::try_new": 2, "OwnedMap!::new": 2, "OwnedMap!::try_new": 2,
        "ArenaMap::new": 2, "ArenaSet::new": 1}


def close_of(text: str, i: int) -> int:
    """The index of the bracket closing the `[` at `i`."""
    depth = 0
    for k in range(i, len(text)):
        if text[k] in "[(":
            depth += 1
        elif text[k] in "])":
            depth -= 1
            if depth == 0:
                return k
    raise ValueError("unbalanced brackets")


def top_args(inner: str) -> list[str]:
    """The comma-separated arguments of a bracket's contents, nested brackets kept whole."""
    args, depth, start = [], 0, 0
    for k, ch in enumerate(inner):
        if ch in "[(":
            depth += 1
        elif ch in "])":
            depth -= 1
        elif ch == "," and depth == 0:
            args.append(inner[start:k].strip())
            start = k + 1
    args.append(inner[start:].strip())
    return [a for a in args if a]


def extend(text: str, name: str, count: int, extra: str, types_only: bool = False) -> str:
    """Appends `extra` to every `name[...]` with exactly `count` arguments (or, with `types_only`,
    `count` arguments that are not brands)."""
    pattern = re.compile(r"(?<![A-Za-z0-9_!:])" + re.escape(name) + r"\[")
    out, pos = [], 0
    for m in pattern.finditer(text):
        if m.start() < pos:
            continue
        open_at = m.end() - 1
        end = close_of(text, open_at)
        inner = text[open_at + 1:end]
        out.append(text[pos:open_at + 1])
        inner = extend(inner, name, count, extra, types_only)
        args = top_args(inner)
        if len([a for a in args if not (types_only and a.startswith("'"))]) == count:
            # The new argument goes before the brands, which come last.
            k = len(args)
            while k > 0 and args[k - 1].startswith("'"):
                k -= 1
            inner = ", ".join(args[:k] + [extra] + args[k:])
        out.append(inner)
        out.append("]")
        pos = end + 1
    out.append(text[pos:])
    return "".join(out)


def generic_items(lines: list[str]) -> list[str]:
    """Makes every item that threads a `HashState` through its signature generic over it."""
    out: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        indent = len(line) - len(line.lstrip())
        head = line.strip()
        threads = head.startswith(("fn ", "unsafe fn ")) and "-> HashState" in line and ": HashState" in line and "HashState::new" not in line
        instance = head.startswith("instance Hash[")
        if not (threads or instance):
            out.append(line)
            i += 1
            continue
        # The item's lines: to the closing brace at its indentation.
        j = i
        while j < len(lines) and lines[j] != " " * indent + "}":
            j += 1
        body = lines[i:j + 1]
        if any("HashState::new" in b for b in body):
            out.extend(body)
            i = j + 1
            continue
        body = [extend(b.replace("HashState", "H"), "Hash", 2, "H") for b in body]
        # Its forall: the line above, at its indentation, or a new one.
        prev = out[-1] if out else ""
        if prev.strip().startswith("forall ") and len(prev) - len(prev.lstrip()) == indent:
            prev = extend(prev, "Hash", 2, "H")
            params, _, where = prev.strip()[len("forall "):].rstrip(".").partition(" where ")
            if "H" not in [p.strip() for p in params.split(",")]:
                params += ", H"
            premises = [p for p in top_args(where)] if where else []
            if "Hasher[H]" not in premises:
                premises.append("Hasher[H]")
            out[-1] = " " * indent + "forall " + params + (" where " + ", ".join(premises) if premises else "") + "."
        else:
            out.append(" " * indent + "forall H where Hasher[H].")
        out.extend(body)
        i = j + 1
    return out


def migrate(text: str, import_from: str, python: bool = False) -> str:
    if python:
        # Kursal in a test's string literals: map types only, with the builder's full path.
        for name, count in MAPS.items():
            text = extend(text, name, count, "std::hash::Seed", types_only=True)
        return text
    for name, count in MAPS.items():
        text = extend(text, name, count, "Seed", types_only=True)
    text = "\n".join(generic_items(text.split("\n")))
    names_state = any("HashState" in line and not line.startswith("use ") for line in text.split("\n"))
    # Imports of `HashState`: `Hasher`, and `SipHash` where the file still names it.
    def fix_import(m: re.Match[str]) -> str:
        names = [n.strip() for n in m.group(2).strip("{}").split(",")]
        wanted = []
        for n in names:
            if n == "HashState":
                wanted.append("Hasher")
                if names_state:
                    wanted.append("SipHash")
            else:
                wanted.append(n)
        unique = sorted(set(wanted), key=lambda n: (n[0].islower(), n))
        inner = ", ".join(unique)
        return f"use {m.group(1)}::{{{inner}}};" if len(unique) > 1 else f"use {m.group(1)}::{inner};"
    text = re.sub(r"^use ((?:std|core)::hash)::(\{[^}]*\bHashState\b[^}]*\}|HashState);", fix_import, text, flags=re.M)
    text = re.sub(r"\bHashState\b", "SipHash", text)
    if re.search(r"(?<![A-Za-z0-9_:])Seed(, '\w+)*\]", text) and not re.search(r"^use [^;]*\bSeed\b[^;]*;", text, re.M):
        same = re.search(r"^use " + re.escape(import_from) + r"::(\{[^}]*\}|\w+);$", text, re.M)
        if same:
            names = [n.strip() for n in same.group(1).strip("{}").split(",")]
            merged = ", ".join(sorted(set(names + ["Seed"]), key=lambda n: (n[0].islower(), n)))
            text = text[:same.start()] + f"use {import_from}::{{{merged}}};" + text[same.end():]
        else:
            uses = [m.end() for m in re.finditer(r"^use [^;]*;\n", text, re.M)]
            at = uses[-1] if uses else 0
            text = text[:at] + f"use {import_from}::Seed;\n" + text[at:]
    return text


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="report what would change, and change nothing")
    ap.add_argument("--import-from", default="std::hash", metavar="MODULE", help="where `Seed` is imported from")
    ap.add_argument("paths", nargs="+", type=Path)
    args = ap.parse_args()
    changed = 0
    for root in args.paths:
        found = [root] if root.is_file() else [*root.rglob("*.kur"), *(p for p in root.rglob("*.py") if "tests" in p.parts)]
        for path in sorted(found):
            text = path.read_text()
            new = migrate(text, args.import_from, path.suffix == ".py")
            if new == text:
                continue
            changed += 1
            if args.check:
                sys.stdout.writelines(difflib.unified_diff(text.splitlines(True), new.splitlines(True), str(path), str(path)))
            else:
                path.write_text(new)
    print(f"{'would change' if args.check else 'changed'} {changed} files", file=sys.stderr)


if __name__ == "__main__":
    main()
