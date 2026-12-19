#!/usr/bin/env python3
"""Rewrites kur.toml dependencies on the toolchain's library to name-only dependencies.

    python3 scripts/migrate_deps.py [--check] PATH...

Every kur.toml under each PATH is rewritten in place (`--check` only reports what would change). A
dependency whose `path` names the toolchain library's package of the same name, such as

    [dependencies.std]
    path = "../../lib/std"

loses its `path` line and becomes `[dependencies.std]`, found by its name. The toolchain library is
`$KURSAL_LIB`, else the `lib/` of the checkout this script is in. A dependency on any other package
keeps its path: list its parent directory under `[packages] roots` in the root manifest, or in
`$KURSAL_PATH`, to write it by name as well.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path

LIB = Path(os.environ.get("KURSAL_LIB") or Path(__file__).resolve().parent.parent / "lib").resolve()
SECTION = re.compile(r"^\s*\[\s*dependencies\.([A-Za-z_][A-Za-z0-9_]*)\s*\]\s*$")
PATH = re.compile(r"^\s*path\s*=\s*\"([^\"]*)\"\s*(#.*)?$")
HEADER = re.compile(r"^\s*\[")


def migrate(text: str, manifest: Path) -> str:
    """The manifest with each `path` to the toolchain library's package of the dependency's name
    removed."""
    out, section = [], None
    for line in text.splitlines(keepends=True):
        header = SECTION.match(line)
        if header:
            section = header.group(1)
        elif HEADER.match(line):
            section = None
        elif section is not None and (m := PATH.match(line)):
            target = (manifest.parent / m.group(1)).resolve()
            if target == (LIB / section).resolve() and (LIB / section / "kur.toml").exists():
                continue
        out.append(line)
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true", help="report what would change, writing nothing")
    ap.add_argument("paths", nargs="+", type=Path)
    args = ap.parse_args()
    files = sorted({f.resolve(): f for p in args.paths
                    for f in ([p] if p.is_file() else p.rglob("kur.toml"))
                    if ".git" not in f.parts}.values())
    changed = 0
    for f in files:
        text = f.read_text()
        new = migrate(text, f)
        if new != text:
            changed += 1
            print(f)
            if not args.check:
                f.write_text(new)
    print(f"{len(files)} manifests, {'would change' if args.check else 'changed'} {changed}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
