#!/usr/bin/env python3
"""Reports which packages of a build need trust, and which manifests would grant it.

    python3 scripts/trust_report.py [--diff] PATH

PATH is a package directory, its kur.toml, or a .kur file, as for `kursal build`. Every package the
build would reject, untrusted yet containing `unsafe` or `extern` or using a C hook of its manifest,
is listed with what it uses and the packages that depend on it:

    Package      Reason                 Required by
    fastmap      3 unsafe               app
    compression  2 extern               fastmap

The grants that would let the build through are found as the compiler finds trust, the grants
manifests already give included: a package is trusted only through a trusted dependent, and never
when its manifest gives up trust. A package that needs no trust is granted it only when that leads
to one that does, through grants it already gives or ones proposed for it, and never through one that
gives up trust. Only missing grants are proposed, and none that the others make unneeded; a
dependency that says `trusted = false` is shown with that line replaced. Packages no grant can reach
are listed apart. With `--diff`, it also prints, for each
manifest that would grant trust, the `trusted = true` lines to add to its dependency tables. This
script never edits a manifest: trusting a package is a decision to review its code, and is left to
whoever reads the report.
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference-compiler"))

from kursal.resolve import Package, load, toml_key, trust_uses, trusted_ids  # noqa: E402
from kursal.sexpr import KursError  # noqa: E402


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("path")
    parser.add_argument("--diff", action="store_true", help="print the manifest lines that would grant trust")
    args = parser.parse_args()
    try:
        packages = load(args.path, enforce=False)
        # The packages the build rejects: untrusted, yet using what only a trusted package may.
        needing = {p.id: uses for p in packages if not p.trusted and (uses := trust_uses(p))}
    except KursError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    if not needing:
        print("no package of the build needs trust")
        return 0

    def dependents(id: int) -> list[Package]:
        return [q for q in packages if id in q.deps.values()]

    def reaches(id: int, targets: set[int]) -> bool:
        """Whether a package in `targets` is `id` or among its dependencies, however deep, through packages
        that can be trusted: one that gives up trust passes none on."""
        seen, pending = set(), [id]
        while pending:
            current = pending.pop()
            if current in targets:
                return True
            if current not in seen and not packages[current].gives_up:
                seen.add(current)
                pending.extend(packages[current].deps.values())
        return False

    rows = [(packages[id].name, ", ".join(uses), ", ".join(q.name for q in dependents(id))) for id, uses in needing.items()]
    widths = [max(len(row[k]) for row in [("Package", "Reason", "Required by"), *rows]) for k in range(2)]
    for name, reason, required in [("Package", "Reason", "Required by"), *rows]:
        print(f"{name:<{widths[0]}}  {reason:<{widths[1]}}  {required}")
    # Grants are added a round at a time, and trust is found again after each as the compiler finds it
    # (`trusted_ids`), existing grants included. A round grants each package that needs trust from a trusted
    # dependent; when none can be, it grants a package that needs none but leads to one that does, so that
    # package's existing grants, or later ones, pass trust on.
    grants: list[tuple[int, int]] = []
    while True:
        trusted = trusted_ids(packages, set(grants))
        missing = {id for id in needing if id not in trusted and not packages[id].gives_up}
        if not missing:
            break
        frontier: list[tuple[int, int]] = []
        for id in range(len(packages)):
            if id in trusted or packages[id].gives_up:
                continue
            sources = [q for q in dependents(id) if q.id in trusted]
            if sources:
                frontier.append((sources[0].id, id))
        chosen = ([grant for grant in frontier if grant[1] in missing]
                  or [grant for grant in frontier if reaches(grant[1], missing)])
        if not chosen:
            break
        grants.extend(chosen)
    # Each grant that the others make unneeded goes, so that no grant left can be dropped.
    wanted = trusted & set(needing)
    for grant in list(grants):
        rest = {g for g in grants if g != grant}
        if wanted <= trusted_ids(packages, rest):
            grants.remove(grant)
    gave_up = [packages[id].name for id in needing if packages[id].gives_up]
    if gave_up:
        print(f"\ngive up trust in their manifests, so no grant reaches them: {', '.join(gave_up)}")
    unreached = [packages[id].name for id in needing if id not in trusted and not packages[id].gives_up]
    if unreached:
        print(f"\nno grant from a trusted package reaches: {', '.join(unreached)}")
    if args.diff:
        lines: dict[Path, list[str]] = {}
        for source, id in grants:
            q = packages[source]
            if q.manifest is None or q.manifest.suffix != ".toml":
                continue
            with q.manifest.open("rb") as file:
                specs = tomllib.load(file).get("dependencies", {})
            # One alias of the dependency is enough: the first without `trusted = false` if there is one, whose
            # line would be replaced, and else the first.
            aliases = sorted(a for a, d in q.deps.items() if d == id)
            alias = min(aliases, key=lambda a: ("trusted" in specs.get(a, {}), a))
            change = "-trusted = false\n+trusted = true" if "trusted" in specs.get(alias, {}) else "+trusted = true"
            lines.setdefault(q.manifest, []).append(f"[dependencies.{toml_key(alias)}]\n{change}")
        for manifest, added in lines.items():
            print(f"\n--- {manifest}")
            for text in added:
                print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
