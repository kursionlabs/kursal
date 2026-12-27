"""Build an executable package with the reference compiler.

    uv run python tools/build.py PACKAGE OUTPUT [--times] [--kurs PATH] [-O LEVEL]

writes OUTPUT.c and compiles it (stopping first if OUTPUT or OUTPUT.c is one of the packages' inputs), with the C runtime (`lib/libc`), into OUTPUT (by `kursal.cc`:
`$KURSAL_CC`, else Clang, at -O3, or -O LEVEL), reporting a C compiler that cannot run or fails; with --kurs, also
writes the lowered program, serialized as KURS, to PATH.
"""

import argparse
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Iterable, Optional

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from kursal.cc import c_compiler, cc_command, linked  # noqa: E402
from kursal.cgen import emit_c  # noqa: E402
from kursal.check import check_program  # noqa: E402
from kursal.kurs import write_program  # noqa: E402
from kursal.lower import lower  # noqa: E402
from kursal.resolve import Package, resolve, runtime_of  # noqa: E402
from kursal.sexpr import KursError  # noqa: E402
from kursal.sigs import signatures  # noqa: E402


def guard_outputs(output: Path, packages: Iterable[Package], also: Iterable[Path] = ()) -> None:
    """Stops a build of `output` that would write over one of its inputs (a module's file, a manifest or a
    C source): what a build of `output` writes is `output`, `output.c`, what is under `output.build` and
    each of `also` (`--kurs`), each compared as the system resolves it, through symbolic links."""
    written = {output.resolve(), output.with_name(output.name + ".c").resolve(), *(path.resolve() for path in also)}
    build_dir = output.with_name(output.name + ".build").resolve()
    for package in packages:
        manifest = [] if package.manifest is None else [package.manifest]
        for path in [*package.files.values(), *manifest, *package.c_sources]:
            real = path.resolve()
            if real in written or real.is_relative_to(build_dir):
                raise SystemExit(f"error: building {output} would write over {path}, an input of package {package.name}")


def build(package: Path, output: Path, times: bool, kurs: Optional[Path] = None, level: int = 3, paranoid: bool = False) -> None:
    started = time.monotonic()

    def stage(name: str) -> None:
        nonlocal started
        if times:
            print(f"{name}: {time.monotonic() - started:.1f}s", file=sys.stderr)
        started = time.monotonic()

    resolver = resolve(package)
    guard_outputs(output, resolver.packages, [] if kurs is None else [kurs])
    sigs = signatures(resolver)
    stage("signatures")
    program = lower(resolver, sigs)
    stage("lower")
    entry = resolver.packages[0].entry_decl
    if entry is None:
        raise SystemExit("this package has no executable entry")
    if kurs is not None:
        kurs.write_text(write_program(program))
        stage("KURS")
    facts = check_program(program)
    stage("check")
    c_text = emit_c(program, facts, program.entry, runtime_of(resolver.packages), files=resolver.file, paranoid=paranoid)
    stage("C")
    c_file = output.with_name(output.name + ".c")
    c_file.write_text(c_text)
    compiler = c_compiler()
    # The C compiler's own diagnostics go to stderr as it writes them; a failure is reported after them.
    try:
        c_sources, link_flags = linked(resolver.packages)
        built = subprocess.run(cc_command([str(c_file), *c_sources], str(output), *link_flags, level=level))
    except OSError as error:
        raise SystemExit(f"cannot run the C compiler {compiler} (error {error.errno})")
    stage("cc")
    if built.returncode < 0:
        raise SystemExit(f"the C compiler {compiler} was killed by signal {-built.returncode}")
    if built.returncode != 0:
        raise SystemExit(f"the C compiler {compiler} exited with status {built.returncode}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("package", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--times", action="store_true", help="print the time each stage takes")
    parser.add_argument("--paranoid", action="store_true", help="check the program again after each KURS pass")
    parser.add_argument("--kurs", type=Path, metavar="PATH", help="also write the lowered program as KURS to PATH")
    parser.add_argument("-O", type=int, choices=range(4), default=3, dest="level", metavar="LEVEL",
                        help="the C compiler's optimization level, 0 to 3 (default 3)")
    args = parser.parse_args()
    failure: list[BaseException] = []

    def run() -> None:
        try:
            build(args.package, args.output, args.times, args.kurs, args.level, args.paranoid)
        except KursError as error:
            failure.append(SystemExit(f"error: {error}"))
        except BaseException as error:  # noqa: BLE001 - re-raised on the main thread
            failure.append(error)

    # A large package recurses deeply through lowering and checking.
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 30)
    worker = threading.Thread(target=run)
    worker.start()
    worker.join()
    if failure:
        raise failure[0]


if __name__ == "__main__":
    main()
