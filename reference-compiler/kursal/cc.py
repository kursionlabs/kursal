"""The C compiler every build and test uses, and its flags: `$KURSAL_CC` when it is set, else Clang.

`-O3` optimizes (a build may ask for another level: the bootstrap builds its stage 0 at `-O1`,
which compiles in about two thirds of the time and runs once); `-w` silences warnings about generated code (unused labels and variables, the
standard library's own prototypes of C functions); `-fno-builtin` keeps the C compiler from giving
a function the meaning of the C library function of the same name, which an `extern` or a Kursal
function may declare with another type; `-fstack-clash-protection` touches every page of a frame
larger than one as it is reserved, so a deep stack stops at its guard page instead of stepping over
it into other memory (another thread's stack). `compiler/main.kur` runs the same command.

The C runtime is a package's: `lib/libc` lists its C files and the threads library in its manifest
(`c_sources`, `link_flags`), as any package does, and names the hooks C's `main` calls
(`[package.runtime]`, `resolve.RUNTIME_HOOKS`). A build links what its packages list and nothing else."""

import os
from collections.abc import Iterable

from .resolve import Package

# The flags besides the optimization level, and all of them at the default level.
CODE_FLAGS = ("-w", "-fno-builtin", "-fno-math-errno", "-fstack-clash-protection")
FLAGS = ("-O3", *CODE_FLAGS)


def c_compiler() -> str:
    return os.environ.get("KURSAL_CC") or "clang"


def linked(packages: Iterable[Package]) -> tuple[list[str], list[str]]:
    """The C sources and the link flags of `packages`, which an executable of theirs is built with."""
    packages = list(packages)
    return ([str(source) for package in packages for source in package.c_sources],
            [flag for package in packages for flag in package.link_flags])


def cc_command(sources: list[str], output: str, *extra: str, level: int = 3) -> list[str]:
    """Compile and link `sources` into `output` at `-O{level}`, with the arguments `extra` after them."""
    return [c_compiler(), f"-O{level}", *CODE_FLAGS, *sources, *extra, "-o", output]
