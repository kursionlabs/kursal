# Building from source

You need:

- Linux or macOS. On Linux `scripts/bootstrap.sh` runs each compiler it builds under `ulimit -v` and
  `timeout`, capped at 6 GB of address space and 10 minutes; macOS refuses the address-space cap, and
  has the time limit only with coreutils' `gtimeout`.
- [uv](https://docs.astral.sh/uv/), which provides Python 3.12 or later for the reference compiler.
- Clang, or another C compiler named by `$KURSAL_CC`, and a linker that does link-time optimization:
  `kursal build`, the bootstrap's included, compiles a file per module with `-flto=thin`, so the GNU
  linker needs LLVM's gold plugin (`LLVMgold.so`), which most distributions install with Clang. On
  macOS, Xcode's Clang and linker do (`xcode-select --install`).

The tested toolchain is Clang 23.1, GNU ld 2.47, uv 0.9 and Python 3.12. From the repository root:

```sh
scripts/bootstrap.sh
bin/kursal build examples/hello && ./a.out
```

`scripts/bootstrap.sh` takes a few minutes. The reference compiler, in Python, builds `compiler/`,
and the result builds it again into `bin/kursal`; with `--check`, `bin/kursal` builds it a third
time and must write the same C. Both compilers find the standard library in `$KURSAL_LIB`, else in
`lib/` beside the directory of the compiler, and compile C with `$KURSAL_CC`, else `clang`, at `-O3`
(the bootstrap's stage 0 at `-O1`).

## Building a program

`kursal build PATH` builds a package, its `kur.toml` or a single `.kur` file into `a.out` in the
current directory. The generated C goes to `a.out.build`, a file per module, which Clang or GCC
compiles in parallel and links with link-time optimization; another `$KURSAL_CC` gets the C as one
file, `a.out.c`. Its options:

| Option | |
|---|---|
| `-o OUTPUT` | write the executable to `OUTPUT`, and its C to `OUTPUT.build` (or `OUTPUT.c`) |
| `--full-lto` | link Clang's output with its full LTO instead of ThinLTO: links slower, optimizes the modules as one |
| `--single-c` | compile the C as one file, with any compiler: builds slower, runs a little faster |
| `--single-c --full-lto` | the optimized build: the one file compiled with full LTO, so the optimizer runs over it again at the link |
| `--emit-c` | print the C instead of building; `kursal build PATH --emit-c > /dev/null` checks a package, a library too |
| `--times` | print how long each stage takes, to standard error |

`kursal check` checks a KURS file, the core language the compiler lowers to, rather than a source
package. Run `kursal --help` for the other commands, and `kursal COMMAND --help` for one.

[`examples/README.md`](../examples/README.md) lists the example programs, starting with the ones to read
first, and [`packages.md`](packages.md) describes a package's manifest, `kur.toml`.

## API documentation

`kursal doc` generates the content of a documentation site from a package's public modules, `//!`
module comments, `///` item comments, and declaration signatures; the site's configuration and
theme are in [`docs/site/`](site/). For the standard library and its dependencies:

```sh
bin/kursal doc lib/std -o docs/generated/src
cp -R docs/site/. docs/generated
krayon build docs/generated
```

See [`docs/README.md`](README.md) for serving the generated site.

## Repository

| Directory | Contents |
|---|---|
| [`reference-compiler/`](../reference-compiler/) | the reference compiler, in Python: source to KURS (the core language) to C |
| [`compiler/`](../compiler/) | the compiler, in Kursal, which builds itself and must agree with the reference compiler |
| [`lib/`](../lib/) | the standard library packages: `core`, `alloc`, `libc` (the C runtime and its bindings), `std` (over `core`, `alloc` and `libc`), `toml` (over `core` and `alloc`) |
| [`examples/`](../examples/) | example programs and libraries, and programs the compiler must reject |
| [`editors/`](../editors/) | Tree-sitter grammars and highlight queries for `.kur` and readable `.kurs` |
| [`scripts/`](../scripts/) | `bootstrap.sh`, which builds `compiler/` into `bin/kursal` |

See [`reference-compiler/README.md`](../reference-compiler/README.md) to use and test the reference
compiler, and [`compiler/README.md`](../compiler/README.md) for the compiler and its C backend.
