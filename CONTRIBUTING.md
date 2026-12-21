# Contributing

Report bugs and propose changes in the repository's GitHub issues. The compiler in `compiler/` must
accept and reject the same programs as the reference compiler, with the same messages, and produce
the same output, so a change to the language changes both, with tests in
`reference-compiler/tests/`. Before sending a change, run:

```sh
cd reference-compiler
uv sync
uv run mypy                          # static types of the reference compiler
uv run python tools/test.py -j 8     # every test module, compiler/ against the reference too
cd ..
scripts/bootstrap.sh --check         # the compiler builds itself to a fixpoint
```

[`reference-compiler/README.md`](reference-compiler/README.md) has more ways to run the tests, and
[`compiler/README.md`](compiler/README.md) how the compiler is built and compared.

## Releases

A tag `vX.Y.Z` runs [`.github/workflows/release.yml`](.github/workflows/release.yml): it builds the
compiler on Linux for x86_64 and aarch64, checks that the tag is the version `kursal --version`
prints, tests each tarball unpacked on its own, and makes a draft release of them, which a
maintainer reviews and publishes. Each release has an entry in [`CHANGELOG.md`](CHANGELOG.md).

## Where things are

| Directory | Contents |
|---|---|
| [`reference-compiler/`](reference-compiler/) | the reference compiler, in Python: source to KURS (the core language) to C |
| [`compiler/`](compiler/) | the compiler, in Kursal, which builds itself and must agree with the reference compiler |
| [`lib/`](lib/) | the standard library packages: `core`, `alloc`, `libc` (the C runtime and its bindings), `std` (over `core`, `alloc` and `libc`), `toml` (over `core` and `alloc`) |
| [`examples/`](examples/) | example programs and libraries, and programs the compiler must reject |
| [`editors/`](editors/) | Tree-sitter grammars and highlight queries for `.kur` and readable `.kurs` |
| [`scripts/`](scripts/) | `bootstrap.sh`, which builds `compiler/` into `bin/kursal` |

`scripts/bootstrap.sh` has the reference compiler build `compiler/`, and the result build it again
into `bin/kursal`; with `--check`, `bin/kursal` builds it a third time and must write the same C.
Both compilers find the standard library in `$KURSAL_LIB`, else in `lib/`, and compile C with
`$KURSAL_CC`, else `clang`, at `-O3` (the bootstrap's stage 0 at `-O1`).
See [`reference-compiler/README.md`](reference-compiler/README.md) to use and test the reference
compiler, and [`compiler/README.md`](compiler/README.md) for the compiler and its C backend.

[`docs/building.md`](docs/building.md) has the toolchain the build needs.
