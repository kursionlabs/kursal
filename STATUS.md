# Status

Kursal is at version 0.1: usable for real programs, and young. This page says what to expect.

## Platforms

| | |
|---|---|
| Linux on x86_64 and aarch64 | supported: built and tested by CI, and released as tarballs |
| macOS 26 or later on aarch64 | supported: released as tarballs, which the release builds and tests; the test suite passes there, but CI does not run it |
| Windows, other systems | not supported |

Kursal compiles to C, so it needs a C compiler where it runs: Clang, or another named by
`$KURSAL_CC`.

## Stability

Nothing is stable before 1.0. The language, the standard library and the manifest format may each
change in any release, and a change says so in [`CHANGELOG.md`](CHANGELOG.md). Programs written for
one release may need changes for the next.

## What works

- **The language**: linear types, lent places, brands and capabilities, existential packages,
  traits and generics, closures, f-strings, iteration, modules and packages, `unsafe` and C calls.
- **The checker**: every program is lowered to KURS, which an independent checker verifies again
  before any C is written.
- **The compiler**: written in Kursal, it builds itself to a fixpoint; a reference compiler in Python
  accepts and rejects the same programs, with the same messages, and CI compares the two on every
  change.
- **The standard library**: files, standard streams, the environment, processes, OS threads, locks,
  condition variables, atomics, collections, arenas, formatting, hashing and time; a TOML reader.
- **Tooling**: `kursal doc` for API documentation, and Tree-sitter grammars for editors.

Kursal is used beyond this repository: [Krayon](https://github.com/kursionlabs/krayon), the static
site generator that builds [kursal.dev](https://kursal.dev), and a large kernel are written in it.

## What is missing

- **A package manager or registry.** Dependencies are directories, found by path or by name
  ([`docs/packages.md`](docs/packages.md)).
- **Privacy for free functions.** A module can be kept private, and an `impl` block's members are
  named only where the block is exposed (bare, `exposed(scope)` or `exposed`), but a free function,
  constant or type of a module others can reach is public, so `kursal doc` lists internal helper
  functions too.
- **Async.** There is none in the language and none is planned; it belongs in libraries.
- **Lints.** The compiler reports errors only; warnings such as unconditional recursion wait for a
  linting phase.
- **A debugger story.** Programs are debugged through their generated C.
- **Memory safety by default.** Kursal is not memory safe by default: libraries build safe
  abstractions, and `unsafe` marks the layer underneath them. The standard library records the
  contract of each of its `unsafe` functions ([`lib/std/CONTRACTS.md`](lib/std/CONTRACTS.md)).

Report what breaks, or what you miss, in the
[issues](https://github.com/kursionlabs/kursal/issues).
