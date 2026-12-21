# Changelog

Each release of Kursal, and what it brings. Before 1.0, any release may break programs written for
the one before; an entry says how.

## 0.1.0 (unreleased)

The first release.

**Language**

- Linear types (`Name!`): used exactly once on every path, checked in each function alone.
- Lent places: `&x` lends a place to read for one call, `@x` to change it; a receiver is lent on
  the dot, `a.@tick()`.
- Brands, capabilities and existential packages (`exists 'r. ...`), for memory and other resources
  that many references point into while one capability says who may write.
- Traits and generics, closures (lent, with their captures in place), f-strings, `for` loops over
  iterators, pattern matching, and constants.
- `unsafe` blocks and `extern` C functions, with a module's contract stated once for its safe
  callers.
- Packages with a `kur.toml` manifest; dependencies by path, by name through `$KURSAL_PATH` and
  package roots, and in cycles. A package may supply the build's C runtime (`[package.runtime]`)
  and its heap (`[package.heap]`), so a kernel or a freestanding program brings its own.
- An entry is any function whose arguments and result have `core::process::FromArgs` and
  `ExitStatus` instances: `fn main()`, `fn main() -> i32`, `fn main() -> Result[(), Error!]`, ...

**Compiler**

- The self-hosted compiler, which builds itself to a fixpoint, and a reference compiler in Python
  that agrees with it.
- KURS, the core language every program is lowered to, verified again by an independent checker,
  then optimized by KURS-to-KURS passes that are checked again (inlining of forwarders and of
  f-strings' closures).
- C output a file per module, linked with ThinLTO; `--single-c --full-lto` for the optimized build.
- `kursal doc`, which generates an API reference site.

**Library**

- `core`: options and results, iteration, slices, text and UTF-8, capabilities and shared reads
  (`core::cap::Shared!`), atomics, parking and locks, a frame allocator, formatting, number parsing
  and printing (shortest round-trip floats), SipHash, sorting and `Duration`.
- `alloc`: `Buffer!`, `Vec!`, `HashMap!`, owned boxes and their fused containers (`OwnedVec!`,
  `OwnedMap!`), arenas; fallible constructors and `try_reserve` for programs that must survive
  running out of memory.
- `std`: files, standard streams with buffered output that never allocates, the environment,
  processes, OS threads, mutexes and condition variables, and time.
- `libc`: the C runtime; `toml`: a TOML reader.

**Tooling**

- Release tarballs for Linux on x86_64 and aarch64.
- Tree-sitter grammars and highlight queries for `.kur` and readable KURS.
