# Changelog

Each release of Kursal, and what it brings. Before 1.0, any release may break programs written for
the one before; an entry says how.

## Unreleased

Changes since 0.1.0; a breaking one says what to change.

**Language**

- Impl blocks are exposed as types are (`impl`, `exposed(scope) impl`, `exposed impl`). A bare
  block's methods and constants are named only in its own module, so a type's API needs
  `exposed impl`. `kursal doc` leaves out members of blocks not exposed to every package.
- Only trusted packages may use `unsafe`, `extern`, `[package.runtime]`, `[package.heap]`,
  `link_flags` and `c_sources`. A build trusts its own package, the toolchain, and each dependency
  a trusted package marks `trusted = true`; `[package] trusted = false` gives up trust.
  `kursal trust PATH` shows why each package is trusted, and `scripts/trust_report.py --diff`
  lists the grants a build needs.
- Unsafe traits (`unsafe trait`), whose instances are written `unsafe instance` and take on the
  trait's obligations.
- A method's path takes only the method's own type arguments; the impl's go on the type
  (`Box[i32]::get`). An impl head gives every parameter or none.
- Methods can be named through a type alias (`Alias::method`).
- A method call considers a trait only where it may hold of the receiver, judged by type heads, so
  two traits sharing a method name no longer clash on a type only one of them has an instance for.
- A blanket impl's methods (`forall W where Write[W]. impl W`) are found only in modules that
  import or glob the module declaring the impl. Add `use std::fmt::writers;` (or `use core::fmt;`)
  where `put`, `write` or `writef` is called, `use std::iter;` for the iterator adapters, `use
  std::collections::vec;` for `collect_vec` and `use std::buffer;` for `collect_bytes`.
- A local may hold a value of a brand opened in the function body wherever the brand is in scope,
  lent, matched in place or read for its variant tag included. Lowering no longer reports
  `frontend limitation: locally branded value ... requires structural SSA lowering`. In KURS a local's
  type may mention a brand a block binds; the checker requires the brand in scope where the local is
  accessed, and an edge either keeps it as itself or leaves the local empty.
- Closures are opaque: a closure is called, passed or constrained, and no longer destructured or
  read by field (`g.env`). A struct with `env` and `code` fields is no longer callable. A closure's
  environment is its captures in the order they first occur in its body.

**Library**

- Memory blocks and buffers are branded with their source (`UninitIn!['a]`, `BufferIn!['a]`); a
  source is the unsafe trait `MemorySource`, and the heap is `'static`.
- One vector and one map: `VecIn![T, 'a]` and `HashMapIn![K, V, B, 'a]` own their block directly,
  with `Vec![T]` and `HashMap![K, V]` the heap's. `OwnedVec!`, `OwnedMap!` and the branded
  `Vec!`/`HashMap!` are gone; `bind` gives references into the elements.
- `Owned![T]` is `Box![T]` (`BoxIn![T, 'a]` for any source), and `bind` replaces `open`.
  Buffers are bound the same way.
- Running out of memory traps, instead of calling C's `abort`.
- `Arena!::new()` takes no seed; maps in a domain take it from the context
  (`core::hash::SeedHash`).
- The arena context trait is `Place`; `Allocate` names getting memory from a source.
- A type's implementation helpers are private to its module.
- `std::fmt::writers` re-exports `core::fmt`, the module whose import brings the writer methods.
  `collect_vec` moved to `std::collections::vec`.
- `std::process::current_exe` gives the path of the running executable. The compiler finds
  the `lib/` beside its own directory through it, so an unpacked release works without `/proc`.

**Compiler**

- `kursal build --paranoid` runs the checker again after each optimization pass over KURS, so a
  pass that breaks the program stops the build before any C is written.

**Tooling**

- Release tarballs for macOS on aarch64 (macOS 26 or later, with Xcode's command line tools).
- The test suite runs on macOS; the tests that need `/dev/full`, GNU ld's `--wrap`, an
  address-space limit or `sched_setaffinity` are skipped there.

## 0.1.0 (2026-12-22)

The first release.

**Language**

- Linear types (`Name!`): used exactly once on every path, checked in each function alone.
- Lent places: `&x` lends a place to read for one call, `@x` to change it; a receiver is lent on
  the dot, `a.@tick()`.
- Brands, capabilities and existential packages (`exists 'r. ...`), for memory and other resources
  that many references point into while one capability says who may write.
- Traits and generics, closures (lent, with their captures in place), f-strings, `for` loops over
  iterators, pattern matching, and constants.
- `unsafe` functions and expressions, and `extern` C functions, with a module's
  contract stated once for its safe callers.
- Packages with a `kur.toml` manifest; dependencies by path, by name through `$KURSAL_PATH` and
  package roots, and in cycles. A package may supply the build's C runtime (`[package.runtime]`)
  and its heap (`[package.heap]`), so a kernel or a freestanding program brings its own.
- An entry is any function whose arguments and result have `core::process::FromArgs` and
  `ExitStatus` instances: `fn main()`, `fn main() -> i32`, `fn main() -> Result[(), Error!]`, ...
- Source is ASCII outside string literals and comments.
- A suffixed integer literal has its suffix's type wherever it is written: `999u8` does not fit
  `u8`, in a match pattern as in an expression, and a pattern's suffix is the scrutinee's type.
- An enum in the niche layout whose payload would be a pointer to itself is rejected; hold the
  pointer in a struct.

**Compiler**

- The self-hosted compiler, which builds itself to a fixpoint, and a reference compiler in Python
  that agrees with it.
- KURS, the core language every program is lowered to, verified again by a checker,
  then optimized by KURS-to-KURS passes that are checked again (inlining of forwarders and of
  f-strings' closures).
- C output a file per module, linked with ThinLTO; `--single-c --full-lto` for the optimized build.
- `kursal doc`, which generates an API reference site.
- A build never writes over its own inputs, and removes only files an earlier build wrote.
  Manifests are trusted: building a package runs the C compiler on the sources it names.

**Library**

- `core`: options and results, iteration, slices, text and UTF-8, capabilities and shared reads
  (`core::cap::Shared!`), atomics, parking and locks, a frame allocator, formatting, number parsing
  and printing (shortest round-trip floats), hashing through a hasher a map is built with
  (`Hasher`, `BuildHash`; SipHash by default), sorting and `Duration`.
- `alloc`: `Buffer!`, `Vec!`, `HashMap!`, owned boxes and their fused containers (`OwnedVec!`,
  `OwnedMap!`), arenas; fallible constructors and `try_reserve` for programs that must survive
  running out of memory.
- `std`: files, standard streams with buffered output that never allocates, the environment,
  processes, OS threads, mutexes and condition variables, and time.
- `libc`: the C runtime; `toml`: a TOML reader.

**Tooling**

- Release tarballs for Linux on x86_64 and aarch64.
- Tree-sitter grammars and highlight queries for `.kur` and readable KURS.
