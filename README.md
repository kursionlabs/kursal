# Kursal

Kursal is a systems programming language that compiles to C. Linear types, lent places, brands and
capabilities let a library say who owns a resource and who may touch it, and the compiler holds
every caller to it. Each check looks at one function and the signatures it calls, never another
function's body, so you can read code and know whether it will pass.

Learn the language at **[kursal.dev](https://kursal.dev)**: a quick start, a guide, a book and
worked examples.

```kursal
// A `!` at the end of a type's name makes it linear: every value of it must be used exactly once.
use std::io::printf;
struct Handle! { id: u64 }

fn open(id: u64) -> Handle! { Handle!.{ id } }

fn close(h: Handle!) {
    let { id } = h;
    printf(f"closed {id}\n");
}

fn main() {
    let a = open(1);
    let b = open(2);
    close(a);
    close(b);
}
```

```text
closed 1
closed 2
```

Forget `close(b)` and the program is rejected:

```text
hello.kur:16:1: hello::main: linear value 'b' is not consumed before return
```

Kursal is young: version 0.1, for Linux and macOS, with breaking changes expected before 1.0.
[`STATUS.md`](STATUS.md) says what works today and what does not, and
[`CHANGELOG.md`](CHANGELOG.md) what each release brought.

## The ideas

- **Linear types.** A type whose name ends in `!` must be used exactly once on every path: a
  forgotten handle or a double close is a compile error.
- **Places.** A parameter marked `&` or `@` lends the caller's place for one call, to read it or to
  change it. A lend never outlives its call, so there are no lifetimes to infer.
- **Brands and capabilities.** A brand names a domain, such as a region of memory; a capability
  grants access to it. References are plain copyable values, so a graph can point at itself and many
  readers can share a structure while the checker still knows who may write.
- **Contracts.** Raw memory and calls into C are `unsafe`, with the promise written beside them. A
  module states it once, hides the representation, and its safe callers inherit it.

Every program is lowered to KURS, a small core language that a separate checker verifies again
before any C is written. The compiler is written in Kursal and builds itself; a reference compiler in
Python is kept identical to it by differential tests.

## Install

Each release has a tarball for Linux on x86_64 and on aarch64, and for macOS on aarch64, on the
[Releases page](https://github.com/kursionlabs/kursal/releases), with its `SHA256SUMS`. Unpack it
anywhere; its `bin/kursal` finds the standard library in the `lib/` beside it:

```sh
tar -xzf kursal-0.1.0-x86_64-linux.tar.gz
printf 'fn main() { std::io::print("Hello, world!\\n").ignore(); }\n' > hello.kur
kursal-0.1.0-x86_64-linux/bin/kursal build hello.kur && ./a.out
```

On Linux it needs glibc 2.35 or later, and Clang (or the C compiler `$KURSAL_CC` names) with a
linker that does link-time optimization; on macOS, macOS 26 or later and Xcode's command line tools
(`xcode-select --install`). [`docs/building.md`](docs/building.md) has the details.

## Build from source

On Linux or macOS, with [uv](https://docs.astral.sh/uv/) and Clang:

```sh
git clone https://github.com/kursionlabs/kursal
cd kursal
scripts/bootstrap.sh
bin/kursal build examples/hello && ./a.out
```

[`docs/building.md`](docs/building.md) has the toolchain in full and the options of `kursal build`.

## Documentation

| | |
|---|---|
| [kursal.dev](https://kursal.dev) | the quick start, the guide, the book, and walkthroughs |
| [`examples/`](examples/README.md) | example programs, starting with the ones to read first, and programs the compiler must reject |
| [`lib/`](lib/README.md) | the standard library: `core`, `alloc`, `libc`, `std` and `toml` |
| [`docs/packages.md`](docs/packages.md) | packages and their manifest, `kur.toml` |
| [`docs/building.md`](docs/building.md) | building the compiler and programs, and the API reference |
| [`compiler/`](compiler/README.md), [`reference-compiler/`](reference-compiler/README.md) | the two compilers, KURS, the C backend, testing and fuzzing |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | reporting bugs, and what a change must pass |

## License

Kursal is licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <https://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or <https://opensource.org/licenses/MIT>)

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Kursal by
you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or
conditions.
