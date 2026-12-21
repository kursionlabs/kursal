# The standard library

The toolchain's library is four packages, and one more beside them:

| Package | |
|---|---|
| [`core`](core/) | everything that needs no allocator and no operating system: options and results, iteration, slices and text, capabilities and brands, atomics, formatting, hashing, sorting, parsing numbers |
| [`alloc`](alloc/) | `core` and a heap: `Buffer!`, `Vec!`, `HashMap!`, owned boxes and their fused containers, arenas |
| [`libc`](libc/) | the C runtime a hosted program starts in, and the C functions `std` calls |
| [`std`](std/) | `core` and `alloc` re-exported, with files, standard streams, the environment, processes, threads, locks and time |
| [`toml`](toml/) | a TOML reader, over `core` and `alloc` |

A program depends on `std` unless it says otherwise; a package that needs `core` alone depends on it
directly, as [`examples/core_only`](../examples/core_only/kur.toml) does. `kursal doc` generates the
API reference ([`docs/README.md`](../docs/README.md)).

Text goes out through writers (`std::fmt::Write`): `print("done\n")` prints literal text to
standard output and `eprint` to standard error, allocating nothing, and `printf(f"{n} files\n")` and
`eprintf` print an f-string. An f-string is a closure lent to a call, which writes into the writer it
is given: any writer writes one, `out.writef(f"{n} files\n")`, and a function takes one as
`&msg: closure(&_: (), Output!) -> Output!` and calls it, `msg(&(), out)`. Its `{x}` parts are
evaluated when it is called. Text kept for later is written into a `Buffer!`,
`Buffer!::new().writef(f"...")`. `stdout()` and `stderr()` write through the runtime's own buffer, line
by line on a terminal. `out.put(x)` formats a literal, a number, a
`bool` or a `Buffer!` into any writer, a `Buffer!` or `stdout()` among them, and
`out.write(@cx, bytes)` copies the bytes of a view read through the capability `cx` lends.

Running out of memory aborts a program: the library's constructors, and every operation that grows a
container (`push`, `insert`, a write to a buffer, an arena's allocations), stop it with `abort` when
`malloc` or `realloc` fails, and return no error for it. A program that must recover makes its
containers with the fallible constructors, which return an `AllocError` instead (`try_new`,
`try_with_capacity`, listed in [`lib/alloc/lib.kur`](alloc/lib.kur)), and grows them ahead of time
with `try_reserve`, which returns the error with the container as it was. Room reserved so is used
without allocating; only growing past it aborts.
[`lib/std/CONTRACTS.md`](std/CONTRACTS.md) records the obligation of every function with a raw
pointer in its signature, and why the rest are safe.

A type, trait or function of the library takes its brands after its other parameters, keeping their own order:
`Slice[T, 'k]`, `HashMap![K, V, B, 'k]`, `Mutex[V, P, 'm]`, `Condvar[P, 'm, 'c]`, and a trait's
outputs alike, `Allocate[C -> R, 'k]`. A library's own types are better written the same way.
