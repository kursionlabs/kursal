# Packages

A package is a directory with a manifest, `kur.toml`, and its sources: every `.kur` file under the
source root, but in a directory reached through a symbolic link, is a module, named by its path
(`a/lib.kur` and `a.kur` are both module `a`), and
`lib.kur` at the root is the package's root module. A single `.kur` file also builds on its own, as
a package that depends on the standard library `std`.

```toml
[package]
name = "app"
kind = "executable"
entry = "main"
source_root = "."

[dependencies.std]

[dependencies.util]
path = "../util"
```

| Key | |
|---|---|
| `name` | the package's name; required |
| `kind` | `"library"` (the default) or `"executable"` |
| `entry` | an executable's entry function, required for one and not allowed in a library: a path in the package, bare (`"main"`) or from `package` (`"package::main"`, `"package::server::main"`) |
| `source_root` | the directory of the sources, relative to the manifest; the default is `"src"` |
| `link_flags` | an array of nonempty strings, each passed as one argument to the C compiler after the generated C and C sources, without a shell; the flags of every dependency are passed too, so a library can declare its own `-l` |
| `c_sources` | an array of C source paths, relative to the package, compiled with the generated C into every executable that depends on the package |
| `[package.runtime]` | the C functions an executable's C `main` calls, each optional: `start` first, `exit` with the exit status instead of returning it, and `trap` with the function's name when a check fails instead of the trap instruction alone. At most one package of a build has one; the toolchain's `libc` does, so a program on `std` gets its start-up and trap report, and one on `core` alone none |
| `[package.heap]` | the C functions `alloc` allocates, resizes and frees with, all three, called as C's `malloc`, `realloc` and `free` are: `allocate` with a size, never 0, for a block aligned for any type, or null; `reallocate` with such a block and a new size, never 0, for the block moved or not, or null with the block left as it was; `free` with such a block. At most one package of a build has one; the toolchain's `libc` names C's own, so a program on `std` allocates with them, and a freestanding program that uses `alloc` names its own |
| `[dependencies.NAME]` | a dependency, imported as `NAME` (`use NAME::module::Item;`); `path`, its only key, is its directory or its `kur.toml`, relative to the manifest; without it, the package is found by its name |
| `[packages]` `roots` | an array of directories, relative to the manifest, where dependencies written by name are found; read only from the manifest of the package a build is given |

A dependency without a `path` is the package of its name: `core`, `alloc`, `libc` and `std` are the
toolchain's library, in [`lib/`](../lib/) (or `$KURSAL_LIB`), whose names nothing else may take. Any
other name `NAME` is the directory `ROOT/NAME` that holds a `kur.toml`, looked for first in the
directories of `$KURSAL_PATH` (separated by `:`), then in the `roots` of the manifest the build is
given:

```toml
[packages]
roots = ["../vendor"]
```

So `KURSAL_PATH=$HOME/src kursal build app` builds `app` against a checkout of `util` in
`$HOME/src/util`, without editing a manifest. Every package of a build finds its names in the same roots, those
of the build's own manifest, so a name is one package throughout a build. A name in two directories
of `$KURSAL_PATH`, or in two `roots`, is an error (`.../kur.toml: package util is in both ... and
...; give its path`), as are a name found nowhere and a package whose name is not the one it was
found by.

Dependencies may form a cycle: two packages may depend on each other, as
[`examples/toy_kernel`](../examples/toy_kernel/kur.toml) and
[`examples/toy_arch`](../examples/toy_arch/kur.toml) do. A build reads the manifests it reaches from
the package it is given, each directory once, and compiles every package it reaches into one
program, so a call from one package of a cycle to another is an ordinary direct call. Each package
keeps its own namespace: it sees another's items only through that package's exports, and a module
the other keeps private stays private. Rules that cross packages apply as they do within one: two
structs that hold each other by value are an infinite layout, and constants that refer to each other
are rejected.

A manifest is trusted as `unsafe` code is. `[package.runtime]` and `[package.heap]` name C functions,
which the generated C calls with the hooks' and the heap's signatures whatever the functions are, and
`link_flags` and `c_sources` go to the C compiler of every executable that depends on the package,
after the flags the compiler itself passes, so they can override them (`-fstack-clash-protection`
among them, which [`lib/std/CONTRACTS.md`](../lib/std/CONTRACTS.md) relies on). The checker sees
none of it: a dependency's manifest is code of the build, to be reviewed as its `unsafe` blocks are.

A build of `OUTPUT` writes `OUTPUT`, `OUTPUT.c` or what is under `OUTPUT.build`, and stops before it
writes anything if one of those is a module's file, a manifest or a C source of the build. In
`OUTPUT.build` it removes only files an earlier build listed there (`kursal-files`) as its own.
`kursal c FILE --type-header HEADER` likewise stops if `HEADER` is `FILE`, as the system resolves
them.

A manifest is checked when it is read, before its sources or its dependencies are. Any other key
in the manifest, in `[package]` or in a dependency's table is an error (`.../kur.toml: unknown
manifest key version`), as are a `kind` other than those two (`.../kur.toml: manifest kind must be
"library" or "executable"`) and an `entry` in a library (`.../kur.toml: manifest entry is only for
kind "executable"`). The standard library is `std`, over `core`, `alloc` and `libc`, all in
[`lib/`](../lib/); a package that needs `core` alone depends on it directly, as
[`examples/core_only`](../examples/core_only/kur.toml) does.
