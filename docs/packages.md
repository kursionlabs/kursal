# Packages

A package is a directory with a manifest, `kur.toml`, and its sources: every `.kur` file under the
source root, but in a directory reached through a symbolic link, is a module, named by its path
(`a/lib.kur` and `a.kur` are both module `a`), and
`lib.kur` at the root is the package's root module. Each directory and file name on that path is a
module name, which a path can write: a name that is neither a keyword nor one the compiler seals
(`my-mod.kur` and `i32.kur` are errors). A module's declarations and imports take no name of its
child modules, and the root module's none of the package's dependencies. A single `.kur` file also builds on its own, as
a package that depends on the standard library `std`.

The root module is a module like the others. In a module, a name other than `package` and those always in
scope is one of these, looked for in this order: a local or a type parameter, innermost first; the module's own declarations, imports and child
modules; the package's dependencies; and what the module's globs bring in. Another module's
declarations, the root's included, are named by path (`package::config::load`) or imported
(`use package::load;`). A module's own declaration or import may take a dependency's name outside the
root, and then means its own; any other clash is an error where the names are declared, and two globs
that bring in different things under one name are an error where the name is used.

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
| `name` | the package's name, required: a name a path can write, as a module's is (a single package file's name is its file's), and not `core`, `alloc`, `libc` or `std` unless it is that toolchain package |
| `kind` | `"library"` (the default) or `"executable"` |
| `entry` | an executable's entry function, required for one and not allowed in a library: a path in the package, bare (`"main"`) or from `package` (`"package::main"`, `"package::server::main"`). Its result is the exit status through `core::process::ExitStatus`, so an executable needs `core` in its build; every executable's entry is checked, a dependency's too |
| `source_root` | the directory of the sources, relative to the manifest; the default is `"src"` |
| `link_flags` | an array of nonempty strings, each passed as one argument to the C compiler after the generated C and C sources, without a shell; the flags of every dependency are passed too, so a library can declare its own `-l` |
| `c_sources` | an array of C source paths, relative to the package, compiled with the generated C into every executable that depends on the package |
| `[package.runtime]` | the C functions an executable's C `main` calls, each optional: `start` first, `exit` with the exit status instead of returning it, and `trap` with the function's name when a check fails instead of the trap instruction alone. At most one package of a build has one; the toolchain's `libc` does, so a program on `std` gets its start-up and trap report, and one on `core` alone none |
| `[package.heap]` | the C functions `alloc` allocates, resizes and frees with, all three, called as C's `malloc`, `realloc` and `free` are: `allocate` with a size, never 0, for a block aligned for any type, or null; `reallocate` with such a block and a new size, never 0, for the block moved or not, or null with the block left as it was; `free` with such a block. At most one package of a build has one; the toolchain's `libc` names C's own, so a program on `std` allocates with them, and a freestanding program that uses `alloc` names its own |
| `trusted` | `false` gives up trust: the package is untrusted in every build, its own included (see below); `true` is not allowed |
| `[dependencies.NAME]` | a dependency, imported as `NAME` (`use NAME::module::Item;`), so `NAME` is a module name (see above); `path` is its directory or its `kur.toml`, relative to the manifest, and without it the package is found by its name; `trusted = true` trusts it (see below), and is not allowed for a toolchain package |
| `[packages]` `roots` | an array of directories, relative to the manifest, where dependencies written by name are found; read only from the manifest of the package a build is given |

A dependency without a `path` is the package of its name: `core`, `alloc`, `libc` and `std` are the
toolchain's library, in [`lib/`](../lib/) (or `$KURSAL_LIB`), whose names nothing else may take, installed or not. Any
other name `NAME` is the directory `ROOT/NAME` that holds a `kur.toml`, looked for first in the
directories of `$KURSAL_PATH` (separated by `:`), then in the `roots` of the manifest the build is
given, and last in the toolchain's library directory, where other packages, such as `toml`, may be
installed:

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

Another package sees what the root module exports: its own declarations (`export load;`), modules
(`export io;`), whose every declaration it can then name, and the names a module re-exports
(`export sort_impl::{sort_stable_at, sort_unstable_at};`). A declaration of the root that the root does
not export is private to the package, and only the root lists its own declarations in exports. A module that is not exported is private to its package: its functions,
constants and types are named only inside the package (`unknown or private member sys of std`). That
is how a library keeps a helper named by a path out of its API: in a module it does not export,
which may be a small one its modules share (`std::sys`), or the one a public module re-exports its
API from (`alloc::collections::vec` from `vec_impl`), so the documentation lists the API under the
public path and leaves the helpers out. What is reached through a type, its methods, its fields and
its construction, follows exposure instead, wherever the type is named: an `impl` block that is
bare or `exposed(scope)`, and a struct or enum that is not exposed. A trap or diagnostic names a
function by the module that declares it (`alloc::collections::vec_impl::VecIn!::at`).

Dependencies may form a cycle: two packages may depend on each other, as
[`examples/toy_kernel`](../examples/toy_kernel/kur.toml) and
[`examples/toy_arch`](../examples/toy_arch/kur.toml) do. A build reads the manifests it reaches from
the package it is given, each directory once, and compiles every package it reaches into one
program, so a call from one package of a cycle to another is an ordinary direct call. Each package
keeps its own namespace: it sees another's items only through that package's exports, and a module
the other keeps private stays private. Rules that cross packages apply as they do within one: two
structs that hold each other by value are an infinite layout, and constants that refer to each other
are rejected.

A package is trusted or untrusted. Only a trusted package may contain the `unsafe` or `extern`
token, anywhere in its source (not in a comment or a string's text, but in an f-string's
interpolation), or use the C hooks of a manifest. Those hooks are `[package.runtime]` and
`[package.heap]`, which name C functions the generated C calls with the hooks' and the heap's
signatures whatever the functions are, and `link_flags` and `c_sources`, which go to the C compiler of
every executable that depends on the package. They come after the flags the compiler itself passes,
so they can override them (`-fstack-clash-protection` among them, which
[`lib/std/CONTRACTS.md`](../lib/std/CONTRACTS.md) relies on). The checker sees none of this, so it is
what a reviewer of a trusted package reads.

A build trusts:

- the package it is given, unless that package's manifest says `trusted = false`;
- the toolchain packages `core`, `alloc`, `libc` and `std`, the packages in those directories of the
  toolchain's library (any other library installed there, such as `toml`, is not part of the
  toolchain);
- each dependency a trusted package's manifest trusts, unless the dependency gives up trust:

  ```toml
  [dependencies.fastmap]
  path = "../fastmap"
  trusted = true
  ```

A trusted package can already do anything through `unsafe`, so its trust in its own dependencies
grants nothing more. An untrusted package's `trusted = true` counts for nothing. Trust belongs to a
package, not to the dependency that reaches it, so a package that two others depend on is trusted
when either trusted package trusts it. The first `unsafe` or `extern` in an untrusted package, or its
first hook, is an error that says which manifest would trust it:

```
fastmap/lib.kur:3:9: package fastmap is not trusted, so it cannot use `unsafe`; set trusted = true under [dependencies.fastmap] in app/kur.toml
```

`kursal trust PATH` prints the packages of a build as a tree of dependencies. For each package it
gives its directory, why it is trusted or not, and what in it needs trust. A trusted package that
trusts others is marked `delegates trust to` them, since removing its trust would remove theirs; one
that neither needs trust nor delegates it is marked `uses none of it`; and an untrusted one that uses
what it may not is marked `which it may not`. A library's author can write `trusted = false` in its manifest to learn, at
their own build, that a change made it need trust.

Trust is a boundary of memory safety, not a sandbox. An untrusted package cannot break what the
checker proves, but it can still read files, start processes or threads, allocate, and exit, through
safe APIs. Whether a caller may do those things is decided by the capabilities those APIs ask for.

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
