# reference-compiler

The reference compiler for Kursal (Python package `kursal`), the implementation of the language that
the self-hosted compiler in [`compiler/`](../compiler/) must agree with: source text is parsed,
resolved, typed, lowered to KURS (the core language), checked, and translated to C. The translation
leaves out what the C would not use, reads values where they lie instead of copying them, passes
large aggregates by pointer, and turns calls in tail position into jumps (`plan.py`, `cgen.py`;
[`compiler/README.md`](../compiler/README.md), "The C backend"). Before the C, two passes over KURS
inline forwarders and closures used once (`inline.py`) and propagate copies (`copies.py`).

It needs only Python 3.12+. [uv](https://docs.astral.sh/uv/) manages the
development tools (`pyproject.toml`, `uv.lock`); mypy checks `kursal/`.

## Pipeline

| Stage | Module | Output |
|---|---|---|
| Parse | `parser.py` | the surface AST of `syntax.py` |
| Resolve | `resolve.py` | the package graph from `kur.toml`; every path bound to what it names |
| Signatures | `sigs.py`, `formation.py`, `layout.py`, `coherence.py`, `termination.py` | declaration types in core terms, each type alias replaced by the type it stands for; folded constants, but for arithmetic on `usize` and `isize`, which the C compiler folds |
| Inference | `infer.py`, `unify.py`, `types.py` | the type of every expression; call targets; closure captures |
| Lowering | `lower.py`, `placeflow.py` | a KURS program (`core.py`), with `&` places and block contracts |
| Checking | `check.py` | acceptance by the core rules |
| KURS passes | `inline.py`, `copies.py` | the checked program with calls inlined and copies propagated; with `--paranoid`, checked again after each |
| C | `plan.py`, `cgen.py`, `mangle.py` | one C translation unit |

`kurs.py` reads and writes serialized KURS (S-expressions, `sexpr.py`), and `readable.py`
prints it in the readable notation. `literals.py` holds the rules for scalar literals that
inference, lowering and the checker share, and `cc.py` the C compiler command.

`usize` and `isize` are pointer-sized (`uintptr_t` and `intptr_t` in C), and one C file serves 32-bit
and 64-bit targets. Their literals range over 64 bits. Constant arithmetic on them is not evaluated
here: `sigs.py` keeps it as an `OpConst`, lowering emits its instructions, and the C compiler folds
them at the target's width. An array length, which a type must know, cannot use such arithmetic.
[`compiler/README.md`](../compiler/README.md), "Pointer-sized integers", has the details.

## The rule of each stage

Each stage decides by a rule that can be stated in a few lines. Every stage after signatures works on
one function at a time: what it decides about a function follows from that function's body and the
signatures of what the body names, never from another function's body. The one exception is the
check that ends lowering, that specialization terminates (below). Only type inference repeats
anything until nothing changes, and only within one body. The self-hosted compiler follows the same
rules, module for module.

**Parse** (`parser.py`) reads one file. The grammar is LL(1): the current token alone decides every
choice, with no further lookahead and no backtracking.

**Resolve** (`resolve.py`) reads the manifests and each module's syntax. A path names what the
module's own declarations, its `use` items, or the packages its manifest depends on give that name.
No function body decides what another module's names mean.

**Signatures** (`sigs.py` and the checks it calls) read declarations, not bodies. Each declaration gets
its core type or signature from what it writes, and each constant is folded from its expression.
This is the one stage that looks across the program, over declarations alone. Coherence compares the
instance heads of each trait pairwise, and termination finds the instances' premise cycles once, as
strongly connected components (Tarjan), and requires each premise edge within one to decrease its
first argument.

**Inference** (`infer.py`) reads one body and the signatures. Unification solves an equality when it
meets it. Field selection, method lookup and trait selection wait until a type they need has a known
head, and `solve` runs whatever has become ready until nothing is; so do the shapes a `let exists`,
a bare label, a case's payload tuple and a `foreach` take apart. Divergence is a constraint on types:
a value fits where it is used when its type is `!` or is the type expected there, decided once its
type is known. A join is `!` when all it joins is, and a block when one of its statements is. What
still waits once the body has been walked is settled in stages: what must be `!` first, then each
value whose type no waiting lookup will determine, which takes the expected type. Nothing has a
default: a `pack` whose type is still unknown, what still waits after that, and an integer literal
whose type is still unknown, is an error. The waiting is the one fixed point left in the compiler;
it never leaves the body.

**Lowering** (`lower.py`, `placeflow.py`) reads one inferred body. Each construct
becomes blocks, SSA values, places and lends by its own rule. Place flow then gives every block its
contract (which places are empty, which enums' variants are known, which views are open) in one pass
over the blocks in reverse postorder:

- a block's contract is the merge of what its forward edges bring: a place empty on one edge is
  empty, a variant or a view is known only where every edge agrees;
- a loop's head keeps the state its forward edges bring, and each back edge must bring that state
  again. The checker requires it of every edge anyway; where a back edge does not, place flow
  reports it at the loop.

Lowering ends with the one check that reads across bodies (`termination.check_mono_termination`). A
generic function gets a specialization for each list of type arguments it is called at, so a recursive
component that called itself at ever larger types (`f[T]` calling `g[Wrap[T]]`, which calls `f`) would
never finish making them. The call graph's strongly connected components are found once (Tarjan), and
every call within one must pass each type parameter unchanged or at types independent of the caller's
parameters. Whether a function passes can therefore depend on the body of another function in its
component. Like the checks of signatures, this is a check of the whole program, and the only one
that reads bodies. The C stage checks it again, for KURS written by hand.

**Checking** (`check.py`) reads one KURS function and the signatures. Each block is checked alone
against its declared contract. Each instruction is checked by its own rule. Each edge's state must
entail its target's contract, and each call must meet its callee's signature. Nothing is inferred:
the contracts are written in KURS, so a function passes or fails whatever any other body says.

A brand is named by its label, which a block binds as a brand parameter or with an `open`, and an
edge passes a brand to its target's parameter as a `(brand $b)` argument. A local place's type may
mention a brand of the function, `'static`, or a brand some block of the function binds (`type
formation: a local's type may mention only a brand of its function or one a block of it binds`). Its
contents keep their brands' identities by two rules:

- a block reads, writes, lends or opens a path of a local only where every brand of the local's type
  is in scope (`local_brand_out_of_scope`); naming the path empty in its contract reaches nothing,
  so it needs none;
- an edge to a block that does not declare the local empty passes each brand of the local's type the
  function does not bind to a parameter of the target of the same name, as itself
  (`local_brand_kept_by_edge`). Otherwise the target declares it empty, and the edge discards what it
  holds by the ordinary rule, which a linear value fails.

So a value of a brand does not outlive the blocks that bind the brand, and a loop that opens a fresh
brand each time round starts each pass with the local empty: its head does not take the brand, and
if it did, the next `open` of the same label would fail (`open_binder_already_scope`).

**C** (`plan.py`, `cgen.py`) reads one checked function and the signatures of what it calls. The plan
decides what the C leaves out, each by one scan:

- **Live values.** One backward scan over the blocks, then a worklist that only adds facts: for each
  newly live value, what defines it, an edge's argument or a pure instruction's operands.
- **Forwarded parameters.** One pass in reverse postorder. A block parameter shares the variable of
  the one original its forward edges bring, which their earlier sources have settled. At a loop's
  head it does so only when each back edge brings back the parameter's own value, passed along
  parameters alone, which a backward search from the back edge's argument decides.
- **Residences.** Each block alone. A value is read where it lies while nothing writes a path
  overlapping it: no store, and no call lending such a path. Memory under a place parameter counts
  as a local place, since the lend that passed it promises nothing else reaches it.

How a function is called follows from its signature alone. A value parameter over four words is
passed by pointer, and so are a tuple result's large elements, through out pointers (`request`). A
place parameter is `restrict`, unless the function's own tail call to itself moves one. Each
specialization of a generic function is made once, when first requested.

## Builtins

The primitive types, `Never` (also written `!`) and the traits `Copy`, `Exposed`, `Sized`, `Atomic` and
`AtomicInteger` are always in scope. Everything else the compiler provides is a builtin, named `builtin::name`, and only package
`core` writes such a path (anywhere else it is an error, `only package core names builtins`). `core`
exports each builtin from the module it belongs to, as it would any other name (`export
builtin::NonNull;`, the `export` form of `use`), and every other package imports it from there:
`use core::ptr::NonNull;`, `use std::mem::sizeof;` through the standard library, or a path such as
`core::cap::fresh()`.

| Module | Builtin | |
|---|---|---|
| `core::cap` | `Brand['k]` | the witness type of brand `'k`: Copy and zero-size |
| | `fresh()` | a new brand's witness, `exists 'k. Brand['k]` |
| | `unsafe static_brand()` | the witness of `'static` |
| `core::ptr` | `NonNull[T]` | a pointer that is never null; `core::ptr` gives it its methods |
| | `unsafe load_volatile(p)`, `unsafe store_volatile(p, v)` | volatile access, as `p.load_volatile()` and `p.store_volatile(v)` |
| `core::mem` | `sizeof[T]()` | the size of `T` in bytes, 0 for a zero-size type |
| | `unsafe alloca[T]()` | room for a `T` in the calling function's frame; `T` is `Sized` |
| | `enum_variant(&place)`, `enum_variant(value)` | the index of an enum value's variant, beside the value when it is taken by value |
| `core::atomic` | `unsafe fence(ordering)` | a memory fence |
| `core::process` | `trap()` | stops the program at once (C's `__builtin_trap`; with libc's runtime, after writing standard output and `trap in` and the function on stderr); its type is `fn() -> !` |

`sizeof` is a function of one type argument, like `alloca`, not syntax. The operations of a raw
pointer (`p.load()`, `p.store(v)`, `p.offset(n)`, `p.atomic_load(o)`, `p.compare_exchange(...)`,
`p.fetch_add(...)`) are methods of `*T`, and need no import. A raw load, store or `alloca` needs
`Sized` of its type, so never at a zero-size type, and `Sized[T]` at a type parameter `T`. An atomic
operation works on a pointer to an integer, a `bool` or a raw pointer, and the arithmetic (`fetch_add`
and the rest) only on an integer; at a type parameter `T`, `Atomic[T]` and `AtomicInteger[T]` say so,
and they hold of nothing else, so no instance of either is written. `p.offset(n)`
is the address `n` elements of `T` past `p` (`core::ptr::offset`), C's `p + n`, pointer arithmetic
the C compiler follows where arithmetic on the address as an integer would hide it; at a zero-size
`T` it is `p`.

## KURS names

In KURS a bare atom is the IR's own vocabulary, a primitive type or a type parameter; a name with
`::` is always the program's, fully qualified (`core::option::Option`). No parameter, binder or brand
has a declared type's name (`type formation: Foo is a declared type, not a parameter name`), which
would read as the declaration wherever a type is unfolded; the front end's are never so named. A linear type's name ends
with `!`, as in the source, in its declaration and in every reference: `(type alloc::owned::Box!
...)`, `(alloc::owned::Allocation! $k)`, `(fun alloc::buffer::Buffer!::new ...)`; a type is linear exactly
when its name ends with `!`. The checker holds a declaration to the source's rule: a type without the
`!` is `Copy` when its type parameters are (`type formation: type S holds a linear type; declare it
S!`). In C a symbol escapes the `!` as `_21`
(`_ZN4kurs5alloc6buffer9Buffer_213new17h...E`, `mangle.path_segments`), and a type's readable C name
leaves it out (`K_alloc_buffer_Buffer`).

- **Types**: `struct`, `enum`, `tuple`, `array`, `exists` and `foreach` (whose pattern `(ptr F)`
  binds the pointee), and `(ptr T)`, `(non_null T)`, `(brand $k)`, `(fn (PTYPE*) RET)` (an
  unsafe function's type `(fn (unsafe) (PTYPE*) RET)`).
- **Premises**: `(Copy T)`, `(Exposed T)` and `(Sized T)` (a finite by-value layout of non-zero size,
  which `ptr_load`, `ptr_store` and `alloca` need of their type; not a premise of a type declaration),
  and `(Atomic T)` and `(AtomicInteger T)` (an integer, `bool` or raw pointer, and an integer: the
  types the atomic operations, and their arithmetic, work on; not premises of a type declaration).
- **Builtin operations**: `int_cast` (between integers, modular), `float_cast` (by value, with a
  float on one side or both: an integer to the nearest float; a float toward zero to an integer,
  saturating, NaN to 0; a float to the nearest of the other width), `to_ptr` (a `non_null` as its
  `ptr`), `cast` (a reinterpretation, never from a number to a number), `sizeof`,
  `alloca`, `fresh`, `static_brand` and `trap` (of type `!`, so the block ends with `unreachable`);
  `sqrt` (of an `f32` or `f64`, correctly rounded, the C compiler's `__builtin_sqrt`);
  through a raw pointer `ptr_load`, `ptr_store`,
  `ptr_load_volatile`, `ptr_store_volatile` and `ptr_offset` (a pointer and a `usize`, to a pointer
  of the same type); and the atomics, each with its ordering: one
  `ptr_atomic_KIND` per atomic method of `*T`, whatever the method's own spelling (`ptr_atomic_load`,
  `ptr_atomic_store`, `ptr_atomic_swap`, `ptr_atomic_compare_exchange`, `ptr_atomic_fetch_add`,
  `_sub`, `_and`, `_or`, `_xor`), and `fence`, which takes no pointer.
- **Unsafety** is marked only by the `(unsafe (= ...))` wrapper of one instruction, in an unsafe
  function too: the `(unsafe)` clause of a function's declaration, and of its type, makes calling it
  an unsafe operation, and authorizes nothing in its body. The operations that need the wrapper are exactly `UNSAFE_OPS` (`core.py`; `kurs::core::is_unsafe_op`):
  `cast`, `alloca`, `static_brand`, the `ptr_` loads and stores, the atomics and `fence`; a call needs
  it when its callee is unsafe or when it lends a raw pointer's target (`&*%p`).

## A worked example: Counter

[`examples/counter`](examples/counter/lib.kur) is a complete package with no dependencies, a library, since
an executable needs `core`; the runner makes C's `main` call its `main`. It starts a counter at 40, branches on its value, and lends it to `bump`, which stores 41 and returns 41.
The result adds the updated field and the returned value, so the program exits **82**.

```bash
uv run python examples/counter/walkthrough.py            # regenerate examples/counter/generated, then verify
uv run python examples/counter/walkthrough.py /tmp/out   # write elsewhere, leaving the snapshots alone
```

The runner calls `resolve`, `signatures`, `lower`, `check_program` and `emit_c`, and writes
[the inferred annotations](examples/counter/generated/annotations.txt),
[readable KURS](examples/counter/generated/program.kurs), [C](examples/counter/generated/program.c) and
[the KURS serialization](examples/counter/generated/program.sexpr). It then reads the serialization back,
checks it, requires the same C from both routes, and builds and runs both executables.

What to look for in each output:

- **Inference.** `bump`'s `@counter: Counter` uses the place parameter mode. `main`'s `counter` gets
  binding ID 1, which appears in the name of its place.
- **Lowering.** The call lends `&counter#1` to `counter::bump`, and the field read uses
  `load &counter#1.value`. The `if` branches to `b8` and `b9`, which pass `result` to
  `join13(%r12: u32)`. Its use in the sum reads that SSA value with `copy %r12`.
- **Place contracts.** Each block declares its assumptions about places on entry. The checker
  checks each block against its own contract and each jump against its target's contract.
- **C.** The call to `bump` passes `&p_counter_1`. Both arms assign `join13_r12` before jumping to
  `L_join13`. Place contracts are checked during compilation.

## Packages

A package is a directory with a `kur.toml`; [`docs/packages.md`](../docs/packages.md) lists
the manifest's keys. Both build commands resolve each of a package's `c_sources` against its
directory and compile those of every package with the generated C, then pass every package's
`link_flags`, in package traversal order, as arguments of their own; native dependencies such as
libuv are needed only by the packages that declare them.

An executable's entry is a safe, non-generic function without premises,
`fn main(args: A) -> R` or `fn main() -> R`. Lowering wraps it in a
function of its own, `main#entry` (`entry.py`), which makes the `A` from
C's `argc` and `argv` through `core::process::FromArgs`, calls the entry,
and makes the `R` the exit status through `core::process::ExitStatus`,
whatever `R` is, so an executable needs `core` in its build. Every
executable's entry is wrapped and checked, a dependency's too, though C's
`main` enters only the root package's. The wrapper is ordinary KURS,
checked with the rest of the program, and the compiler knows no library
type by name; the instances decide what an entry may take and return.
`std` and `core` give these:

| Entry | Exit status |
|---|---|
| `fn main()` | 0 (`core`) |
| `fn main() -> i32` | the result (`core`) |
| `fn main() -> Result[T, E]` | what `T` or `E` exits as (`core`) |
| `fn main() -> Result[(), std::io::Error!]` | 0 for `Ok`; for `Err`, 1, once `error: DESCRIPTION (error ERRNO)` is written to stderr (`std::io`) |

each with or without a parameter `args: std::process::Args`, which
`std::process` makes from `argv` and `argc`. A package may give its own
types instances too (`std::process` re-exports both traits). An entry of
another shape, or whose types no instance can hold for, is an error:

```text
the entry app::main must be safe, not generic and without premises, and take nothing or one argument by value
the entry app::main returns u32, for which no instance of core::process::ExitStatus holds
```

The backend writes C's `main` for the wrapper, which is `fn() -> i32` or
`fn(usize, *(*u8)) -> i32` and nothing else: `main(void)`, or
`main(int argc, char **argv)`, which passes them on. It calls the hooks
the build's runtime names, the `[package.runtime]` of the one package that
has one (`resolve.runtime_of`): with `std`, `lib/libc`'s.

With libc's runtime, the `main` of an executable first calls its `start`,
`kur_libc_process_start` in `start.c`: it opens
`/dev/null` on each of the descriptors 0, 1 and 2 the process started
without, so no file the program opens takes a standard stream's number, and
ignores SIGPIPE, so a write to a closed pipe returns EPIPE to the program
rather than ending it, and sets SIGCHLD to its default action, so that only
`std::process` reaps the children it started. It ends through `kur_libc_process_exit` with the exit
status, never by returning: a `main` that returned would run C's `exit`
without the flag that lets only one `exit` run, beside a thread still in
`std::process::exit`. The C of a KURS file with an entry (`python3 -m kursal
--emit-c --entry NAME`, `kursal c --entry NAME`) is for targets that bring
their own start-up code and C library, or none, and its `main` calls only the
entry and returns its status.

Such a target's own C and assembly can use the program's types by name. `--type-header HEADER` with
one `--header-type TYPE` or more (`python3 -m kursal FILE.kurs --type-header types.h --header-type
arch::registers::Registers`, the same with `kursal c`) writes HEADER: the C definitions of each TYPE
and of the types its fields need, exactly as the program's C defines them, in dependency order
behind an include guard. A chosen type is `exposed`, not generic, and has a C struct of its own (it
is not zero-size, and not an enum in the niche layout). A struct's field `name` is the member
`f_name`, a tuple's element `k` is `ek`, and an enum is `uint32_t tag` (its variants numbered in
order) with a union `payload` of the members `v_Variant`; assembly can take offsets from a file that
the C compiler makes from the header with `offsetof`. The header is made apart from the program's C,
so its names depend only on the chosen types and those their fields need: a type is `K_` and its
path, `K_arch_registers_Registers`, and a generic instance or a type with no name, such as an
array, is named from its kind (`K_core_option_Option`, `K_array`), numbered when two share a name.

The header also carries constants: each `--header-const CONST` (`--header-const arch::trap::RUN_SYSCALL`)
is a `#define` by the last segment of its path, `#define RUN_SYSCALL 1`, and two chosen constants
with one last name, or one named as a C keyword, are an error. So is one whose `#define` would change
another name of the header, for C or for assembly alone: a name C reserves (one that begins with `_`),
one `<stddef.h>` or `<stdint.h>` declares or may (`NULL`, `SIZE_MAX`, a macro that begins with `INT`
or `UINT` and ends with `_MAX`, `_MIN`, `_WIDTH` or `_C`, a type `int…_t` or `uint…_t`), or a name
the header's definitions use, its guard `KURSAL_TYPES_H` among them. A constant there is an integer or a
`bool` whose value is known before the target: lowering records each such `const` in KURS, as
`(const (in MODULE) PATH TYPE LITERAL)`, which code does not use, since it uses the value. A constant
of `usize` or `isize` computed with arithmetic is not one, since the C compiler folds that at the
target's width, nor is a float or a string. Its value is one that C and the assembler both read, with
no suffix: a `bool` is `1` or `0`, an integer above the largest `int64_t` is in hexadecimal
(`0xffffff0000000000`), and a negative one is in parentheses (`(-5)`). The `#define`s come first, and
the type definitions are inside `#ifndef __ASSEMBLER__`, so an assembly file the C preprocessor reads
(`.S`) can include the header for its constants.

HEADER is rewritten only when its text changes, so a build tool sees it changed only when the types
or constants did.

Every `.kur` file under the source root is a module, named by its path
(`a/lib.kur` and `a.kur` are both module `a`). A single `.kur` file can also be
compiled on its own; it then depends on the standard library `std` when one is
installed at `$KURSAL_LIB/std` (by default `lib/std` at the repository root).

## Usage

```bash
cd reference-compiler
uv sync
uv run python -m kursal FILE.kurs                         # check serialized KURS
uv run python -m kursal FILE.kurs --emit-c --entry main   # check, then emit C
uv run python -m kursal FILE.kurs --emit-c --type-header types.h --header-type T --header-const N   # and T and N in a C header
uv run python -m kursal FILE.kurs --emit-kurs             # readable KURS
```

From source, the stages are called as a library:

```python
from kursal.resolve import resolve
from kursal.sigs import signatures
from kursal.lower import lower
from kursal.check import check_program
from kursal.cgen import emit_c

resolver = resolve("path/to/package")
sigs = signatures(resolver)
program = lower(resolver, sigs)
c = emit_c(program, check_program(program), sigs.name(resolver.packages[0].entry_decl))
```

## Tests

```bash
uv run python tools/test.py                  # every tests/test_*.py, up to four workers
uv run python tools/test.py -j 8             # choose the worker count
uv run python tools/test.py tests.test_lower # one module (class and method names also work)
uv run python tools/test.py -j 1 -v          # serial, full unittest output
uv run python tools/test.py --timeout 7200   # allow each module two hours (the default is one)
uv run mypy                                  # static types
```

Each test module runs in a process of its own, and fails if it runs longer than the timeout.
`tests/test_examples.py` builds and runs the packages of [`examples/`](../examples/) and of
[`tests/fixtures/`](tests/fixtures/), packages that each test one feature or one past bug.
`tests/test_editors.py` needs the `tree-sitter` CLI, and `test_libuv_echo_builds` libuv's headers;
each is skipped without them.

End-to-end tests build C with the command of `kursal/cc.py` (`$KURSAL_CC`, else `clang`, with
`-O3 -w -fno-builtin -fno-math-errno -fstack-clash-protection`), the one `tools/build.py` and the self-hosted compiler use, and run it; each
test program's exit code is a checksum of its behavior. The C's requirements of its C compiler and
target are in [`compiler/README.md`](../compiler/README.md), "The C compiler".

## Fuzzing

`tools/fuzz` generates and mutates programs and runs each through both compilers, looking for, in
order: a program the front end accepts whose lowered KURS the checker rejects (the front end must
reject it first, with a message about the source); a crash, trap or timeout of either compiler; the
two compilers disagreeing on a verdict, a message, the KURS or the C; and C that does not compile,
or that behaves differently at `-O3` and at `-O0` under `-fsanitize=undefined,address`.

```bash
uv run python -m tools.fuzz corpus --out CORPUS.json      # the packages the tests lower, to mutate
uv run python -m tools.fuzz run --seed 1 --minutes 25 --count 100000 --out OUT \
    --selfhost ../bin/kursal --execute --corpus CORPUS.json --minimize -j 8
uv run python -m tools.fuzz show --seed 1000003           # the program one seed makes
uv run python -m tools.fuzz one FILE.kur --prelude --selfhost ../bin/kursal   # one program's outcome
uv run python -m tools.fuzz minimize OUT/findings/<class>-<hash>/seedN --out MIN  # delta debugging
```

`gen.py` writes well-typed programs over a prelude of linear and `Copy` structs and enums, a branded
tag and its consumers and lenders, tracking which locals hold values, so that a linear value is
consumed once on every path, a place parameter is full at every return, branches end alike, a loop
body leaves the state it found and an early return consumes what is live; it also writes probes the
front end must reject, such as one call lending overlapping places. `mutate.py` drops, duplicates,
swaps and moves statements, inserts returns and traps, wraps statements in branches and loops, and
turns lends into moves and back, in generated programs, examples and the corpus. `reduce.py`
minimizes a finding by ddmin over statements, then words, keeping its bug class and normalized
message. A campaign is deterministic for its seed and count, and runs a snapshot of this compiler
and a copy of the self-hosted binary taken when it starts. Every compiler run has a timeout and a
memory limit; run a campaign as one job in a memory-capped scope, like the repository's other heavy
jobs.
