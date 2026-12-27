# Library contract inventory

This document classifies the functions of the `core`, `alloc`, `std`,
`libc` and `toml` packages by signature shape, and records the
caller obligation of every function whose signature exposes a raw pointer.
Items are named by module path within their home package
(`core::raw::raw_get`, `alloc::buffer::Buffer!::commit`,
`libc::thread::spawn`); `std` re-exports the `core` and `alloc` modules
under `std::` paths, but not `libc`'s. `toml` declares no raw pointer, no `unsafe fn` and no
`extern "C"` function: all of it is class C.

A signature classification is not a proof of its implementation.
Restricted constructors, unsafe bodies, FFI contracts and target behavior
remain part of the trusted boundary.

## 0. How the classification works

### 0.1 The classes

Each function is classified by **signature alone**:

- **class A**: some parameter's type mentions a `Brand` **and** the return
  type mentions a capability (`core::cap::Tag!`/`Exclusive!`/`Split!`, or
  `core::mem::FieldSplit!`/`Link!`);
- **class B**: not class A, and a raw pointer type (`*T`, or the builtin
  `core::ptr::NonNull[T]`) occurs anywhere in a parameter type or the return type;
- **class C**: neither.

Classification is **never by name, nor by who can call.** A function of a
module its package exports can be named by every package that depends on
it; one of a module the package does not export
(`alloc::collections::hashmap_impl::fill`), or a method of an impl that is
not exposed, only inside its package or module. Either way its callers there
must meet its obligations, so it is listed here: hiding a function narrows
who must, and removes no obligation.

### 0.2 Named types are not unfolded

The walk descends through the structure of a *written* type term: a
pointer's or `NonNull`'s inner type, tuple elements, an array's element type,
a named type's type **arguments**, an `exists` body, a `foreach` mapping
body, and the parameter and return types of a function type. It **never
opens a named type's declaration** to walk its fields. For `foreach`, the
source only selects the shape, so it is not traversed; an explicit pointer
in the mapping body is counted. Structural region split/merge over `*T` is
therefore not a raw-pointer API merely because its shape is selected
through indirection.

So `Write[Buffer!]::write_static(self: Buffer!, bytes: Str['static])` is
class C even though its body reads through the slice's pointer, while
`std::sys::write_all(fd: i32, ptr: *u8, len: usize)` is class B: the same
pointer, spelled bare. Unfolding would put nearly every function that takes
or returns a `Slice`, `Str`, `Ref`, `Buffer!`, `Vec!`, `Arena!`, `HashMap!`
or `ArenaVec` into class B and make the class useless as a signal. The
walk under-reports in one predictable direction: **a pointer that reaches a
caller inside a checked structure is the structure's obligation, not the
function's.** Where that structure's invariant is at issue, the remedy is
making the type restricted (section 4), not this list.

### 0.3 Lowered closures

Lowering produces one function per closure literal. These are classified
like any other function, not filtered out. A closure has no declaration
site on which to write `unsafe fn`, so a closure in class B would need a
written ruling (section 2.0b).

### 0.4 What linearity promises, and parking

The checker makes every linear value be consumed exactly once on every path
of a function. Storing a value counts as consuming it, through a `Ref`,
into a lock or a collection, or through a raw pointer, as a call that takes
it does. So linearity promises that nothing is used twice and nothing is
dropped where the code stands, not that every resource is eventually ended.

A linear value stored where nothing reaches it again is **parked**: what it
holds is never released. A value stored in a block comes back to a frame
when whatever owns the block is ended, and an obligation, such as an
`Allocation!` (the duty to free a block), is ended only with what it is owed
for, and only by a frame that holds it. So a value can be parked only in a
block that is itself never freed, and following "stored in a block" from
block to block, on finitely many blocks, comes back around: a cycle. Its
types close the same way, and every such cycle passes through an
obligation, since no fused owner lets itself be written into its own
storage (section 0.5). An `Allocation!` in its own block, a
`core::sync::Guarded!` in its own lock's cell, a `BoundVec!` among its own
elements, or the same through other types (`Leak!`'s block owning a `W!`
block that holds the obligation for `Leak!`'s): the ownership-cycle check
rejects each as a type (section 0.5).

So **in a program that ends normally, every block has ended, and every
linear value it held has been consumed**: each block's owner or obligation
is back in a frame, which consumes it, and a value stored in a block comes
back to a frame when the block ends. One that parks a value never returns
from the frame that held it last, as with `trap`, `exit` and a loop that
never ends. This is a claim about how a program that ends normally ends,
not that it ends: a program that parks nothing can still diverge. It holds
on five conditions:

1. every library type that owns or owes a value behind a pointer carries
   the marker for it (section 0.5), since the check does not look through a
   pointer;
2. no fused owner gives out write access to its storage and itself by value
   together (section 0.5);
3. no safe function hands out a capability to write a `'static` domain,
   which would be memory that outlives every frame (`static_brand` is
   `unsafe`);
4. a value handed to the host (an `extern` that takes an owner) is outside
   it, as is one an `unsafe` store puts behind a pointer without a type that
   carries its marker;
5. it holds per thread: a thread can return while a value of its own sits in
   memory another thread holds.

A program can still give up a domain's root (`Dispose` of a `Tag!['k, 'k]`
is safe). That is a leak of the root, not a stored value: the obligation
for its block is then unendable, so the frame holding it can only diverge.

Parking is a leak, never an early release: nothing a parked value owns is
freed, and nothing is reached without the capability it needs. Every
guarantee in this document that a value "comes back", "reaches a `join`" or
"is disposed" holds unless the program diverges.

### 0.5 Markers: what a type owns and what it owes

`core::marker` has two zero-size, `Copy` types that tell the
ownership-cycle check what a value does with a `T` held elsewhere:
`Ownership[T]` (it owns one) and `Obligation[T]` (it is an obligation for
one, ended with it). The check follows components, package bodies and the
`T` of either marker, never a pointer, and rejects a type that reaches
itself through an `Obligation`; one that reaches itself through `Ownership`
alone is a tree. A type that owns or owes a value behind a pointer must
carry the marker for it: one left out is a cycle the check cannot see.
std's holders:

| Type | Module | Marker |
|---|---|---|
| `BoxIn![T,'a]` | `alloc::owned` | `Ownership[T]`: the `T` in its block, so a `T` may hold one |
| `BoundBox![T,'a,'k]` | `alloc::owned` | `Obligation[T]`: the box, owed back with the root of the brand its value is bound under |
| `Allocation![T,'r]` | `alloc::owned` | `Obligation[T]`: the block to free |
| `Array![T]` | `core::array` | `Ownership[T]`: the initialized elements |
| `VecIn![T,'a]` | `alloc::collections::vec_impl` | `Ownership[T]`: the initialized elements of its block, so a `T` may hold one |
| `BoundVec![T,'a,'k]` | `alloc::collections::vec_impl` | `Obligation[T]`: the vector, owed back with the root of the brand its elements are bound under |
| `HashMapIn![K,V,B,'a]` | `alloc::collections::hashmap_impl` | `Ownership[(K, V)]`: the entries in the full slots of its block, so a `V` may hold one |
| `BoundMap![K,V,B,'a,'k]` | `alloc::collections::hashmap_impl` | `Obligation[(K, V)]`: the map, owed back with the root of the brand its values are bound under |
| `DrainIn![K,V,'a]` | `alloc::collections::hashmap_impl` | `Ownership[(K, V)]`: the entries not yet taken from the table it holds |
| `Guarded![V, P, S, 'm]` | `core::sync` | `Obligation[V]`: the value in the lock, owed back; holds the owner `S` of the lock's memory |
| `Thread![Ret]` | `std::thread` | `Ownership[Ret]`: the result `join` hands back |

The arena's types (`Arena!`, `ArenaVec`, `ArenaMap`, `List`) hold only
`Copy` values, which owe nothing, and `Ref`, `Slice`, `Str`, `Mutex` and
`Condvar` own nothing: a `Mutex[V, P, 'm]` is a `Copy` handle, and the
value in its cell is owed back by the one `Guarded!`, which also holds the
owner of the lock's memory, as `Occupied![S, 'c]` holds a condition's. `Buffer!` and `Uninit!`
hold bytes; a linear value written into them by an `unsafe` store is
outside the check (condition 4 above) unless a type that carries its marker
wraps them, as `VecIn!` wraps its block.

A **fused owner** (`BoxIn!`, `Array!`, `VecIn!`, `HashMapIn!`, `DrainIn!`,
`Thread!`) carries `Ownership` where the parts it holds would carry
`Obligation`, and so may sit inside what it owns (a tree). That is sound
only while none of its operations gives out write access to its storage
together with the owner itself by value: each takes `@self`, lending
the storage only for the call, or consumes `self` and gives back parts that
carry their `Obligation` again (`VecIn!::bind`'s `BoundVec!`,
`BoxIn!::bind`'s `BoundBox!`). A function taking `self` and lending
`@T` of its storage at once would let the owner be written into its own
storage. Every value of a type that carries a marker is ended only by an
operation that accounts for what it owns or owes: none has a safe `Dispose`
or forget that drops it unread (the `Dispose` of `Vec!`, `HashMap!`
and `Drain!` disposes of every element first).

## 1. Class A: brand-to-authority constructors

A brand value is `Copy` and can be read from any `Ref` or `Slice`
that carries one. A function turning a brand value into a
capability for that brand would therefore make the authority copyable too.

**No safe library function does this.** The one that does is
`alloc::heap::Permit!::issue`, an `unsafe fn`, which makes the permit of a
memory source from the source's brand (below). The only ways to obtain an
`Exclusive!['k]` are to be handed one or to mint a fresh brand nobody else
has. Every minting entry point (`core::cap::Tag!::fresh`,
`alloc::owned::Allocation!::adopt` and `adopt_value`, `BoxIn!::bind`, `VecIn!::bind`, `HashMapIn!::bind`,
`Arena!::new`, `Buffer!::bind`, ...) mints its brand internally and returns
it **sealed** in an `exists`, so the brand is fresh per call and no caller
can name it in advance. Opening the package (`let exists 'k. ...`) names
it with a brand that is not already in scope, so the fresh brand never
reads as one the caller held. Forging a second capability for a live brand is not
caught but **unspellable**: no function accepts the brand that such a forgery
would need to pass.

The functions that take a `Brand` value and return a branded object
(`Ref::from_raw`, `Slice::from_raw_parts`, `Str::from_raw_parts_branded`)
return data, not a capability, and are all `unsafe fn` (section 2).

| Function | Caller must guarantee |
|---|---|
| `alloc::heap::Permit!::issue` | the caller is the source of `marker`'s brand, which implements `MemorySource` for it (section 3.3), and issues no permit it does not account for: a source that ends (a pool's `try_end`) has every permit retired first, since a permit lent after the end would allocate from memory that is gone. The heap issues one for the length of each `allocate` call, at `'static`, which never ends |

### 1.1 Reading a brand out of a capability

`alloc::arena::Arena!::new` stores the arena's brand as a value in its
`marker` field, because `Arena!::alloc` brands pointers the arena computes
itself. It gets the brand from the `Ref` that `Allocation!::adopt_value`
hands back (`base_ref.into_parts()`). Reading a brand *out* of a capability you were
just given is not a forgery; it is the direction that stays sound.
`Arena!::marker` returns it to containers that live in the arena's domain:
holding the arena is what entitles a caller to place objects there.

## 2. Class B: a raw pointer in the signature

Each entry is a genuine caller obligation, normally declared with
`unsafe fn`. The checker enforces it: a call to an `extern "C"` function or
to an `unsafe fn` (directly, or through a function value whose type is
`unsafe`) is rejected unless the call carries an `unsafe` marker, in an
`unsafe fn`'s body as anywhere else. A safe function value cannot be
bound to an `unsafe fn`. A reader of a signature sees the obligation, a
reviewer of a diff sees where it is discharged, and a program that ignores
it does not compile.

The obligation shared by every entry below, not repeated in each row: any
`*T` passed in must be non-null, correctly aligned for `T`, point at a live
allocation of at least the implied extent, and not be aliased by any live
`Ref`/`Slice`/capability whose invariant the call would break. Any `*T`
handed back must not outlive the structure it came from. No other thread
accesses the memory during an access through a raw pointer, unless every
overlapping access is a read or atomic (section 2.8): a race is undefined
behavior, as in C.

Memory is typed, as in C. An access through a `*T` must address an object
of type `T`, or a field of exact type `T` inside one: a `u64` is not read or
written through an `*f64`, an `*i64` or a pointer to a struct of the same
size. The C backend relies on it: it compiles with C's type-based alias
analysis (strict aliasing), so a mismatched access may read a stale value
or lose a write. Heap memory follows the same rule: once part of a block
holds a `T`, it is accessed as `T` or as bytes until the block is freed.

The one exception is bytes. A `*u8` or `*i8` may read or write any byte of
any live object, with no alignment, as a C character type may:

- A byte read of padding, of the unused part of an enum, of a vacant field
  or of memory never written yields some byte. It may be copied, but it
  means nothing.
- Bytes written into an object must form a valid value of its type before
  it is next read as that type, and, for a type that is not `Copy`, before
  its storage is retired or freed. No byte is written over a linear value
  the object still holds.
- Reading the bytes of an object that holds a linear value moves the value
  out. Those bytes must be written exactly once into a vacant object of the
  same type, which then holds the value: copied twice they duplicate it,
  and dropped they lose it. So a linear object's bytes cannot be inspected
  without moving it.
- No byte write builds a value of a type outside that type's exposure
  (section 4).
- The bytes of the static image are read, never written (section 2.2).

A further obligation applies to every `extern "C"` declaration, class B or
not; see section 2.0c. Another applies to every lend of a raw pointer's
target, whatever the signature; see section 2.0d.

### 2.0 Class-B functions ruled safe

Class B is a *candidate* set: membership asks "can this function discharge
its own obligation and export a safe signature?" The functions below answer
yes. A blanket "class B means `unsafe fn`" rule would get them wrong.

| Function | Why it is safe |
|---|---|
| `alloc::heap::Uninit!::into_raw` | Consumes the linear `Uninit!` and returns its address. `Uninit!` is restricted to `alloc::heap`, so the address has no safe way back to an owner; it grants no dereference, ownership or reconstruction authority. Only a heap block's (`UninitIn!['static]`): losing it leaks, and the heap owes no count of its blocks. A block of any other source must go back to it, since a source may count its blocks to end (a pool's `try_end`), so its address comes out only through the `unsafe` `into_parts_unchecked` (section 2.4). |
| `alloc::heap::Uninit!::into_parts` | `into_raw`, plus the block's `usize` extent, which is plain data. |
| `core::ptr::null`, `core::ptr::is_null` | `null` returns the null `*T`, for comparing pointers against (the allocator's results, a hash chain's end, an `ArenaVec`'s missing segment); `is_null` compares with it. Dereferencing the pointer is a separate unsafe operation, checked at that site. |
| `core::slice::Slice::into_parts` | Returns the `(ptr, len, marker)` a `Slice` was built from. Rebuilding a `Slice` needs the `unsafe fn from_raw_parts`, so it grants no new authority. |
| `core::mem::Ref::into_parts` | Returns the `(ptr, marker)` a `Ref` was built from; rebuilding one needs the `unsafe fn Ref::from_raw`, so a stale pointer cannot be re-wrapped under a live brand in safe code. |
| `core::str::Str::into_parts` | Returns the `(ptr, len)` a `Str` was built from, never its brand: text must not hand out a witness for its domain. Reading through the pointer needs `unsafe`, and rebuilding text needs the `unsafe fn Str::from_raw_parts`. |
| `core::cstr::CStr::as_ptr` | Returns the unchanged pointer of a `CStr`, which only unsafe adoption or `std::process::Args::get` can construct. A raw pointer alone grants no safe dereference or ownership. |
| `core::array::Array!::into_parts` | Consumes the restricted, linear `Array!` and returns its storage. Only for a `Copy` `T`, so the elements left there drop nothing; a linear `T` needs the `unsafe fn into_parts_unchecked`. The only way back is the `unsafe fn from_parts` (section 2.4). |
| `core::array::Array!::raw_parts` | Returns the base pointer and length of a lent array without ending it, for a bulk copy (`Write::write_raw`). Reading through the pointer needs `unsafe`, and only while the array is still lent. |
| `core::ptr::NonNull::new` | Checks its argument: a null pointer gives `None`, any other the unsafe cast `p as NonNull[T]`, whose one obligation (not null) the check has just discharged. |
| `core::ptr::NonNull::as_ptr` | `self as *T`, which the language makes safe: forgetting that a pointer is not null grants nothing. Using the pointer still requires `unsafe`, and turning it back into a `NonNull` goes through `new` or the `unsafe fn new_unchecked`. |

### 2.0b Members that cannot be declared

None. A lowered closure is always safe, since it has no site on which to
write `unsafe fn`. A closure that lands in class B needs a written ruling
here.

### 2.0c `extern "C"` and control flow

Every other obligation in this section concerns pointer provenance and
ownership. This one concerns **control flow** and applies to every
`extern "C"` declaration:

> **An `extern "C"` function must return normally to its caller.** It must
> not transfer control back into a frame the library is still executing by
> any other route: no `longjmp` into such a frame, no C++ exception
> propagating through one, no signal handler that resumes into it, no
> thread cancellation or `pthread_exit` unwinding through one. Terminating
> the process outright (`abort`, `_exit`) is permitted and relied on;
> resuming somewhere else is not.

Linear checking guarantees that every obligation live at a program point is
discharged on every path the checker can see, and the language has no
non-local control transfer of its own. A foreign frame that jumps back past
a library frame creates a path the checker never saw: every linear value
live in the abandoned frames is lost, along with whatever it was obliged to
free, unlock or restore.

**This is a stated rule, not a checked one.** Nothing in the compiler can
detect a violation, and an `unsafe` marker at the call site discharges the
call's pointer obligations, not this one. The obligation is on the foreign
code and can only be met by whoever chooses what to declare `extern "C"`,
or what a manifest names: `[package.heap]` and `[package.runtime]` choose
C functions that the generated C calls, and `link_flags` and `c_sources`
reach the C compiler, so every manifest of a build is trusted as `unsafe`
code is (`docs/packages.md`).
The library's own externs satisfy it. They are declared in `alloc` (the
allocator's) and in `libc` (the C runtime's), each once; `std` declares
none and calls `libc`'s:

- `alloc::heap`: `kur_heap_allocate`, `kur_heap_reallocate` and
  `kur_heap_free`, the build's heap (the three functions a package's
  `[package.heap]` names, which must keep `malloc`'s, `realloc`'s and
  `free`'s contracts, thread safety included: any thread may allocate or
  free, and free a block another thread allocated; `libc` names those
  three; all below `libc`, so that a freestanding program needs only
  these). Running out of memory traps (`core::process::trap`) and so goes
  through the runtime's `trap` hook, not a C function of `alloc`'s own;
- `libc::io` (`io.c`): `kur_libc_fs_read`, `_write`, `_open_read`,
  `_create`, `_close`, `_regular_size` and `_size_hint`, which retry a call
  a signal interrupts (but `close`) and report a failure as an errno
  (negative where the result is otherwise a count or a descriptor),
  `kur_libc_stream_write`, `_write_byte` and `_flush`, which write
  standard output or error through C's `FILE`s, `kur_libc_stdin_read_line`
  and `_read`, which read standard input through C's, and
  `kur_libc_error_message` (`strerror_r`) and
  `kur_libc_error_kind`, which describe an errno;
- `libc::fs` (`fs.c`): `kur_libc_fs_error`, `_release`, `_canonicalize`,
  `_stat`, `_remove`, `_rename`, `_mkdir`, `_open_directory`,
  `_next_entry`, `_entry_name`, `_entry_is_directory` and
  `_close_directory`; `libc::env` (`env.c`): `kur_libc_env_get`;
- `libc::process` (`process.c`): `kur_libc_process_spawn`, which makes the
  pipes, the environment and the file actions a command asks for and
  starts the child with `posix_spawnp` (no library code runs in the
  child), `_wait`, which waits for it, again when a signal interrupts the
  wait, `_kill` and `_signal` (`kill(2)`), `_poll`, which waits for one of
  two pipes to be readable, again after a signal (0 at once when given
  none), `_cpus`, which counts the processors of the affinity mask, and
  `kur_libc_process_exit` (declared `-> !`), C's `exit` behind an atomic
  flag that lets only the first call run it, a later one waiting for good
  (an executable's C `main` ends through it too, never by returning);
  and `start.c`'s `_hash_seed`, which reads the seed, drawing it once on
  the first read (and aborts if the operating system has no entropy);
- `libc::time` (`time.c`): `kur_libc_time_monotonic`, which reads the
  host's `CLOCK_MONOTONIC` (and aborts where it has none), and
  `kur_libc_time_sleep`, which sleeps on after a signal;
- `libc::thread` (`thread.c`): `kur_libc_thread_error`, `_create` and
  `_join`. A thread `_create` starts runs `entry` to its return; it is
  never cancelled and never calls `pthread_exit`;
- `libc::sync` (`sync.c`): `kur_libc_park_wait` and `kur_libc_park_wake`,
  a futex on Linux; elsewhere each holds the pthread mutex of the bucket its
  word hashes to only for its own length, `_wait` sleeping on the bucket's
  condition variable only while the word still holds `expected`.

`start.c`'s `kur_libc_process_start` is called by the
C `main` the compiler writes, as `libc`'s manifest names it
(`[package.runtime]`), not declared in Kursal; it returns normally or aborts.

Other threads keep running while `exit` runs: a parked `Thread!`'s thread,
or every thread when one calls `std::process::exit`. They touch only what
they own, which `exit` does not free; standard output's buffer is static.
The environment is read (`getenv`, `environ`) without a lock, and the
library never changes it; foreign code that calls `setenv` or `putenv`
while a Kursal thread reads it races, and owes not to.

An extern that can `longjmp`, throw, or resume from a handler into its
caller is not made safe by this library's vocabulary or by an `unsafe`
marker.

**What an extern hands back is checked like a cast's result.** C's bytes
become the result of an `extern "C"` function, with no Kursal code making
them, as an unsafe cast's bytes become its result. So the checker rejects such
a result that holds,
anywhere in its value (named types' fields included, not behind a pointer),
what only checked code makes: a package, a brand witness, a safe function
value, a transform, or `Never` (`extern_result_cannot_produce`; a result of
`!` itself declares a function that does not return, as
`kur_libc_process_exit` is declared). It also rejects one that holds an enum or a `NonNull`
(`extern_result_layout_chosen`): their layout is the compiler's choice, which
C cannot know, and a `NonNull` from C may be null. A zero-size result must be
`Copy` (`extern_zero_size_linear_result`): C returns no bytes for it, so a
zero-size linear one would be a resource made from nothing. An `unsafe fn` value may
come back, since calling it needs `unsafe`. Parameters are not restricted
this way: what Kursal hands C was made by checked code. A function type in an
extern's signature, anywhere, is an `unsafe fn` type: C neither makes nor
calls a safe function value. The parameters and result of such a type are
held to both rules, since C makes the arguments of a callback it is given and
takes what one it hands back returns. C takes and passes values and lends
nothing back, so neither an extern nor a function type in its signature takes
a place parameter (`extern f takes a place parameter; foreign code takes
values`, `extern_place_parameter`). The library's own externs return
integers, floats, raw pointers, `()` and `!`, and take one callback,
`unsafe fn(*u8) -> *u8`.

### 2.0d Lending a raw pointer's target

`f(unsafe @*p)` lends the memory behind a raw pointer `p: *T` to a place
parameter, as `core::mem::lend` does. The `unsafe` marker
discharges this obligation, which nothing checks:

> **`p` points at a live, initialized `T`, and from the call until it
> returns nothing reaches that memory except through the lent place:** no
> other copy of `p` or pointer derived from it, no `Ref`, `Slice` or
> capability over it, no other thread.

`f(unsafe &*p)` lends it shared, to a `&` place parameter, with this
obligation instead:

> **`p` points at a live, initialized `T`, and from the call until it
> returns nothing writes that memory:** no other pointer, capability or
> thread, and no other place the same call lends `@`. It may overlap
> another place the same call lends shared only where `T` is `Copy`, as
> two shared lends of one place may in safe code; a linear `T` lent shared
> is lent whole, so two shared raw lends of one linear value break it.

The callee treats the place as any other: lent `@`, it may move the
value out and must leave a `T` there when it returns; lent shared, it only
reads it. A compiler may rely on
either as it relies on the escape rule for a local place, for example to
mark the parameter `restrict` (`const` for a shared lend) or to keep reading
a value where it lies across a call (compiler/README.md, "Why `restrict` is sound where it is
written"). A program that breaks it has undefined behavior.

### 2.1 Frees, or authorizes freeing, an arbitrary pointer

All are `unsafe fn`. The obligation cannot be established from the
parameter types and nothing in the body can discharge it. Reaching any of
these with a pointer obtained from a live checked structure would be a
double free.

| Function | Caller must guarantee |
|---|---|
| `alloc::collections::hashmap_impl::rebuild`, `rebuild_into` | `old` is the map's table of `old_cap` slots, taken from it, and `new_cap` a power of two with room for its entries and an empty slot left (for `rebuild_into`, `fresh` a table of `new_cap` empty slots); every entry moves to the new table, and `old` comes back empty to its source (`rebuild` gives it back), so every pointer into it dies |
| `Chunk::free_chain_after_root_release` (private to `alloc::arena`) | `c` heads a chunk chain this arena built, **and** `Arena!::dispose` has already retired the root chunk's data buffer through `Allocation!::release`. Every header and every non-root data buffer is freed, so every arena pointer dies. Calling it without the prior `release` leaks the root buffer; calling it on a chain whose root was freed some other way double-frees it |
| `alloc::heap::HeapAllocator::adopt_raw` | `p` is a live block of the heap's with no other owner; it becomes a linear, freeable `Uninit!`. Records extent 0, since the size did not travel with the address |
| `alloc::heap::HeapAllocator::adopt_raw_sized` | `adopt_raw`'s obligation, **plus** `extent` is at most the size most recently requested for that block: a smaller one gives up the bytes past it, which nothing then reads or writes as part of the block, and a heap free takes no size. With `adopt_raw` and `UninitIn!::adopt`, the only ways into an `Uninit!` from a bare pointer |
| `alloc::heap::UninitIn!::adopt` | the source of the brand the result is used at handed out the block at `ptr`, with the extent `extent` (now, or before its owner was given up with `into_parts_unchecked`), and no other owner of it exists; for a heap block (`'static`) the extent may be smaller, as for `adopt_raw_sized`, which is how a heap box made from a larger block gives back only its `T`'s bytes. Every other source gets back the extent it handed out. The brand is the result's type, so the obligation includes naming the right source: an owner at another brand would be grown or released through a source that never handed the block out |
| `SpawnPayload::trampoline` (private to `std::thread`) | `raw` is the `SpawnPayload[Env, Ret]` box `std::thread::spawn` built for the same `Env` and `Ret`, owned by nothing else: it is read, freed, and its closure called once. Reached only through the pointer `spawn` hands `libc::thread::spawn` |
| `libc::thread::spawn` | `entry(arg)` is a call whose obligations hold on the new thread (`entry` is typed `unsafe fn(*u8) -> *u8` for that reason; section 2.5); `arg`'s pointee stays valid while the new thread may use it, and accesses to it from the two threads are safe to interleave. On failure (the errno) no thread ran and `entry` was not called |
| `libc::thread::Thread!::join` | the `*u8` it returns is whatever `entry` returned, with no static knowledge of what it points to; the caller treats it as `entry`'s own contract says. The handle is consumed whether `pthread_join` succeeds or not |

### 2.2 Writes through an arbitrary pointer

| Function | Caller must guarantee |
|---|---|
| `alloc::atomic::LoadOrder::load`, `StoreOrder::store`, `SwapOrder::swap`, `FetchOrder::fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `ExchangeOrder::compare_exchange` (and every instance) | `p` points to a live, aligned `T` that every thread reaches only through atomic accesses, as an `AtomicRef`'s `at` is (section 4.1); each reads it, and all but `load` write it, atomically at the ordering its instance names. Section 2.5 says why only `alloc`'s instances receive an `at` |
| `alloc::collections::hashmap_impl::fill` | `t` is a live table of the map, which nothing else touches during the call, and slot `i` is at most its mask and not full; the table owns the entry from then on |
| `core::digits::spell_u64`, `copy_bytes`, `fill_bytes` (for `core::fmt`) | the bytes they write are writable: `spell_u64`'s `base[end-k..end)` for the `k` digits of `n`, the others' `dst[at..at+n)`; `copy_bytes`'s `src[0..n)` is readable. The integer and float writers call them only on scratch in their own frame (`alloca`), sized for the most a number spells: for a float, a `core::dtoa::Decimal`, whose digits and point `write_decimal` checks against the ranges it sizes for (only `core::dtoa_impl` makes one, `exposed(package)`, and its functions take any numbers) |
| `Chunk::bump_chunk` (private to `alloc::arena`) | `cur` is the arena's live current chunk, and the alignment is a nonzero power of two; the reserved bytes and the returned chunk belong to that arena. The padding aligns the address itself, not the offset into the chunk |
| `alloc::arena::Arena!::reserve_aligned` | The alignment is a nonzero power of two. The returned bytes belong to this arena, must be initialized before reading or sharing them as a typed reference, and must not outlive the arena |
| `alloc::collections::arena_vec_impl::add_segment` | The header is the vec's current one (its segment table is written in place, so the returned header replaces it and an older copy is never used again) and belongs to the supplied arena. Its initial capacity, element size and alignment match the vec, and the alignment is a nonzero power of two. The new segment is uninitialized until its elements are written |
| `Chunk::new_chunk` (private to `alloc::arena`) | `next` is the arena's live current chunk, never the terminator: its capacity is read; the returned header is owned by the chain |
| `Chunk::new_header` (private to `alloc::arena`) | `next` is the arena's live current chunk or the terminator, and `data` is a live buffer of at least `cap` bytes. With a chunk for `next`, the returned header takes `data` over, and passing a `data` still owned elsewhere makes two owners of one block. With the terminator, the header is the root's, whose buffer the arena's `Allocation!` keeps (`Arena!::new`) and `free_chain_after_root_release` never frees |
| `alloc::bytes::copy_bytes` | `dest[0..count)` is writable, `src[0..count)` readable, and the two ranges do not overlap |
| `alloc::buffer::Buffer!::commit` | every byte being published (`p[len..len+n)`) has been written since the last reserve/grow. Publishing past `cap` traps |
| `alloc::buffer::Buffer!::from_initialized_allocation` | the consumed `Uninit!` records its capacity and the first `len` bytes are initialized. A `len` past the recorded capacity traps |
| `core::sort::sort_unstable_at`; in `core::sort_impl`, `quicksort`, `heapsort`, `small_sort_unstable`, `insertion_sort_unstable`, `sort9`, `sort13`, `swap_if_less`, `sift_down`, `partition`, `choose_pivot`, `median3`, `median3_rec`, `before_at`, `goes_left`, `swap_ptr` | `p` (and `a`, `b`, `x`, `pivot`) address initialized elements that nothing else touches during the call: `n` of them from `p` (at least 1 for `partition`, 8 for `choose_pivot`, 9 for `sort9`, 13 for `sort13`, `end` for `sift_down`), every index below that (`median3`'s and `median3_rec`'s runs, `swap_if_less`'s two distinct indices; `insertion_sort_unstable`'s `from` at least 1), and `quicksort`'s `floor`, when `bounded`, one more that orders before none of them. The elements are only moved and lent to `cmp`, so linear ones end each exactly once: `swap_ptr` leaves an element alone when its two addresses are one, and `partition` moves its gap's moved-out slot with `move_bytes`, never as a `T`; `VecIn!::sort_unstable_by` runs them on the vector's own elements |
| `core::sort::sort_stable_at`; in `core::sort_impl`, `quicksort_stable`, `partition_stable`, `choose_pivot_value`, `median3_stable`, `median3_rec_stable`, `small_sort_stable`, `sort4_stable`, `insert_stable`, `merge_sort`, `merge_pair`, `merge_halves`, `merge_forward`, `insertion_sort_stable`, `copy_range` | `p` (and `src`, `a`) address `n` initialized `Copy` elements and `scratch` (and `dst`, `b`) room for `n`, the two blocks do not overlap, and nothing else touches them during the call; the index arguments (`lo`, `mid`, `hi`, `from`, `to`, `a`, `b`, `c`, `i`) name elements inside both blocks, `merge_halves`'s, `merge_pair`'s and `merge_forward`'s `hi - lo` is at least 2 with `mid` its middle, `sort4_stable` has four elements, `insert_stable` room for one past `i`, and `choose_pivot_value` at least 8. However `cmp` answers, the merges and partitions read and write only inside those ranges, and each element is written once (a merge whose two ends disagree is made again from the front alone), so an order that is not one gives the elements in an unspecified order, never a lost or repeated one or a stray access. `VecIn!::sort_by_in`, on a scratch block of the source it is given, and `ArenaVec::sort_by` run them on a fresh scratch block |

Every write through a raw pointer also has this obligation: it never addresses the static
image, the bytes of a string constant (a `Str['static]` the compiler made). The C
backend emits them `static const`, so a write there is undefined and may fault. A load
through a pointer into it leaves it as it is: every data item's type is `Copy`, which both
checkers require of a KURS `data` declaration (`data_type_not_copy`).


### 2.3 Reads through an arbitrary pointer

| Function | Caller must guarantee |
|---|---|
| `core::raw::raw_get` | `base[0..len)` is a readable array of initialized elements; an out-of-range `i` returns `None` |
| `alloc::collections::hashmap_impl::find`, `free_slot` | `t` is a live table of the map with an empty slot, so the probe ends, which nothing writes during the call; `find` compares keys only in full slots. They only read, so lookups of one table may overlap (`key_matches`); the writes their results lead to (`fill`, `remove`) come from operations that hold the map to themselves |
| `core::raw::raw_byte_at` | the same; out of range returns `0u8`, deliberately, for scanners that treat NUL as matching nothing |
| `alloc::collections::group::load` | `p[0..8)` is readable |
| `alloc::collections::hashmap_impl::group_at` | `t` is a live table of the map and `start` a multiple of 8 at most its mask, so the group's 8 control bytes are inside it (its capacity is a power of two, at least 8) |
| `Str::read_bytes`, `Str::read_two` (private to `core::str`) | they run inside the closure a `Read` instance calls for each text's domain, so the capability is lent for the call and none of the domain's can be consumed meanwhile (a context lent shared is not enough: it may hold its token only while `read` runs); the arrays they lend `f` are shared views of bytes nothing writes, ended before they return |
| `alloc::buffer::head` | `n <= b.len`; the array is lent only shared and ended while `b` is still lent to the caller |
| `core::cstr::cstr_len` | the pointer addresses a NUL-terminated byte run; there is no length to bound the scan |
| `core::cstr::CStr::from_raw` | `ptr` names a NUL-terminated byte run that stays readable and unchanged for the rest of the process, as `argv` entries do: a `CStr` is `Copy` and carries no brand, so nothing ends its use earlier |
| `Directory!::is_dot` (private to `std::fs`) | `name` addresses a live NUL-terminated string (a directory entry's name, read before the next read or close of its directory) |
| `core::fmt::Write::write_raw` (and its instances) | `ptr[0..len)` is readable for the whole call and lies outside any storage the writer owns, which writing may reallocate (`Buffer!`'s growth on entry does); the writer reads the bytes before returning and keeps no pointer to them |
| `std::sys::write_all` | `ptr[0..len)` is readable, and `fd` is a descriptor the caller may write: standard output or error, or one a `File!` it holds owns. A number taken from anywhere else may name a descriptor a `File!` owns, or one closed and since reused, and the write would go around its owner. The one safe writer, `Output!`, names standard output or error itself (`stdout`, `stderr`, and `print` and `eprint` through them), or writes the descriptor of the `File!` it owns (`File!::output`) |

Every read through a raw pointer (`unsafe *p`, and the functions above) owes the same thing for
brands: a value of a type that holds a brand witness (`Brand['r]`, a `Tag!`, a
receipt, anything holding or capturing one), zero-size or not, may be read only from memory that a
value of that type was moved into and not since moved out of. The checker does not track this; a
read that conjures a witness some other way breaks the obligation, as a read of any type from
memory that does not hold one does. An unsafe cast never produces a witness: the checker rejects a
cast whose result holds one in its value. A zero-size type is never read or written through a
pointer at all: a raw load, store or `alloca` needs `Sized` of its type, checked where it is written
(compiler/README.md, "Zero-size types are erased"), so no read conjures a zero-size witness and no
write makes one vanish.

A read through a pointer never produces `Never`. No memory holds a value of `!`, nor of a type that
holds one in its value (a struct, tuple or array of length above 0 with a component that does, an enum
with a payload that does, named types' fields included; not what a pointer in it points at), so such a
read has undefined behavior. The checker rejects a read whose pointee is such a type
(`unsafe_read_cannot_produce_never`), and so a lend of such a pointer's target
(`f(unsafe @*p)`, section 2.0d), from which the callee could read one. It checks a generic read, `unsafe *p` with `p: *T`, at `T`
itself, so it cannot see a `T` instantiated with such a type (`rd[!](p)` for
`forall T. unsafe fn rd(p: *T) -> T { unsafe *p }`): there the obligation is the caller's, as it is
for every other type the memory must hold.

### 2.4 Produces, offsets, or wraps a raw pointer

Individually mild (several are only integer arithmetic), but together they
are how a pointer gets out of a checked structure, and so how the other
groups receive reachable arguments. The safe members are the rulings in
section 2.0. Some rows run the other way, taking a pointer *in* and wrapping it in
a checked type; their obligation is the same kind of thing.

| Function | Caller must guarantee |
|---|---|
| `core::slice::Slice::from_raw_parts` | `ptr[0..len)` is initialized and stays live, and is read or written only under a capability of `marker`'s brand (or through views whose own contracts allow it), until every capability of the brand is consumed; and `ptr` is not null, even when `len` is 0 or `T` is zero-size: `get_ref` makes a `Ref` of it, which is never null |
| `core::mem::Ref::from_raw` | `ptr` points at an aligned, initialized `T` inside the domain `marker` names, which stays live, and is read or written only under a capability of that domain, until every capability of it is consumed: so presenting the capability really authorizes the access, and `update`'s lend is exclusive (section 2.0d). Wrapping one pointer under two brands breaks it |
| `core::str::Str::from_raw_parts` | `ptr[0..len)` is initialized and stays readable while the domain of the context `&cx` reads has its capability; only that capability's holder changes the bytes, and only through a writable view of them. At `'static`, which `()` reads anywhere, the bytes stay readable and unchanged for the rest of the process. Literal-backed text uses the safe `Str::from_static` |
| `core::str::Str::from_raw_parts_branded` | as `from_raw_parts`, for a module whose own object holds the domain's brand (an arena's `marker`); `marker` must be a witness that object really holds, since text planted in another domain reads that domain's bytes. With the `'static` brand (string literals, `CStr::bytes`), the bytes stay readable and unchanged for the rest of the process |
| `alloc::buffer::BufferIn!::as_ptr` | the pointer is used only for the buffer's first `len` bytes, the initialized ones, and is invalidated by any later growth of the same buffer (which may reallocate) and by `dispose` or `dispose_in` |
| `alloc::buffer::BufferIn!::tail_ptr` | the caller writes at most `remaining_capacity()` bytes (`cap - len` at the time of the call) through it, which `reserve(n)` makes at least `n`; the bytes are uninitialized until written and committed, and the pointer is invalidated by any later growth of the buffer and by `dispose` or `dispose_in`. It is the block's own address (`UninitIn!::as_ptr`), valid for the whole extent, not `as_ptr`'s |
| `alloc::heap::UninitIn!::as_ptr` | the pointer is used only while the block lives, for at most its `extent` bytes, which may be uninitialized; growing or releasing the block ends it |
| `alloc::heap::UninitIn!::into_parts_unchecked` | the block is not lost: it goes back to its source (the source itself takes blocks apart this way in `release` and `try_grow`), or gets an owner again through `adopt` at the same brand and extent (a box holds the base meanwhile and adopts it back with `sizeof[T]()`, the size it asked its source for). Unlike `into_raw`, open to every source, so a source that counts its blocks keeps its count |
| `alloc::arena::Arena!::alloc_bytes` | the returned run is reserved but **uninitialized** and unaligned; it must not outlive the arena |
| `core::array::Array!::into_parts_unchecked` | every element left in the storage is accounted for (moved out through the pointer, or still tracked elsewhere), since a linear one would otherwise be dropped unseen; `into_parts` is the safe form, for a `Copy` `T` |
| `core::mem::alloca` | the returned `*T` is used only until the calling function returns, when its storage is freed; and a linear value written there is moved out (or otherwise accounted for) before then. The checker tracks values and places, not raw storage: a linear `T` left in an `alloca` slot at return is dropped unseen |
| `core::ptr::move_bytes` | nothing else touches either slot during the call, and one of two cases holds. `src` is `dst`: a slot of room for a `T`, initialized or vacant, left as it was. `src` is not `dst`: `src` holds an initialized `T` and `dst` is vacant room for one, not overlapping it; afterwards `dst` holds the `T` and `src` is vacant. The bytes move without a read as a `T`, so `partition`'s gap, vacant, moves onto itself without its old element read out again |
| `core::ptr::offset` | `count` elements of `T` past `base` stay inside the block `base` points into, or one past its end, and `count * sizeof[T]()` does not wrap; no bound is passed or checked. A pointer one past the end (`Str::skip`, `Slice::sub` at the end) is never read. The one address computation of the library: every module that steps through a block calls it |
| `alloc::collections::arena_vec_impl::element_address`, `place` | The initial capacity and width (or the type `T`) match the vec that owns the header. The index is below its capacity. Only indices below its length are guaranteed initialized |
| `alloc::collections::hashmap_impl::table`, `key_at`, `value_at` | `base` is a block of the size `layout` gives for `cap` and `i` at most `cap - 1`; the pointers are used only while the block is live, and a key or value is read only in a slot whose control byte says it is full |
| `Ref::split_part` (private to `core::mem`) | `field` is not null and addresses aligned, initialized storage of `Field` that stays live, and is reached only through the returned capability, until that capability's root and every token split from it are consumed: the returned `Exclusive!` and `Ref` are fresh authority over it, tied to no `Allocation!`, so nothing in the types keeps the storage alive. `Ref::split` meets it by holding the parent's `Exclusive!` inside the `FieldSplit!` until every part is back. It returns only the part's fresh brand, never a `Link!`; `Link!` is restricted to `core::mem` and built only by `Ref::split`, so a part over unrelated storage cannot be merged into a parent |
| `core::mem::lend` | `p` points at a live `T` that nothing else reads or writes while `f` runs. `Ref::update` discharges it with the brand's `Exclusive!`; `BoxIn!::update` with the box it holds |
| `core::array::Array!::from_parts` | `base` addresses `len` initialized `T`s that nothing else reads or writes while the array exists; or, for a shared view (`Str::view`, `Slice::view`, `Buffer!::view`), nothing writes them while it exists and it is only lent shared, then ended with `into_parts`; every later access is checked against `len` |
| `alloc::collections::vec_impl::VecIn!::slots` | the address is used only while the block lives and the vector is neither grown nor freed, for at most `cap` slots, reading only the first `len` |
| `alloc::collections::hashmap_impl::HashMapIn!::slots` | the table's pointers are used only while the map holds its block and its table is not built again (`insert_in`, `try_reserve_in`) |
| `alloc::collections::vec_impl::swap_at` | `p` addresses the vector's own initialized elements, which nothing else touches during the call, and `i` and `j` are distinct and below its length: equal ones would read one linear element out twice |
| `core::ptr::NonNull::new_unchecked` | `p` is not null: it is `unsafe (p as NonNull[T])`, after which the C compiler is told so. A null one is undefined behavior; at best it reads as the dataless variant of any enum in the niche layout that holds it (`Option[NonNull[T]]`, `Option[Ref[T,'k]]`, a `List` link; section 2.6) |

### 2.5 Hands a raw pointer to caller-supplied code

These take a function parameter that receives raw pointers the library
produces, so the obligation runs outward: the **callee** the caller
supplies is what must behave.

They are `unsafe fn` **on the function**, never `unsafe fn` on the
callback's type, and the difference matters:

- `unsafe fn visit(self, f: fn(*T) -> *E)` says "calling `visit` is
  unsafe": the caller writes `unsafe visit(f)` and thereby asserts the
  property `visit` cannot check.
- `fn visit(self, f: unsafe fn(*T) -> *E)` would say "the callback may do
  unsafe things": a safe `visit` that accepts an unsafe callback, callable
  with no marker anywhere. That is a different and, here, wrong statement.

| Function | Caller must guarantee |
|---|---|
| `alloc::collections::hashmap_impl::key_matches` | the pointer addresses a live key of type `K`, read where it is, which nothing writes during the call: the shared raw lend of section 2.0d. Other reads may overlap it: a bound map's view is read through every token split from its root, and an `Eq` instance may look up the same table from inside a comparison. For a `Copy` `K` any overlap is allowed. For a linear `K`, one `Eq` call is lent one stored key twice if such a nested lookup passes the key it is comparing back in as the probe. Section 2.0d allows that only where the type is `Copy`, so this case is open: nothing writes the key while either lend lives, but the rule that a linear value lent shared is lent whole does not hold for it |
| `alloc::collections::hashmap_impl::find`, `rebuild`, `rebuild_into` | the map's own table invariants; reached from the safe `get`/`insert_in`/`remove` |
| `libc::thread::spawn` | see section 2.1 |

`libc::thread::spawn` is the one function whose callback type is itself
`unsafe fn(*u8) -> *u8`, and the rule above still holds. The callback is
not something `spawn` lets the caller make unsafe; it is an existing
`unsafe fn` (in practice `std::thread`'s `SpawnPayload::trampoline`), whose own
obligation is about the `*u8` it is handed. A safe function value cannot be
bound to an `unsafe fn` parameter's type in reverse, and `spawn` is itself
`unsafe fn`: its caller writes `unsafe libc::thread::spawn(entry, arg)` and
thereby vouches that `entry(arg)` meets `entry`'s obligation on the new
thread. `std::thread::spawn` discharges it once, for the payload it
builds, and is safe.

`AtomicRef`'s safe methods (`load`, `store`, `swap`, the `fetch_` ones,
`compare_exchange`) hand its private `at` to whichever instance of the
ordering trait (`LoadOrder` and the others, section 2.2) the call resolves
to, so the obligation runs outward here too: each instance must reach `p`
only atomically. Only `alloc`'s own instances can receive it. An instance is
declared in the package of its trait or of the type its first argument
names, and that argument is the `T` of an `AtomicRef[T, 'k]`, which `new`
makes only for `Atomic[T]`: a primitive integer, `bool` or a raw pointer,
none of them a type another package declares. A looser placement rule, such
as letting a package add an instance for its own ordering type, would let a
safe call hand `at` to code nothing obliges; these traits would need sealing
first.

`HashMap!::get`/`insert`/`remove` are
class C: they dispatch through the `Hash[K, C, H]`/`Eq[K, Q, C]` traits instead of raw
function pointers, and they hand back every key and value they do not keep,
so a linear one is never lost.

### 2.6 `NonNull` and unsafe casts

`NonNull[T]` is a builtin type of the language, not a library struct:
a pointer like `*T` whose all-zero value is no value of the type. It is
Copy, as wide as `*T`, and compares with `==`/`!=`; it is not ordered and
has no fields. `core::ptr` exports it (`export builtin::NonNull;`) and
declares its methods (`new`, `new_unchecked`, `as_ptr`). The ways to make one are:

- `NonNull::new(p)`, which checks;
- an unsafe cast `unsafe (p as NonNull[T])` from a pointer or another
  `NonNull`, whose obligation is that `p` is not null (`new_unchecked`).
  The C written for the cast tells the C compiler that the result is not
  null (`if (p == 0) __builtin_unreachable();`), so it can fold the niche
  tests of the enums built from it; a null one is undefined behavior.

`n as *T` needs no `unsafe`. Nothing else casts to or from a `NonNull`:
not an integer, and not a struct, tuple or array that holds one, which
would make the same claim without saying so. A raw pointer is cast only to
or from a pointer, a `NonNull` or an integer, which C converts through
`uintptr_t` (`pointer_cast_pointer_or_integer`): not a `bool` or a float,
and not a struct, tuple or array, even one that holds only a pointer.

The niche of a `NonNull` lets the compiler represent an enum of a
dataless variant and a variant whose payload holds a `NonNull` as that
payload alone, the dataless variant written as the null (compiler/README.md,
"Enum layout"). So an enum's layout is the compiler's choice, and **no
unsafe cast takes or makes a value whose representation holds an enum or a
`NonNull`** (`unsafe_cast_layout_chosen`): reinterpreting an
`Option[NonNull[T]]` as a `*T` is rejected, not defined. Code that needs
the pointer matches the `Option`.

`as` between two number types is not a cast of this kind: it converts the
value (a float to an integer saturates, NaN to 0), is defined for every
value, and needs no `unsafe`. No unsafe cast takes a number to a number
(`unsafe_cast_between_numbers`). A float's bits are `f64::to_bits` and
`f64::from_bits` (and `f32`'s), class C: every bit pattern is a float and
every float a bit pattern. Inside, they cast a struct holding the float
alone to the integer of its width, or back.

### 2.7 What class B does not claim

Class B is an inventory of trusted obligations, not a deprecation list.
`unsafe fn` changes nothing about what is callable: it records who owes
what, and the checker requires each call to discharge it. It is not a
visibility mechanism.

### 2.8 Unsafe builtins

`core` exports operations the compiler builds in, each needing `unsafe`
where it is written. Their obligations, beside the shared one of section 2:

| Builtin | Caller must guarantee |
|---|---|
| `p.offset(n)` (and `core::ptr::offset(p, n)`, built on it) | the result stays inside the block `p` points into, or one past its end, and `n * sizeof[T]()` does not wrap: it is C's `p + n`, undefined past those bounds, where the integer arithmetic it replaces only made a wild address |
| `p.load_volatile()`, `p.store_volatile(v)` (`core::ptr::load_volatile`, `store_volatile`) | as a plain load or store through `p`; volatile only keeps the access in the program (for memory the program hands back, or a device), and orders nothing between threads |
| `p.atomic_load(o)`, `p.atomic_store(v, o)`, `p.atomic_swap(v, o)`, `p.compare_exchange(old, new, s, f)`, `p.fetch_add` / `fetch_sub` / `fetch_and` / `fetch_or` / `fetch_xor(v, o)` | `p` points at a live, initialized `T` aligned for an atomic access of its width, and every access to that location that may overlap another thread's is atomic. The orderings are C11's (`core::atomic::Ordering`), written literally; the compiler rejects an ordering the operation does not take |
| `fence(o)` (`core::atomic::fence`) | none beyond its meaning: C11's `atomic_thread_fence` |
| `static_brand()` (`core::cap::static_brand`) | what the witness brands lives and stays unchanged for the rest of the process: `Read[() -> 'static]` lets any code, on any thread, read `'static` data with no token |

## 3. Class C: safe as is

Everything else: `core::option`, `core::iter`, the list, vector, map and
arena facades, formatting and string functions, `core::hash`'s arithmetic
and traits, and the capability operations that consume or present
authority rather than manufacturing it (`Tag!::split`, discharging a `Split!`,
`Ref::copy`/`update`, `Allocation!::adopt_value` and discharging one,
`Allocation!::release` (for a `Copy` `T` only: it gives up the `T` in the
block), `Ref::split`, discharging a `FieldSplit!`, `Box!::new`/`update`).

`core::frame::FrameAllocator::with` is class C too, though it builds a
`Ref` into its own stack frame (`alloca`, `Ref::from_raw`), which goes when
it returns. It takes the root of the `Ref`'s domain, lends it to its
closure only `@`, so the closure has to give back the root itself with
every node split from it joined, and ends it before returning. No token
of the domain is left once the frame goes, so a `Ref` that got out can
never be read or written; the value moves out first and is returned.

Some class-C functions are still `unsafe fn` for an obligation that is not
about a pointer in the signature:

| Function | Caller must guarantee |
|---|---|
| `alloc::owned::Allocation!::adopt` | the block `u` owns holds an initialized `T`, aligned for `T`, in at least `sizeof[T]()` bytes: the `Ref` it returns reads and writes it as one, under the fresh `Exclusive!` beside it. A heap block is aligned for every type, so in practice the obligation is the size and the contents. `adopt_value` is the checked form: it traps on a block smaller than `sizeof[T]()` and writes the `T` itself. Its one caller in the library, `adopt_value`, writes the `T` into a block it has checked is large enough before adopting it; the containers bind without it (`BoxIn!`, `VecIn!`, `HashMapIn!` and `BufferIn!` mint their brand with `Tag!::fresh` and keep themselves in their receipts) |
| `alloc::owned::Allocation!::release_storage` | every `T` the block holds is accounted for: moved out, never written, or still tracked by the caller, which keeps the returned storage and its contents. The block is given up without reading it, so a linear `T` left in it unaccounted would be dropped. `release` is the safe form, for a `Copy` `T`, and the library's one caller |
| `std::io::File!::adopt` | the descriptor is live and open, with no other owner |
| `std::sys::read_into`, `read_to_end_from` | `fd` is a descriptor the caller may read: stdin, or one a `File!` it holds owns. Reading advances the descriptor's offset, which is that owner's state. The one safe reader, `Input!`, reads standard input, which it holds, or the descriptor of the `File!` it owns (`File!::input`); `std::process` reads a child's pipe through the `File!` that owns its end, one read at a time, so that `poll` tells when the next can be made |
| `Child!::pipe_end` (private to `std::process`) | `fd` is -1 or a descriptor nothing else owns, which the `File!` made of it closes: the parent's end of a pipe `kur_libc_process_spawn` made for the child |
| `core::park::Park::wait`, `wake` | for `wait`, `word` is a live, aligned `u32` that every thread changes atomically, for as long as the call runs. For `wake`, `word` is an address only, which need not be live: `RawLock::unlock` wakes after it frees the word, when another thread may have taken the lock and ended its memory, which `Park`'s instances allow for (section 3.3). `RawLock` and `RawCond` call them only on their own words, under their own obligations below. A park is a type with no values: its operations are the type's |
| `core::park::RawLock::place`, `RawCond::place` | `at` is aligned memory of the word's size (`u32`, `CondWords`) that nothing but the handles made from it reads or writes while any is used. `core::sync::Mutex::place` and `Condvar::place` place them at the memory their own callers give, under the obligations below |
| `core::park::RawLock::lock`, `try_lock` | the lock's word lives for the call. `core::sync::Mutex` calls them while a token of the lock's domain is shown, and its memory is handed back only for that domain's root |
| `core::park::RawLock::unlock` | the word lives until the release frees it (the wake after reads nothing through it), and the lock is held, by a taking no other unlock answers. Any thread may unlock it. `core::sync::Held!`'s `Discharge` instance and `Mutex::update` unlock it for the `Held!` they consume, which only a taking made |
| `core::park::RawCond::wait` | the condition's words and `lock`'s live for the call; the caller holds `lock`, by a taking no other unlock answers; and every wait on the condition that overlaps this one is with the same lock. `core::sync::Condvar::wait` calls it for the `Held![V, 'm]` it was given, whose lock's brand is the one the condition's type names, while a token of `'m` is shown and one of the condition's domain lent |
| `core::park::RawCond::notify` | the condition's words live for the call. A waiter between reading the epoch and sleeping misses the wake only if the epoch wraps all the way round meanwhile, 2^32 notifies, which `Condvar`'s docs state. `core::sync::Condvar::notify_one` and `notify_all` call it while a token of the condition's domain is shown, and `Occupied!` hands its memory back only for that domain's root |
| `core::cap::Shared!::place` | `at` is `cell_size[S]()` bytes aligned to `cell_align[S]()`, which nothing but the shares made from it reads or writes for as long as `owner` lives, and `owner` keeps them so: the last share hands it back for the memory to be reused. `std::sync::shared` places the cell in a heap block whose `Uninit!` is the owner |
| `core::sync::Mutex::place` | `at` is `Mutex::cell_size[V]()` bytes aligned to `Mutex::cell_align[V]()`, which nothing but the lock reads or writes for as long as `owner` is kept: the `Guarded!` keeps it, and hands it back only once the lock has ended (`release`) or disposes of it (`dispose`). `std::sync::mutex` places the lock in a heap block whose `Uninit!` is the owner |
| `core::sync::Condvar::place` | `at` is `Condvar::cell_size()` bytes aligned to `Condvar::cell_align()`, which nothing but the condition reads or writes for as long as `owner` is kept: the `Occupied!` keeps it, and hands it back only for the root of the condition's domain. `std::sync::condvar` places the condition in a heap block whose `Uninit!` is the owner |

**Class C means "no brand-to-authority conversion and no raw pointer in the
signature". It does not mean "verified correct".**

### 3.1 Allocation failure, growth arithmetic, bounds

**A trap where a request is not representable.**

- `alloc::heap::HeapAllocator::alloc`/`grow` trap (`core::process::trap`) when the heap's
  `allocate`/`reallocate` returns null, and so does everything built on them: the constructors
  (`Buffer!::new`, `Vec!::new`, `HashMap!::new`, `Box!::new`, the
  arenas, ...) and every operation that grows a container (`push`,
  `insert`, `Buffer!::reserve`, ...). These have no error channel: a
  `Result` from every growing operation would cascade into every caller.
  Recovery is offered where a program can plan for it, when a container is
  made and before it grows: `Storage::try_alloc`/`try_grow`,
  `Box!::try_new`, `Buffer!::try_with_capacity`, the `try_new` and
  `try_with_capacity` of `Vec!` and `HashMap!` (and the `_in` forms of `VecIn!` and `HashMapIn!`),
  and their `try_reserve` (and `Buffer!`'s) return the `AllocError`
  instead (`try_grow`, `Box!::try_new` and `try_reserve` with what they
  were given, as it was). A size that does not fit in a `usize` is the
  same error there. Room a `try_reserve` gave is used without allocating;
  a container still traps if it later fails to grow past it. Each
  trapping form is its `try_` form, trapping on the error.
- A trap (`core::process::trap`, running out of memory, a failed bounds or
  division check, an `unreachable` reached) in an executable `kursal build` makes writes what
  standard output holds, if no other thread holds its lock, then
  `trap in` and the function's path on stderr, from a fixed buffer, then
  stops the process with the trap instruction. No Kursal code runs and
  nothing allocates. `kursal c` output and programs whose packages supply
  no runtime trap with the instruction alone.
- Running out of stack stops the process, on the main thread and on every
  thread `std::thread::spawn` starts: a deep recursion faults on its
  stack's guard page. The C is compiled with `-fstack-clash-protection`
  (compiler/README.md, "The C compiler"), so a frame larger than a page
  touches each page as it is reserved and cannot step over the guard page
  into other memory. A C compiler without it breaks this, as does a
  package's `link_flags` that turns it off (`-fno-stack-clash-protection`):
  those flags follow the compiler's own.
- Growth sizing goes through `alloc::heap::checked_add`/`checked_mul`, which
  trap instead of wrapping. Both guard before computing: the addition
  checks `a > usize::MAX - b`, never a post-hoc test on a wrapped value.
  `usize` is pointer-sized, and `usize::MAX` (`!0usize`) is folded by the C
  compiler at the target's width, so the guards hold on 32-bit and 64-bit
  targets alike.
- `alloc::buffer::Buffer!::commit` traps when the new length would pass
  the capacity. Without the check, `bind` would hand out a `Slice` longer
  than the allocation, and the slice's own bounds check would admit
  out-of-bounds indices.

**Zero sizes.** A zero-size type (`()`, a brand, a capability, an empty
struct, an array of one of them) has size 0: `sizeof[T]()` is `0` and `alignof[T]()` is 1.
Memory never holds one on its own: a raw load, store or `alloca` at one, or
a lend of a raw pointer's target of one (`f(unsafe @*p)`), is rejected, `Copy` or not (compiler/README.md, "Zero-size types are erased"),
as are an unsafe cast from or to one and an extern parameter of one. So
every function that reads or writes an element through a pointer takes
`Sized` of it, `Sized[T]` for a type parameter (`where Sized[T]`): the
containers and allocation functions, `Box!`, `VecIn!`,
`HashMapIn!` (`Sized[K]` and `Sized[V]`), `Arena!::alloc`
and `alloc_slice`, `ref_in`, `ArenaVec`, `ArenaMap` and `ArenaSet`, and
the raw accessors in `core` (`Ref::update`, `replace`,
`copy` and `set`, `Array!::replace`, `set` and `get`,
`raw_get` and `lend`). An element
type holds bytes: `Vec![()]`, `Box![()]` and a map to `()` as a set
are not formed, while a value with zero-size parts beside bytes, as
`(Marker, u32)`, is. A caller discharges `Sized` where it calls: by the
type's shape, or by a premise of its own. The size arithmetic is still
defined at 0 for what asks for no bytes, as an empty buffer:

- `alloc::heap::Storage::try_alloc`/`try_grow` (and so
  `HeapAllocator::alloc`/`grow`) ask the heap for one byte where
  the size is 0, so a block is never null and `reallocate` never frees; the
  `Uninit!` records the requested 0;
- `checked_mul(n, 0usize)` is 0 without dividing by 0;
- `alloc::arena`'s `Chunk::bump_chunk` reserves no bytes for a 0-byte request and
  returns the current address, so such requests may share an address with
  each other and with the next allocation.

Identities taken from addresses (`Ref::address`, `ArenaVec::address`,
`ArenaMap::address`) are of headers that have bytes.

**`Option` where a request is merely out of range.** An index past the end
is an ordinary, recoverable condition:

- `core::slice::Slice::get_ref` returns `Option[Ref[T,'k]]`, checked
  against the slice's `len`. It takes no capability: it computes an
  address and reads nothing, like `sub`, and every read or write through
  the `Ref` presents the brand's capability (`Ref::copy` any `Tag!` of the domain,
  `update`/`set` the `Exclusive!`);
- `core::slice::Slice::sub` returns `Option[Slice[T,'k]]`, checked by
  subtraction (`start > len`, then `count > len - start`) so a `count` near
  `usize::MAX` cannot wrap into range;
- `alloc::collections::vec::VecIn!::get` returns `Option[T]` and
  `VecIn!::bind`'s slice covers the first `len` slots, checked against
  `len`, **not** `cap`: the slots in between are uninitialized;
- `core::array::Array![u8]::byte_or_zero` and `core::str::Str::byte_or_zero` return `0u8` out of range, matching
  `core::raw::raw_byte_at`.

**`trap` where a miss is a bug.** The accessors whose result has no room
for "none" (`Option::unwrap`, `Result::unwrap`, `Slice::at`, `Str::at`,
`Array!::at`, `ArenaVec::at`, `ArenaMap::at`, `Vec!::at`,
`HashMap!::at`) stop the program with the builtin `core::process::trap`.
Each has a `get` beside it that returns an `Option`.
It needs no operating system, so `core` can offer them; nothing after it
runs, so it breaks no invariant and is safe to call.

### 3.2 Open in class C

- **No initialization evidence.** `Buffer!::commit` publishes storage on
  the caller's word that it has been written. The obligation is declared and enforced at the call
  site (section 2.2), but it is an attestation, not evidence. A linear "filled"
  counter would prove that `n` writes happened, not that these `n` slots
  were the ones written. The remaining callers have the kernel write the
  bytes through a raw pointer (`std::sys::read_into`, behind every read of
  an `Input!` and of a child's pipe, and `Error!::message`, which the C
  library fills), where no per-slot operation exists to attach a witness to.
  Callers that only need a fully addressable scratch buffer use
  `Buffer!::new_zeroed`, which makes the claim true and carries no
  obligation.

### 3.3 Instance obligations

Unsafe code relies on what a trait's instances do only when the trait is
an `unsafe trait`. Under a safe trait it stays sound whatever an instance
does, as sorting under a comparison that is no order loses no element and
reads nothing out of bounds (`core::sort`, section 2.2). An instance of an unsafe
trait is written `unsafe instance`, and the compiler rejects one written
without it, and an `unsafe instance` of a safe trait. Writing one takes
on the trait's obligations, as calling an `unsafe fn` takes on the
function's. The marker is kept in KURS, where the checker requires it
again.

| Trait | Instance must guarantee |
|---|---|
| `alloc::heap::MemorySource` | an instance has one brand, the one its type determines, and hands out only blocks of it. `try_alloc`'s block has the extent `size` exactly, whatever room the source keeps behind it (rounding is the source's own, so a container that gives a block back can restate its size, as a box does), and is unused, apart from every other live block of the brand, aligned for any type, and stays at its address until it is released or grown. `try_grow`'s block has the extent `size` exactly and holds the bytes the old block held, as many as both sizes cover; its error arm hands back the old block itself, unchanged. `release` takes any live block of the brand. Every source of one brand takes every other's blocks, for growth and release alike: a brand names memory that one bookkeeping owns, not an instance, so two sources that share a type but not their memory mint different brands. `'static` is the build's heap (`[package.heap]`), the only source whose blocks free themselves (`Dispose[Uninit!]`); an instance claiming `'static` hands out and takes back the heap's own blocks. Containers rely on these, not on the context that lent the source: `Allocate` and `Release` are safe, since an `Allocate` instance only lends a source and a permit it holds, and a `Release` instance can only hand a block on or keep it, which loses nothing but memory |
| `core::park::Park` | `wake` reads and writes nothing through `word`, which may no longer be live when it is called; it may compare or hash the address, as a futex or a table of sleepers does (`libc::sync::Parker`'s does both). `wait` may return early or for no reason, which its callers allow for, so it owes nothing more |

## 4. Type transparency

A bare `struct`/`enum` declaration is restricted: only the declaring module
may construct or destructure it, at the surface and in the core IR alike.
`exposed` reveals the whole representation. There is no per-field privacy;
surface-only field privacy would not protect hand-written core IR or
another frontend.

An unsafe cast is not construction, and the checker does not restrict it by
exposure: `unsafe (x as T)` may make a value of a restricted `T` anywhere,
and `unsafe (t as X)` may take one apart into its representation. The cast's
obligation then includes every invariant of `T` that its module's own
constructors would establish (the rows of section 4.1): `unsafe (fd as
File!)` must name a descriptor nothing else owns, a `CStr` made from a
pointer must address a NUL-terminated string readable for the rest of the
process, an `Uninit!` must own the block it names. This is the obligation
the module's own unsafe constructors state (`File!::adopt`,
`CStr::from_raw`, `HeapAllocator::adopt_raw_sized`). A type that holds a
brand witness (a capability, a `Str`, a `Slice`, a `Ref`) is never made
this way: the checker rejects a cast whose result holds one (section 2.3). The
restriction protects what safe code can reach; an unsafe cast that breaks
the type's invariant has undefined behavior.

### 4.1 Restricted

Types whose hidden representation protects authority or bounds:

A restricted type's guard is its constructors' and methods' exposure as well
as its fields': a method of a bare `impl` block is named only in that block's
module, and of an `exposed(scope) impl` only inside `scope`, so a helper that
assumes an invariant the type's own module upholds (a length already checked,
a block not yet freed) is one no other module can call. The library's public
API is in `exposed impl` blocks; the bare blocks left are such helpers.

| Type | Module | Invariant |
|---|---|---|
| `UninitIn!['a]`, `Uninit!` | `alloc::heap` | owns a block of the source `'a` (`Uninit!` the heap's, `'static`); forging one is an arbitrary `free`, or an arbitrary release into a source |
| `Permit!['a]` | `alloc::heap` | the authority to get blocks from the source `'a`, issued by that source alone (`issue`, section 1); forging one lets any code allocate from a source, after it has stopped or ended |
| `HeapSource` | `alloc::heap` | the heap as a source, lent only by `HeapAllocator`'s `Allocate` instance, with a permit for the call |
| `BoxIn![T,'a]` | `alloc::owned` | sole owner of one `T` in a block of its source, of `sizeof[T]()` bytes, given back to that source; a forged one reads, writes and frees arbitrary memory |
| `BoundBox![T,'a,'k]` | `alloc::owned` | the box whose value `bind` lent under `'k`; a forged one would give a box back while a `Ref` of `'k` still reads its value |
| `Allocation![T,'r]` | `alloc::owned` | the right to free one block |
| `Link!['f,'r]` | `core::mem` | names both a split part's fresh brand and the parent brand it was split from, so a forged part cannot be merged into an unrelated parent |
| `FieldSplit![T,'r]` | `core::mem` | `Ref::split`'s receipt; holds the parent's `Exclusive!` while the parts are out, and hands it back only for every part, each as its own root |
| `Ref[T,'k]` | `core::mem` | pairs a pointer with a brand; only the `unsafe fn from_raw` rebuilds one from raw parts |
| `AtomicRef[T,'k]` | `alloc::atomic` | `at` addresses a `T` in the arena of `'k` that nothing reaches but atomic accesses: no `Ref` to it is handed out, and only `new` makes one. Its safe methods let any token of `'k` write there, so a forged one is an atomic write to any address by any token holder |
| `Tag!['r,'p]` | `core::cap` | authority over domain `'r` at node `'p` of its tree. The root, `Tag!['r,'r]` (`Exclusive!['r]`), is *the* writer for a brand, and what freeing demands back; only fresh-brand minting creates one. Every other node's brand is minted fresh by `split`, so it only reads |
| `Split!['r,'p,'a,'b]` | `core::cap` | the only route from two specific child nodes back to their parent, the root included |
| `Slice[T,'k]` | `core::slice` | pairs a pointer with an independent `len`; a forged `len` reads and writes past the allocation through the bounds-checked accessors |
| `Read[() -> 'static]` | `core::str` | `()` as the read capability for `'static` text; harmless to duplicate, since it grants no write, join or deallocation |
| `Str['k]` | `core::str` | text: bytes in domain `'k`, readable in safe code only through a context that may read the domain (`Read`: any `Tag!` of the domain, a context lending one), or as an `Array![u8]` it lends shared (`view`), and never written through: it hands out no `Ref`, so a literal's read-only bytes may stand in any domain; built only by `from_static`, `empty`, `Slice::as_str`, the unsafe constructors, or as a part of another `Str` (`sub`, `take`, `skip`, `slice`, the `trim_*` methods), which stays inside the bytes that `Str` describes |
| `CStr` | `core::cstr` | a live NUL-terminated string, built only by unsafe adoption or `Args::get`; so `len` and `bytes`, which read it as a `'static` view, are safe |
| `Array![T]` | `core::array` | storage with exactly `len` initialized elements |
| `VecIn![T,'a]` | `alloc::collections::vec_impl` | a block with a `len`/`cap` the module maintains; a forged one is indexed and freed through |
| `BoundVec![T,'a,'k]` | `alloc::collections::vec_impl` | the vector whose elements `bind` lent under `'k`; a forged one would give a vector back while a slice of `'k` still reads its block |
| `HashMapIn![K,V,B,'a]`, `Table[K,V]` | `alloc::collections::hashmap_impl` | the block matches `cap`, and its control bytes say which slots hold entries; a forged one indexes past the block or reads slots never written |
| `MapView[K,V,B,'k]`, `BoundMap![K,V,B,'a,'k]` | `alloc::collections::hashmap_impl` | the table of the map `bind` holds under `'k`; a forged view reads a table that is not held, a forged receipt gives a map back while a `Ref` of `'k` still reads its table |
| `DrainIn!` | `alloc::collections::hashmap_impl` | a map being taken apart; holds its table so nothing else touches the entries meanwhile |
| `ArenaVec[T,'k]`, `Header` | `alloc::collections::arena_vec_impl` | a header naming segments of the sizes `locate_segment` computes, with `len` within them; a forged one is read and written through |
| `ArenaMap[K,V,'k]`, `ArenaSet[K,'k]`, `MapState`, `Entry` | `alloc::collections::arena_map_impl` | slots that index live entries; a forged map probes out of range, which `trap` stops |
| `List[T,'k]`, `Cons[T,'k]`, `ListBuilder![T,'k]` | `alloc::collections::list` | a list is persistent: no code outside the module reaches a cell's `Ref`, so none can rewrite a cell a list holds (and make it cyclic). `ListBuilder!` writes only the cells of the list it is building, and is linear so that `finish` leaves no copy to link more cells onto the list it hands out |
| `Arena!['k]`, `Chunk` | `alloc::arena` | one long-lived brand tied to a chunk chain this module built. It holds only `Copy` values (`alloc`, `alloc_slice`, `ref_in` and `List::cons` require `Copy`), so freeing its chunks unread loses nothing linear |
| `BufferIn!['a]`, `Buffer!`, `BoundBuffer!['a,'k]` | `alloc::buffer` | `BufferIn!['a]` owns a block of the source `'a`, its first `len` bytes written; `Buffer!`'s, the heap's, `dispose` frees with no capability, and any other is released through its source (`dispose_in`). `BoundBuffer!` holds the buffer while its bytes are bound; with the matching `Exclusive!` it yields the buffer back as it was. A forged one would give a buffer back while a slice of `'k` still reads and writes its bytes |
| `FixedWriter!` | `alloc::fmt` | a buffer that never grows past `cap`; its contents are always a prefix of what was written |
| `HeapAllocator`, `Storage` | `alloc::heap` | zero-field receivers for the allocator's static methods; they own no memory |
| `AlignProbe[T]` | `core::repr` | never built; `alignof` takes only its size |
| `Witness!['k]` | `core::cap` | exposed to `core` alone (`exposed(package)`): evidence that a token of `'k` is lent (or, for `'static`, that `()` is), for the length of one call. It never exists as a value outside `core`: the two `Read` instances that make one (`Read[Tag!]`, `Read[()]`) build it, lend it shared to the closure their caller passed, and take it apart before they return, so other code meets it only as that closure's `&w`, a lend it cannot keep. Every other `Read` instance passes its closure on to one of them, lending a token it holds, and may hold that token only while it does: one keeping its token in a `std::sync::Mutex` takes it out for the call and puts it back. So the witness, not a lent context, is what shows a domain is readable: code reads the domain inside the closure, never after `read` returns. `core` modules read a domain's brand out of it (`Str::from_raw_parts`, `Str::from_static`). The two making instances are the whole obligation: a `core` function that returned a `Witness!`, stored one or took one by value would let it outlive its lend |
| `File!`, `Output!`, `Input!`, `Sink!`, `Source!` | `std::io` | `File!` owns one open descriptor; forging one closes an arbitrary descriptor. `descriptor` hands out its number, which no safe function takes. `Output!` writes to standard output or error, which it does not own, or to the `File!` it owns (`File!::output`); a forged one could point at any descriptor. `Input!` reads standard input, through the C library's `stdin`, or the `File!` it owns (`File!::input`); a forged one could point at any descriptor. Each names its stream or file through a private enum (`Sink!`, `Source!`), which no code outside builds. No `File!` owns a standard stream's number: the C `main` of an executable (`kursal build`) opens `/dev/null` on each of descriptors 0, 1 and 2 the process started without, before the program runs |
| `Args` | `std::process` | `argv` and `argc` as C's `main` received them: made only by its `FromArgs` instance, which the wrapper the compiler writes for an entry function taking one calls with them (its `argv` has `count` readable entries, each a NUL-terminated string live for the rest of the process) |
| `Command!` | `std::process` | a command line of `count` NUL-terminated arguments, which `process.c` splits into the table `posix_spawnp` reads, and `env_ops` environment changes in the form `process.c` parses; a forged one would hand `process.c` a mismatched count. Its streams are `Stdio!` values, whose `File` is a `File!` the command closes after `spawn` |
| `Child!` | `std::process` | a child this process started and has not waited for, so its process id names it and no other: `wait`, `kill` and `signal` reach it. That needs SIGCHLD at its default action, which start-up sets (`kur_libc_process_start`), since a parent may have left it ignored and the kernel would then reap children by itself. A forged one would `waitpid` or signal an arbitrary process, and reap a child another component owns. Its pipe ends are `File!`s |
| `Instant` | `std::time` | a monotonic clock reading; nothing outside makes one |
| `Directory!` | `std::fs` | owns one open `DIR *`; forging one hands `readdir`/`closedir` an arbitrary pointer |
| `Thread!` | `libc::thread` | owns one `pthread_t` handle that `join` frees; forging one joins and frees an arbitrary pointer |
| `Parker` | `libc::sync` | never made: the platform's `Park`, a type whose every operation is `unsafe` |
| `RawLock`, `RawCond`, `CondWords` | `core::park` | handles to a lock's or condition's words in memory their maker provides; every operation on one is `unsafe`, so a forged one grants nothing safe |
| `Mutex[V, P, 'm]`, `Held![V, P, 'm]`, `Guarded![V, P, S, 'm]`, `Cell[V]`, `Block[V]` | `core::sync` | a lock whose cell holds a `V` while no thread holds the lock, and whose domain `'m` is the lock's own: a token of `'m` shown proves the lock alive, a `Held![V, 'm]` that the caller holds it, and the one `Guarded![V, 'm]` that the value is still owed back. A forged `Held!` would release a lock another thread holds; a forged `Mutex` would name a lock and cell of another type; a forged `Guarded!` would hand back a lock's memory twice. All hold a brand, so no unsafe cast makes one (section 4) |
| `Condvar[P, 'm, 'c]`, `Occupied![S, 'c]` | `core::sync` | a condition on the lock of `'m`, alive while a token of its own domain `'c` is, and the one record that its memory is still in use: a forged `Condvar` would wait with another lock, which `RawCond::wait` forbids, or outlive its condition; a forged `Occupied!` would hand back its memory while threads still wait. Both hold brands, so no unsafe cast makes one (section 4) |
| `Thread![Ret]`, `SpawnPayload`, `ResultBox` | `std::thread` | a spawned thread whose `join` reads back a `ResultBox[Ret]`; a forged one would read any thread's result as a `Ret`. The boxes never leave the module |
| `Parser`, `FlagNode`, `KeyPath` | `toml::parser` | the parser's own state and its record of what a document has defined; nothing outside reads or makes them |

A survey that finds no outside construction sites is evidence, not proof,
that restricting a type costs nothing: it only sees the code it is run on.

### 4.2 Deliberately exposed

- **`alloc::arena::Domain!` and `alloc::arena::Opened!`.** An arena with
  its capability, and for `Domain!` the seed its maps hash under (any
  `Seed` is a valid one): building one needs the arena and the capability,
  and taking one apart gives back only what went in.
- **`core::frame::FrameAllocator`.** No fields: a receiver for `with`,
  which takes the domain's root from its caller rather than make one.
- **`std::io::Error!`.** An errno value, the one error type of `std::io`,
  `std::fs`, `std::process` and `std::thread` (`libc` reports the errno
  itself, an `i32`). Any number is a valid one, so building one grants
  nothing. It is linear only so that no failure is dropped unseen:
  disposing of one, or taking it apart, gives back nothing but the number.
- **Values that hold only what their builder already had:**
  the iterators `core::slice::SliceIter!`,
  `alloc::collections::list::ListIter!` and
  `alloc::collections::vec::VecIterIn!` (a view with the capability that
  reads it, or a collection),
  `std::process::Captured!` (an `Exit` and two `Buffer!`s), `core::cursor::Cursor` (a
  `Slice` and a position; every read is checked whatever the position),
  `std::fs::DirEntry!` (an owned name and a
  flag), `std::fs::Metadata`, `core::time::Duration`, `core::fmt::CountingWriter` and `alloc::fmt::Full`.
  Taking one apart gives back only parts the builder held.
- **`core::iter`'s `Range`, `Pair`, `Map`, `Filter`, `Zip`, `Enumerate`,
  `Take`, `Skip`, `TakeWhile` and `Chain`.** Plain adapter state over an
  inner iterator.
- **`toml::value::TomlValue`/`TomlDatetime`/`DatetimeKind`/`TomlError`.**
  The parser's results, to be matched on; their text, vecs and maps are
  read through the arena's capability like any other.
- **`core::option::Option`/`Result`, `core::cmp::Order`,
  `core::atomic::Ordering`, `alloc::heap::AllocError`,
  `std::process::Exit`, `Polled!` (a `Child!` or an `Exit`) and `Stdio!`
  (a `File!` or nothing), `std::io::ErrorKind`, `std::fs::FileKind`.** These exist to be matched on, and there is no per-variant privacy, so an enum
  meant to be matched on cannot be restricted. The general rule: **a type
  can be restricted when its outside users rely on methods rather than
  destructuring.**

## 5. Maintenance

Adding a function with a raw pointer in its signature means adding it here,
with its stated obligation, and either declaring it `unsafe fn` or giving a
written ruling in section 2.0. Membership is a fact about a signature; the contract
is the answer to the question membership asks. Keeping them separate is
what lets section 2.0's rulings exist without weakening the class.

An `unsafe fn`'s doc comment states its obligation in a sentence that
begins `Caller:`, the one wording the library uses, so a search for
`Caller:` finds every obligation.

Declaring an `unsafe trait` means adding it to section 3.3, and its
methods' doc comments state what an instance owes in a sentence that
begins `Instance:`, so a search for `Instance:` finds those.
