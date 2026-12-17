# The C runtime and its bindings

The `libc` package is the bottom of the hosted library: the C runtime in
this directory, and the Kursal declarations of it. It depends on `core`
alone. `std` depends on it and wraps it in safe types (`Buffer!`,
`std::io::Error!`, `File!`, `Command!`, `std::thread::spawn`); `std` does not
re-export it, so a program that wants a raw binding depends on `libc`
itself and writes `unsafe` at each call. Everything targets POSIX hosts, not
freestanding kernels.

| C file | Module | For |
|---|---|---|
| `io.c` | `libc::io` | `std::io`: descriptors read, written, opened and closed, the standard streams through C's `stdin`/`stdout`/`stderr`, an errno's description and kind |
| `fs.c` | `libc::fs` | `std::fs`: what a path names, directories, removing, renaming, canonicalizing, and freeing the strings C hands back |
| `env.c` | `libc::env` | `std::env`: a variable's value |
| `process.c` | `libc::process` | `std::process`: starting, waiting for, signalling and reading other programs; counting processors; ending this process |
| `start.c` | `libc::process` (the hash seed) | the C `main` of an executable: start-up and the report of an entry's error |
| `time.c` | `libc::time` | `std::time`: the monotonic clock and `sleep` |
| `thread.c` | `libc::thread` | `std::thread`: start and join a thread |
| `sync.c` | `libc::sync` | `std::sync`: a lock any thread may release, and conditions to wait on under it |

Each module declares once, as `extern "C"`, the functions of its area that
Kursal code calls, with only raw types: an errno is an `i32`, a path a
pointer and a length. `libc::thread` and `libc::sync` add the two raw Kursal
types, the linear handle `Thread!` and the Copy handles `Lock` and `Cond`. `libc.h` declares the whole C ABI by file;
`common.h`, which every C file includes first, sets the feature macros (64-bit
file offsets and times, `_FILE_OFFSET_BITS` and `_TIME_BITS`, on 32-bit hosts)
and holds the check of a path's bytes. Platform structure layouts (`DIR`,
`dirent`, `stat`, `timespec`, `pthread_t`, `pthread_mutex_t`, `pthread_cond_t`) never cross the boundary.

A `read`, `write`, `waitpid`, `poll` or `nanosleep` a signal interrupts is
made again (the C library's stdio, through which the standard streams go,
is not retried: an interrupted read of standard input is `EINTR`, and the
runtime installs no handler that could interrupt one); a `close` is not (`kur_libc_fs_close`): Linux has released the
descriptor by then, and a retry could close one another thread opened.
Descriptors are opened close-on-exec, and a failure is an errno (negative
where the result is otherwise a count or a descriptor).

Package discovery neither compiles nor links C sources: the build does.
`kursal build`, and the reference compiler's `tools/build.py` and tests,
compile every program with all of `io.c`, `fs.c`, `env.c`, `process.c`,
`start.c`, `time.c`, `thread.c` and `sync.c` and link it with `-lpthread`
(`kursal.cc.RUNTIME`, `compiler/main.kur`'s `linked`), as in
`cc generated.c lib/libc/*.c -lpthread -o tool`. glibc 2.34 and later fold
the threads library into libc, so a link without `-lpthread` may happen to
work there, but that is not portable. The C of `kursal c --entry` is for a
target that brings its own start-up code and C library, or none, and needs
none of these files unless the program calls into `libc`.

## Paths, names and strings

A path, a variable's name or an argument is passed as its bytes followed by
a NUL, with its length: the Kursal side copies any byte view into a buffer
with the NUL (`std::io::c_string`) and frees it when the call returns, and
the C side fails with EINVAL when the bytes hold a NUL of their own, which C
would read as the end. Strings C allocates (a canonical path, a variable's
value) are copied into `Buffer!` storage and released through
`kur_libc_fs_release`; libc allocations never reach the buffer allocator.

## `io.c`

`kur_libc_error_message` writes the C library's description of an errno
into a buffer through `strerror_r`, thread-safely (the GNU form under
glibc, the POSIX one elsewhere), and `kur_libc_error_kind` sorts an errno
into the kinds of `std::io::ErrorKind`, so that no host's errno numbers
are written in Kursal code.

`kur_libc_fs_size_hint` is what `Input!::read_to_end` sizes its buffer by,
for a file: a regular file's size, 0 for a pipe, device or socket, which
are read until they end, EISDIR for a directory.

The standard streams go through C's `FILE`s, whose buffers are the only
ones: `kur_libc_stream_write`, `_write_byte` and `_flush` write standard
output (1) or error (2), and `kur_libc_stdin_read_line` and `_read` read
standard input, so every `std::io::Input!` of it, and any C code reading
`stdin`, see its bytes in order. A stdio failure is its errno, EIO when the
C library set none, with the stream's sticky error cleared. A read of
standard input that fails after some bytes returns those bytes, and the next
read reports the failure, so no byte read is lost.
Each of those calls takes the stream's lock itself, for that call alone: no
lock is held between calls, so an `Output!` may move between threads.
`start.c` gives standard
output a static buffer, so printing allocates nothing, and leaves standard
error unbuffered; `std::io` flushes at the end of every print and `Output!`.

## `fs.c`

Directory handles are opaque. `kur_libc_fs_next_entry` returns an entry
borrowed until the next read or close of its handle, so `std::fs` reads its
name and classification before then. Classification uses the host's entry
type hint where available and otherwise follows symbolic links; a failed
fallback observation counts as not a directory. Build with
`KUR_LIBC_FS_NO_D_TYPE` to exercise the portable `fstatat` fallback.

These calls describe observations, not authenticated ownership or a stable
file-system snapshot. Code that uses them to enforce path containment must
still compare canonical paths on component boundaries, check physical
identities, and reject directory aliases and cycles. None of them prevents
concurrent file-system mutation (TOCTOU).

## `env.c`

`kur_libc_env_get` copies a variable's value (`strdup`, aborting when there
is no memory for the copy), or gives NULL when it is unset or the name holds
a NUL or an `=`, which no variable's name does. The library never changes the environment.

## `process.c`

`kur_libc_process_spawn` takes a command line of `count` NUL-terminated
arguments, the program first, builds the table `posix_spawnp` reads, and
starts the child with SIGPIPE's default action: its process id, or a
negative errno. `posix_spawnp` reports the errno of an `exec` that fails
(ENOENT for a program not on the `PATH`, EACCES for a file that is not
executable), and runs no code of this library in the child. A line whose
arguments are not exactly `count` is EINVAL. The child's environment is
this process's, or none, changed by the `std::process::Command!`'s
`env`/`env_remove` operations in order, in a table built for the call; its
working directory changes with `posix_spawn_file_actions_addchdir_np`
(glibc 2.29, musl 1.1.24, macOS 10.15, FreeBSD 13.1 and later). Build with
`KUR_LIBC_NO_ADDCHDIR` for a C library without it: a command given a
working directory then fails with ENOSYS rather than run elsewhere. Each
standard stream is inherited, `/dev/null`, a descriptor the child gets a
copy of, or a new pipe: pipes are made close-on-exec (`pipe2`), the
child's end reaches it by `dup2`, and this process's end is handed back.

`kur_libc_process_wait` waits for the child, or with `block` 0 only looks:
the exit status, 256 plus the signal's number, 512 while the child still
runs (for `try_wait`), or a negative errno. `kur_libc_process_kill` and
`_signal` send it SIGKILL or a signal by number, and
`kur_libc_process_poll` waits until one of two pipes can be read, so that
`Child!::wait_with_output` reads standard output and error as they come
and a child that fills one pipe never waits on this process reading the
other; given no pipe (both descriptors negative), it returns 0 at once.
`kur_libc_process_cpus` counts the processors of the process's affinity
mask (`sched_getaffinity`, where the C library has it), else those online.

`kur_libc_process_exit` is `std::process::exit`: C's `exit`, which runs the
`atexit` handlers and flushes C's streams, called once. C11 leaves a second
`exit` while the first runs undefined, and safe code can call
`std::process::exit` from two threads at once, so an atomic flag lets only
the first call through; any later call never returns (another thread waits
for the first to end the process). The C `main` of an executable ends through
it too, rather than returning, so the end of `main` is one more such call.

## `start.c`

`kur_libc_process_start` is called by no Kursal code: the C `main`
`kursal build` writes calls it before anything else. It opens `/dev/null`
on each of the descriptors 0, 1 and 2 the process started without (and
aborts if it cannot), so a `File!` never gets a standard stream's number
and `print`, `eprint` and `stdin` never reach a file the program owns.
It ignores SIGPIPE, so a write to a closed pipe fails with EPIPE, which the
output functions return, instead of ending the process. The children
`kur_libc_process_spawn` starts get the default action back
(`posix_spawnattr_setsigdefault`), since an ignored signal stays ignored
across `exec`. It also sets SIGCHLD to its default action, which reaps
nothing: a parent that left it ignored (or set `SA_NOCLDWAIT`) would have
the kernel reap this process's children by itself, and a `Child!`'s pid
could name another process by the time it is waited for or signalled.
It draws the process's hash seed, 16 bytes from `getentropy`, and aborts
when the operating system has none to give; `kur_libc_process_hash_seed`
reads it, a word at a time, for `std::process::hash_seed`, and aborts,
saying why, when the seed was never drawn. Nothing changes the seed after
start-up, so threads read it without a lock. A program whose C `main` is
not the one `kursal build` writes (`kursal c --entry`, linked with the
runtime) calls `kur_libc_process_start` before any Kursal code.

`kur_libc_process_report_error` is called by no Kursal code either: the C
`main` the compiler writes for an entry returning `Result[(), std::io::Error!]`
calls it with an `Err`'s errno, and it writes `error: DESCRIPTION (error
ERRNO)` to stderr, the description `strerror`'s.

## `time.c`

`kur_libc_time_monotonic` reads `CLOCK_MONOTONIC`, so that no clock's
number is written in Kursal code, and aborts where the host has none;
`kur_libc_time_sleep` sleeps on for what is left when a signal interrupts it.

## `thread.c` and `libc::thread`

A thin wrapper over `pthread_create`/`pthread_join`. `Thread!` is
restricted and linear: each spawned thread is joined exactly once, as a
`std::fs::Directory!` is closed once. `join` consumes the handle even when
`pthread_join` fails. There is no detach: a thread's result reaches a
`join` unless the program parks its `Thread!`, which counts as divergence
(`std/CONTRACTS.md`, section 0.4). A failure is the errno.

`spawn` is `unsafe fn`. Its `arg: *u8` becomes reachable from two
independently scheduled call stacks as soon as the new thread starts, with
no ordering between them, and nothing here tracks which stack may touch it
when. Calling `spawn` is the unproven step, not any single operation inside
it. `std::thread` builds the safe, closure-based `spawn` on top of it.

`entry: unsafe fn(*u8) -> *u8` is a function reference, passed across
the `extern "C"` boundary as a C function pointer with no cast. It is
typed `unsafe` because an entry that reads its `*u8` has an obligation
about it; `spawn`'s caller vouches that `entry(arg)` meets it
(`std/CONTRACTS.md`, section 2.5). `join` is `unsafe` because it returns
the raw `*u8` that `entry` produced, with no static knowledge of what it
points to.

## `sync.c` and `libc::sync`

A binary lock any thread may release: `std::sync::Held!`, the proof of
holding a `std::sync::Mutex`, is a value that may move to another thread.
On Linux the lock is one futex word, free, held, or held with sleepers,
and a futex has no owner. Taking it is one atomic exchange when it is free;
a thread that finds it held sleeps on the word at once, without spinning,
and a release makes a system call only when someone may be asleep. Elsewhere a
pthread mutex must be unlocked by the thread that locked it, so the lock is
a `held` flag the pthread mutex guards, each call holding the mutex for its
own length, on its own thread, and a condition variable wakes the threads
waiting for the flag to clear. Either way, taking the lock orders what a
thread wrote before releasing it before whatever the next taker reads.

`Lock` is a Copy handle, and every operation on it but `new` is `unsafe`:
nothing here tracks whether the lock is held, by whom, or freed. A failure
is the errno; `try_acquire` returns whether it took the lock.

A `Cond` is a condition threads wait on under a lock, in its own
allocation, since a condition is shared by its address and a copy is not
the same condition. On Linux it counts its waiters and the signals sent
them but not yet taken, and its waiters sleep on a futex word that every
notify sending a signal advances: a waiter counts itself and reads the word
before freeing the lock and sleeps only while it is unchanged, so a notify
that follows a change made under the lock either finds the waiter asleep or
keeps it from sleeping. A notify with no waiter left unsignalled makes no
system call. Elsewhere it is a
`pthread_cond_t`, and `wait` frees the lock and sleeps in one step under
the lock's pthread mutex, which every wait on the condition uses. Once
woken, a waiter takes the lock again. `notify` takes no lock. `Cond` is a
Copy handle too, every operation on it but `new_cond` `unsafe`.
