"""The standard library at run time: small programs that use it, built with the C runtime and run, each
checking its own results; and programs that misuse it, rejected."""

import errno
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from typing import IO, Callable, Optional

from kursal.cc import FLAGS, c_compiler, cc_command, linked
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.lower import lower
from kursal.resolve import LIB, resolve, runtime_of
from kursal.sexpr import KursError
from kursal.sigs import signatures
from tests.portable import ADDRESS_SPACE_LIMITS, HAS_DEV_FULL, LINKER_WRAPS

MANIFEST = '[package]\nname="t"\nkind="executable"\nentry="package::main"\nsource_root="."\n'
# Counters a program built with `counted=True` reads through its own externs: the calls of `malloc` and
# `realloc` and the bytes they were asked for, and the calls of `read`, made by the program's own C and
# the library's (the linker sends them through these wrappers), not by the C library internally.
COUNTERS = """
#include <stddef.h>
#include <stdint.h>
#include <sys/types.h>
void *__real_malloc(size_t size);
void *__real_realloc(void *block, size_t size);
ssize_t __real_read(int fd, void *buf, size_t count);
static uint64_t allocations, allocated, reads;
void *__wrap_malloc(size_t size) { allocations++; allocated += size; return __real_malloc(size); }
void *__wrap_realloc(void *block, size_t size) { allocations++; allocated += size; return __real_realloc(block, size); }
ssize_t __wrap_read(int fd, void *buf, size_t count) { reads++; return __real_read(fd, buf, count); }
uint64_t probe_allocations(void) { return allocations; }
uint64_t probe_allocated(void) { return allocated; }
uint64_t probe_reads(void) { return reads; }
"""
COUNTED_LINK = ("-Wl,--wrap=malloc,--wrap=realloc,--wrap=read",)


# Programs that read and write files and standard input through `Input!` and `Output!`, by name: each
# one's source, its standard input and what it prints, exiting 0. tests/test_compiler.py builds them with
# the self-hosted compiler too.
IO_PROGRAMS: dict[str, tuple[str, str, str]] = {
    "input over a file": ('''
    use std::buffer::Buffer!;
    use std::fmt::Write; use std::fmt::writers;
    use std::fs::write;
    use std::io::{Error!, File!, Input!, stdout};
    use std::option::{Option, Result};
    use std::process::trap;
    // How many bytes a read gave, or 9 for a failure.
    fn count(r: Result[usize, Error!]) -> usize {
        match r {
            Result::Ok(n) => n,
            Result::Err(e) => {
                e.dispose();
                9usize
            },
        }
    }
    fn shown(@out: Buffer!, line: Result[Option[Buffer!], Error!]) {
        out = match line {
            Result::Ok(found) => match found {
                Option::Some(text) => out.write_byte(b'[').put(text).write_byte(b']'),
                Option::None => out.put("end"),
            },
            Result::Err(e) => { let errno = e.errno; e.dispose(); out.put("error ").put(errno) },
        };
    }
    fn done(input: Input!) -> Buffer! {
        match input.finish() {
            Result::Ok(rest) => rest,
            Result::Err(e) => trap(),
        }
    }
    fn main() -> i32 {
        write(&(), "in.txt", Buffer!::new().put("first\\nsecond\\nthird line\\nrest of it")).ignore();
        var out = Buffer!::new();
        var input = match File!::open_read(&(), "in.txt") { Result::Ok(f) => f.input(), Result::Err(e) => trap(), };
        shown(@out, input.@read_line());
        var chunk = Buffer!::with_capacity(0usize);
        let some = count(input.@read(@chunk, 3usize));
        let none = count(input.@read(@chunk, 0usize));
        let exact = count(input.@read_exact(@chunk, 5usize));
        out = out.put(Buffer!::new().writef(f" {some} {none} {exact} ")).put(chunk).put(" ");
        shown(@out, input.@read_line());
        out = match input.read_to_end() {
            Result::Ok(text) => out.put(" (").put(text).put(") "),
            Result::Err(e) => { let errno = e.errno; e.dispose(); out.put(" error ").put(errno) },
        };
        var second = match File!::open_read(&(), "in.txt") { Result::Ok(f) => f.input(), Result::Err(e) => trap(), };
        shown(@out, second.@read_line());
        out = out.put(" ahead ").put(done(second)).put(" ");
        write(&(), "empty.txt", Buffer!::new()).ignore();
        var last = match File!::open_read(&(), "empty.txt") { Result::Ok(f) => f.input(), Result::Err(e) => trap(), };
        shown(@out, last.@read_line());
        var empty = Buffer!::with_capacity(0usize);
        let end = count(last.@read(@empty, 4usize));
        let short = count(last.@read_exact(@empty, 4usize));
        empty.dispose();
        var left = done(last);
        let n = left.&len();
        left.dispose();
        out = out.put(Buffer!::new().writef(f" {end} {short} {n}"));
        let failed = match File!::open_read(&(), ".") {
            Result::Err(e) => { e.dispose(); 0i32 },
            Result::Ok(dir) => {
                var dir = dir.input();
                var bytes = Buffer!::new().put("kept");
                let read = dir.@read(@bytes, 4usize);
                done(dir).dispose();
                out = out.put(" ").put(bytes);
                match read {
                    Result::Ok(n) => 0i32,
                    Result::Err(e) => { let errno = e.errno; e.dispose(); errno },
                }
            },
        };
        stdout().put(out.put(Buffer!::new().writef(f" {failed}"))).dispose().ignore();
        0
    }''', "", "[first] 3 0 5 second\nt [hird line] (rest of it) [first] ahead second\nthird line\nrest of it end 0 0 0 kept 21"),
    "output over a file": ('''
    use std::buffer::Buffer!;
    use std::fmt::Write; use std::fmt::writers;
    use std::fs::read;
    use std::io::{Error!, File!, Output!, stdout};
    use std::option::Result;
    use std::process::trap;
    fn large() -> Buffer! {
        var big = Buffer!::new();
        var i = 0usize;
        while i < 8192usize {
            big = big.write_byte(b'x');
            i = i + 1usize;
        }
        big
    }
    fn errno(r: Result[(), Error!]) -> i32 {
        match r {
            Result::Ok(nothing) => 0i32,
            Result::Err(e) => { let errno = e.errno; e.dispose(); errno },
        }
    }
    fn full() -> Output! {
        match File!::create(&(), "/dev/full") {
            Result::Ok(f) => f.output(),
            Result::Err(e) => trap(),
        }
    }
    fn main() -> i32 {
        let out = match File!::create(&(), "out.txt") { Result::Ok(f) => f.output(), Result::Err(e) => trap(), };
        let written = errno(out.put("one ").write(&(), "two ").put(Buffer!::new().writef(f"{3i32} ")).put(large()).put(" end").dispose());
        let back = match read(&(), "out.txt") {
            Result::Ok(text) => text,
            Result::Err(e) => trap(),
        };
        let small = errno(full().put("full").dispose());
        let big = errno(full().put(large()).put("after").dispose());
        stdout().put(back.put(Buffer!::new().writef(f" {written} {small} {big}"))).dispose().ignore();
        0
    }''', "", "one two 3 " + "x" * 8192 + " end 0 28 28"),
    "input over stdin": ('''
    use std::buffer::Buffer!;
    use std::fmt::Write; use std::fmt::writers;
    use std::io::{Error!, Input!, stdin, stdout};
    use std::process::trap;
    // How many bytes a read gave, or 9 for a failure.
    fn count(r: Result[usize, Error!]) -> usize {
        match r {
            Result::Ok(n) => n,
            Result::Err(e) => {
                e.dispose();
                9usize
            },
        }
    }
    use std::option::{Option, Result};
    fn shown(@out: Buffer!, line: Result[Option[Buffer!], Error!]) {
        out = match line {
            Result::Ok(found) => match found {
                Option::Some(text) => out.write_byte(b'[').put(text).write_byte(b']'),
                Option::None => out.put("end"),
            },
            Result::Err(e) => { let errno = e.errno; e.dispose(); out.put("error ").put(errno) },
        };
    }
    fn done(input: Input!) -> Buffer! {
        match input.finish() {
            Result::Ok(rest) => rest,
            Result::Err(e) => trap(),
        }
    }
    fn main() -> i32 {
        var out = Buffer!::new();
        var input = stdin();
        shown(@out, input.@read_line());
        shown(@out, input.@read_line());
        var chunk = Buffer!::new();
        let some = count(input.@read(@chunk, 1usize));
        let exact = count(input.@read_exact(@chunk, 2usize));
        out = out.put(Buffer!::new().writef(f" {some} {exact} ")).put(chunk);
        shown(@out, input.@read_line());
        out = out.put(" ahead ").put(done(input));
        var second = stdin();
        shown(@out, second.@read_line());
        done(second).dispose();
        let third = stdin();
        let none = match third.read_to_end() { Result::Ok(text) => { var text = text; let n = text.&len(); text.dispose(); n }, Result::Err(e) => { e.dispose(); 9usize } };
        var fourth = stdin();
        shown(@out, fourth.@read_line());
        done(fourth).dispose();
        stdout().put(out).dispose().ignore();
        if none == 4usize { 0 } else { 4 }
    }''', "a\n\nb\ncd\ne\nlast", "[a][] 1 2 b\nc[d] ahead [e]end"),
}


def siphash13(seed: tuple[int, int], data: bytes) -> int:
    """SipHash-1-3 under the key `seed` of the bytes `data`."""
    mask = (1 << 64) - 1

    def rotl(x: int, r: int) -> int:
        return ((x << r) | (x >> (64 - r))) & mask

    def sip_round(v: list[int]) -> None:
        v[0] = (v[0] + v[1]) & mask; v[1] = rotl(v[1], 13) ^ v[0]; v[0] = rotl(v[0], 32)
        v[2] = (v[2] + v[3]) & mask; v[3] = rotl(v[3], 16) ^ v[2]
        v[0] = (v[0] + v[3]) & mask; v[3] = rotl(v[3], 21) ^ v[0]
        v[2] = (v[2] + v[1]) & mask; v[1] = rotl(v[1], 17) ^ v[2]; v[2] = rotl(v[2], 32)

    k0, k1 = seed
    v = [k0 ^ 0x736f6d6570736575, k1 ^ 0x646f72616e646f6d, k0 ^ 0x6c7967656e657261, k1 ^ 0x7465646279746573]
    whole = len(data) - len(data) % 8
    blocks = [int.from_bytes(data[i:i + 8], "little") for i in range(0, whole, 8)]
    last = int.from_bytes(data[whole:], "little") | ((len(data) % 256) << 56)
    for m in [*blocks, last]:
        v[3] ^= m
        sip_round(v)
        v[0] ^= m
    v[2] ^= 0xff
    for _ in range(3):
        sip_round(v)
    return v[0] ^ v[1] ^ v[2] ^ v[3]


def package(directory: Path, source: str, deps: tuple[str, ...]) -> None:
    manifest = MANIFEST + "".join(f'[dependencies.{d}]\npath="{LIB / d}"\n' for d in deps)
    (directory / "kur.toml").write_text(manifest)
    (directory / "lib.kur").write_text(source)


def lowered(directory: Path):
    sys.setrecursionlimit(20000)
    resolver = resolve(directory)
    sigs = signatures(resolver)
    program = lower(resolver, sigs)
    return resolver, sigs, program


def final(premises: str) -> str:
    """`Final[T]`, with an instance of `ExitStatus` under `premises` that exits 7."""
    return ("use std::process::ExitStatus;\nforall T. exposed struct Final { value: T }\n"
            f"forall T where {premises}.\ninstance ExitStatus[Final[T]] {{\n    fn exit_status(result: Final[T]) -> i32 {{ 7i32 }}\n}}\n")


class StdRuntimeTests(unittest.TestCase):
    def run_program(self, source: str, deps: tuple[str, ...] = ("std",), stdin: str = "",
                    args: tuple[str, ...] = (), preexec: Optional[Callable[[], None]] = None,
                    stdout: Optional[IO[str]] = None, stdin_fd: Optional[int] = None, counted: bool = False,
                    runner: tuple[str, ...] = ()) -> subprocess.CompletedProcess[str]:
        """Builds `source` as a package with `deps` and runs it, after the command `runner` if any; the
        completed process. With `counted`, the program is linked with COUNTERS."""
        with tempfile.TemporaryDirectory(prefix="kursal-std-") as base:
            directory = Path(base)
            package(directory, source, deps)
            resolver, sigs, program = lowered(directory)
            c_file = directory / "main.c"
            c_file.write_text(emit_c(program, check_program(program), program.entry,
                                     runtime_of(resolver.packages)))
            executable = directory / "main"
            c_sources, flags = linked(resolver.packages)
            sources, link = [str(c_file), *c_sources], tuple(flags)
            if counted:
                if not LINKER_WRAPS:
                    self.skipTest("this system's linker has no --wrap")
                (directory / "counters.c").write_text(COUNTERS)
                sources, link = [*sources, str(directory / "counters.c")], (*link, *COUNTED_LINK)
            built = subprocess.run(cc_command(sources, str(executable), *link), capture_output=True, text=True)
            self.assertEqual(built.returncode, 0, built.stderr[:500])
            source_in: dict[str, object] = {"input": stdin} if stdin_fd is None else {"stdin": stdin_fd}
            return subprocess.run([*runner, str(executable), *args], **source_in,  # type: ignore[call-overload]
                                  stdout=stdout if stdout is not None else subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True, timeout=60, cwd=directory, preexec_fn=preexec)

    def expect(self, source: str, status: int = 0, stdout: str = "", **kwargs) -> None:
        result = self.run_program(source, **kwargs)
        self.assertEqual((result.stdout, result.returncode), (stdout, status), result.stderr[:500])

    def expect_program(self, source: str, stdin: str, stdout: str) -> None:
        self.expect(source, stdout=stdout, stdin=stdin)

    def reject(self, source: str, message: str, deps: tuple[str, ...] = ("std",)) -> None:
        with tempfile.TemporaryDirectory(prefix="kursal-std-") as base:
            directory = Path(base)
            package(directory, source, deps)
            with self.assertRaisesRegex(KursError, message):
                resolver, sigs, program = lowered(directory)
                check_program(program)

    # ---------------------------------------------------------- core::dispose --

    def test_every_value_is_disposed_of_by_one_trait(self):
        # `Dispose` is in scope with no import. A `Copy` value has nothing to end; a collection
        # disposes of its elements by their own instances, so a map of vectors of buffers ends with
        # one call, through the same generic function as a number; `truncate` and `clear` dispose of
        # the elements they drop.
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::vec::Vec!;
            use std::collections::hashmap::HashMap!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Option;
            forall T where Dispose[T -> ()].
            fn end(value: T) {
                value.dispose()
            }
            fn main() -> i32 {
                end(7u32);
                end(Buffer!::new().put("one"));
                var words = Vec![Buffer!]::new();
                words.@push(Buffer!::new().put("two"));
                words.@push(Buffer!::new().put("three"));
                words.@push(Buffer!::new().put("four"));
                words.@truncate(2usize);
                var dropped = Vec![Buffer!]::new();
                dropped.@push(Buffer!::new().put("five"));
                dropped.@clear();
                let emptied = dropped.&len() == 0usize;
                dropped.dispose();
                var nested = HashMap![u32, Vec![Buffer!]]::new(std::process::hash_seed());
                match nested.@insert(&(), 1u32, words) {
                    Option::Some(old) => { let (k, v) = old; v.dispose(); },
                    Option::None => (),
                }
                let n = nested.&len();
                end(nested);
                if n == 1usize && emptied { 0 } else { 1 }
            }''')

    # ------------------------------------------------------------ alloc::owned --

    def test_adopt_value_writes_the_value_it_adopts(self):
        self.expect('''
            use std::heap::HeapAllocator;
            use std::owned::Allocation!;
            fn main() -> i32 {
                var exists 'r. (record, tag, r) = Allocation!::adopt_value(HeapAllocator::alloc(8usize), 41u64);
                let old = r.replace(@tag, 1u64);
                Dispose::dispose(record.release(tag));
                if old == 41u64 { 0 } else { 1 }
            }''')

    def test_adopt_value_aborts_on_a_block_too_small(self):
        result = self.run_program('''
            use std::heap::HeapAllocator;
            use std::owned::Allocation!;
            fn main() -> i32 {
                var exists 'r. (record, tag, r) = Allocation!::adopt_value(HeapAllocator::alloc(4usize), 41u64);
                let old = r.replace(@tag, 1u64);
                Dispose::dispose(record.release(tag));
                0
            }''')
        self.assertLess(result.returncode, 0)

    def test_an_optional_owner_needs_no_tag(self):
        # `Box!`, `Buffer!` and the block `Vec!` and `HashMap!` keep hold a `NonNull`, so an
        # `Option` of one has the niche layout: the owner alone, `None` a null base. A list through
        # `Box!`: built, walked and freed, `None` telling its end.
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::hashmap::HashMap!;
            use std::collections::vec::Vec!;
            use std::mem::sizeof;
            use std::option::Option;
            use std::owned::Box!;
            struct Cell! { value: u64, next: Option[Box![Cell!]] }
            fn sum(list: Option[Box![Cell!]]) -> u64 {
                match list {
                    None => 0u64,
                    Some(b) => {
                        let { value, next } = b.into_value();
                        value + sum(next)
                    },
                }
            }
            fn main() -> i32 {
                var list: Option[Box![Cell!]] = Option::None;
                var i = 1u64;
                while i <= 100u64 {
                    list = Option::Some.(Box!::new(Cell!.{ value: i, next: list }));
                    i = i + 1u64;
                }
                let one_word = sizeof[Option[Box![Cell!]]]() == sizeof[*u8]()
                    && sizeof[Option[Box![u8]]]() == sizeof[*u8]()
                    && sizeof[Option[Buffer!]]() == sizeof[Buffer!]()
                    && sizeof[Option[Vec![u64]]]() == sizeof[Vec![u64]]()
                    && sizeof[Option[HashMap![u64, u64]]]() == sizeof[HashMap![u64, u64]]();
                let total = sum(list);
                if one_word && total == 5050u64 { 0 } else { 1 }
            }''')

    def test_owned_and_vec_round_trips(self):
        self.expect('''
            use std::owned::Box!;
            use std::collections::vec::Vec!;
            use std::buffer::Buffer!;
            fn main() -> i32 {
                var exists 'a. (tag, r, record) = Box!::new(7u32).bind();
                let seven = r.replace(@tag, 8u32);
                let eight = record.discharge(tag).into_value();
                var v = Vec![u8]::new();
                let empty = v.&is_empty();
                v.@push(3u8);
                v.@push(4u8);
                // Bound, the vector's elements are read and written in place through the slice.
                var exists 'v. (tag, view, bound) = v.bind();
                view.set(@tag, 0usize, 5u8);
                let read = view.len() == 2usize && view.at(&tag, 0usize) == 5u8 && view.at(&tag, 1usize) == 4u8;
                var v = bound.discharge(tag);
                let kept = v.&at(0usize) == 5u8 && v.&len() == 2usize;
                v.dispose();
                if seven == 7u32 && eight == 8u32 && empty && read && kept { 0 } else { 1 }
            }''')

    @unittest.skipUnless(ADDRESS_SPACE_LIMITS, "this system cannot limit the address space")
    def test_fallible_constructors_report_exhaustion(self):
        # Under a 256 MiB address-space limit, a 1 GiB buffer and a vec of four 128 MiB slots are refused;
        # the constructors that fit build containers that work.
        def limit() -> None:
            resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))
        self.expect('''use std::io::printf;

            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::collections::hashmap::{HashMap!, HashMapIn!};
            use std::collections::vec::Vec!;
            use std::io::stdout;
            use std::option::Result;
            fn forget(k: u32, v: u32) -> () { () }
            fn main() -> i32 {
                let big_buffer = match Buffer!::try_with_capacity(1usize << 30usize) {
                    Result::Ok(b) => { b.dispose(); "built" },
                    Result::Err(e) => "refused",
                };
                let big_vec = match Vec![[u64; 16777216]]::try_with_capacity(4usize) {
                    Result::Ok(v) => {
                        v.dispose();
                        "built"
                    },
                    Result::Err(e) => "refused",
                };
                let buffer = match Buffer!::try_with_capacity(2usize) {
                    Result::Ok(b) => { var b = b.put("abc"); let n = b.&len(); b.dispose(); n },
                    Result::Err(e) => 0usize,
                };
                let vec = match Vec![u64]::try_new() {
                    Result::Ok(v) => {
                        var v = v;
                        v.@push(7u64);
                        let n = v.&len();
                        v.dispose();
                        n
                    },
                    Result::Err(e) => 0usize,
                };
                let map = match HashMapIn![u32, u32, std::hash::Seed, 'static]::try_new(std::process::hash_seed()) {
                    Result::Ok(m) => {
                        var m = m;
                        let old = m.@insert(&(), 1u32, 2u32);
                        let n = m.&len();
                        m.dispose();
                        n
                    },
                    Result::Err(e) => 0usize,
                };
                let owned_vec = match Vec![u32]::try_new() {
                    Result::Ok(v) => { var v = v; v.@push(3u32); v.@push(4u32); let n = v.&len(); v.dispose(); n },
                    Result::Err(e) => 0usize,
                };
                let owned_map = match HashMap![u32, u32]::try_new(std::process::hash_seed()) {
                    Result::Ok(m) => { var m = m; let old = m.@insert(&(), 1u32, 2u32); let n = m.&len(); m.dispose_with(forget); n },
                    Result::Err(e) => 0usize,
                };
                printf(f"{big_buffer} {big_vec} {buffer} {vec} {map} {owned_vec} {owned_map}");
                0
            }''', stdout="refused refused 3 1 1 2 1", preexec=limit)

    def test_reserved_room_is_used_without_allocating(self):
        # After `reserve` or `try_reserve` for n more, n pushes, inserts or bytes make no allocation, whatever
        # the container held; a map full of removed entries is built again with room. `with_capacity` alike.
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::hashmap::HashMap!;
            use std::collections::vec::Vec!;
            use std::fmt::Write; use std::fmt::writers;
            use std::hash::Seed;
            extern "C" fn probe_allocations() -> u64;
            fn main() -> i32 {
                var v = Vec![u64]::with_capacity(3usize);
                v.@push(1u64);
                let reserved = v.@try_reserve(1000usize);
                let before = unsafe probe_allocations();
                var i = 0u64;
                while i < 1000u64 { v.@push(i); i = i + 1u64; }
                let vec_made = unsafe probe_allocations() - before;
                v.dispose();

                var w = Vec![u32]::new();
                w.@reserve(64usize);
                let before = unsafe probe_allocations();
                var j = 0u32;
                while j < 64u32 { w.@push(j); j = j + 1u32; }
                let reserved_made = unsafe probe_allocations() - before;
                w.dispose();

                var m = HashMap![u64, u64]::with_capacity(Seed::new(1u64, 2u64), 500usize);
                let before = unsafe probe_allocations();
                var k = 0u64;
                while k < 500u64 { let old = m.@insert(&(), k, k); k = k + 1u64; }
                let map_made = unsafe probe_allocations() - before;
                // Removed entries keep their slots until the table is built again.
                k = 0u64;
                while k < 500u64 { let gone = m.@remove(&(), &k); k = k + 1u64; }
                m.@reserve(&(), 1000usize);
                let before = unsafe probe_allocations();
                k = 0u64;
                while k < 1000u64 { let old = m.@insert(&(), k + 7u64, k); k = k + 1u64; }
                let rebuilt_made = unsafe probe_allocations() - before;
                m.dispose();

                var h = HashMap![u32, u32]::new(Seed::new(3u64, 4u64));
                let done = h.@try_reserve(&(), 100usize);
                let before = unsafe probe_allocations();
                var n = 0u32;
                while n < 100u32 { let old = h.@insert(&(), n, n); n = n + 1u32; }
                let branded_map_made = unsafe probe_allocations() - before;
                h.dispose();

                let (b, buffer_reserved) = Buffer!::new().try_reserve(4096usize);
                let before = unsafe probe_allocations();
                var b = b;
                var c = 0u32;
                while c < 1024u32 { b = b.put("abcd"); c = c + 1u32; }
                let buffer_made = unsafe probe_allocations() - before;
                b.dispose();

                let made = vec_made + reserved_made + map_made + rebuilt_made + branded_map_made + buffer_made;
                if reserved.is_err() || done.is_err() || buffer_reserved.is_err() { 1 } else if made != 0u64 { 2 } else { 0 }
            }''', counted=True)

    @unittest.skipUnless(ADDRESS_SPACE_LIMITS, "this system cannot limit the address space")
    def test_a_refused_reservation_leaves_the_container_as_it_was(self):
        # A reservation whose size does not fit in a usize, or that the heap refuses under a 256 MiB limit,
        # comes back as an AllocError, and the container keeps its contents and goes on working.
        def limit() -> None:
            resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::hashmap::HashMap!;
            use std::collections::vec::Vec!;
            use std::fmt::Write; use std::fmt::writers;
            use std::hash::Seed;
            use std::io::printf;
            fn main() -> i32 {
                let most = 18446744073709551615usize;
                var v = Vec![u64]::new();
                v.@push(5u64);
                let overflow = v.@try_reserve(most).is_err();
                let refused = v.@try_reserve(1usize << 30usize).is_err();
                v.@push(6u64);
                let vec_len = v.&len();
                v.dispose();


                var m = HashMap![u64, u64]::new(Seed::new(1u64, 2u64));
                let old = m.@insert(&(), 1u64, 10u64);
                let map_overflow = m.@try_reserve(&(), most).is_err();
                let map_refused = m.@try_reserve(&(), 1usize << 28usize).is_err();
                let one = 1u64;
                let kept = m.@remove(&(), &one).is_some();
                m.dispose();

                let (b, too_big) = Buffer!::new().put("xy").try_reserve(most);
                let (b, refused_bytes) = b.try_reserve(1usize << 30usize);
                let n = b.&len();
                b.dispose();
                printf(f"{overflow} {refused} {vec_len} {map_overflow} {map_refused} {kept} {too_big.is_err()} {refused_bytes.is_err()} {n}");
                0
            }''', stdout="true true 2 true true true true true 2", preexec=limit)

    # -------------------------------------------------------- alloc::hashmap --

    def test_remove_removes(self):
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::option::Option;
            fn drop_entry(key: u32, value: u32) {}
            fn main() -> i32 {
                let (one, two) = (1u32, 2u32);
                var map = HashMap![u32, u32]::new(std::process::hash_seed());
                let old = map.@insert(&(), 1u32, 10u32);
                let removed = map.@remove(&(), &one);
                let again = match map.&get(&(), &one) { Option::Some(r) => 1i32, Option::None => 0i32 };
                let got = match removed { Option::Some(kv) => kv.1, Option::None => 0u32 };
                map.dispose_with(drop_entry);
                var owned = HashMap![u32, u32]::new(std::process::hash_seed());
                let none = owned.@insert(&(), 2u32, 20u32);
                let twenty = match owned.@remove(&(), &two) { Option::Some(kv) => kv.1, Option::None => 0u32 };
                let left = owned.&len();
                owned.dispose_with(drop_entry);
                if again == 0i32 && got == 10u32 && twenty == 20u32 && left == 0usize { 0 } else { 1 }
            }''')

    # ---------------------------------------------------------------- thread --

    def test_a_witness_is_never_a_value_outside_core(self):
        # A `Witness!` is made and taken apart by `core`'s `Read` instances alone, and reaches other code
        # only as the `&w` its closure is lent: it cannot be built, opened, or kept past the call.
        header = '''
            use std::cap::{Brand, Exclusive!, Read, Witness!};
            forall 'k.
        '''
        cases = (
            ("fn make(brand: Brand['k]) -> Witness!['k] { Witness!.{ marker: brand } }",
             "the shape of core::cap::Witness! is not exposed here"),
            ("fn open(&tag: Exclusive!['k]) -> Brand['k] { Read[Exclusive!['k] -> 'k]::read(&tag, |&w| w.marker) }",
             "the shape of core::cap::Witness! is not exposed here"),
            ("fn keep(&tag: Exclusive!['k]) -> Witness!['k] { Read[Exclusive!['k] -> 'k]::read(&tag, |&w| w) }",
             r"'w' is lent shared \(&\) and cannot be moved out of"),
        )
        for body, message in cases:
            with self.subTest(body=body):
                self.reject(header + body + "\nfn main() -> i32 { 0 }", message)

    def test_spawn_steps_are_private(self):
        # The thread entry reads any pointer as a spawned closure's box, and the system-call wrappers
        # take bare descriptors: neither can be named outside std.
        for use, message in (("std::thread::trampoline", "unknown or private member trampoline of thread"),
                             ("std::sys::read_into", "unknown or private member sys of std")):
            with self.subTest(use=use):
                self.reject(f"use {use};\nfn main() -> i32 {{ 0 }}", message)

    def test_spawn_returns_a_zero_size_result(self):
        self.expect('''
            use std::thread;
            use std::option::Result;
            fn main() -> i32 {
                match thread::spawn(|| -> () { () }) {
                    Result::Err(failed) => {
                        let (f, error) = failed;
                        error.dispose();
                        f();
                        1
                    },
                    Result::Ok(t) => {
                        t.join();
                        0
                    },
                }
            }''')

    @unittest.skipIf(os.geteuid() == 0, "the process limit does not bind root")
    @unittest.skipIf(sys.platform == "darwin", "the process limit does not stop a thread from starting on macOS")
    def test_failed_spawn_hands_the_closure_back(self):
        def no_more_processes() -> None:
            resource.setrlimit(resource.RLIMIT_NPROC, (0, 0))
        self.expect('''
            use std::thread;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Result;
            fn main() -> i32 {
                let owned = Buffer!::new().put("abc");
                match thread::spawn(|| -> usize { var b = owned; let n = b.&len(); b.dispose(); n }) {
                    Result::Err(failed) => {
                        let (f, error) = failed;
                        let errno = error.errno;
                        error.dispose();
                        if f() == 3usize && errno > 0i32 { 7 } else { 1 }
                    },
                    Result::Ok(t) => {
                        t.join();
                        2
                    },
                }
            }''', status=7, preexec=no_more_processes)

    # ------------------------------------------------------------------ sync --

    def test_a_notify_reaches_a_waiter_asleep_for_it(self):
        # W1 waits for A and is the only waiter when A is set and `notify_one` sent; W2 then waits for B.
        # The parker returns late or for no reason, as `Park` allows: W1 sleeps 2 s on the first epoch,
        # W2 wakes every 10 ms. A notify is handed to nobody in particular, so W2 cannot take W1's: W1
        # gets through and exits 0 before the main thread, at 4 s, would exit 99.
        self.expect('''
            use std::cap::{Exclusive!, Tag!};
            use std::heap::{HeapAllocator, Uninit!};
            use std::option::Result;
            use std::process::{trap, exit};
            use std::thread::{spawn, Thread!};
            use std::time::{sleep, Duration};
            use core::park::Park;
            use core::sync::{Mutex, Condvar, Held!};

            struct SlowPark {}

            unsafe instance Park[SlowPark] {
                // Returns at once if the word differs; else sleeps a while and returns
                // (late or spuriously, both allowed). A sleeper on epoch 0 is slow to be
                // scheduled; one on a later epoch wakes spuriously every 10ms.
                unsafe fn wait(word: *u32, expected: u32) {
                    if unsafe word.atomic_load(std::atomic::Ordering::Relaxed) != expected { return; }
                    if expected == 0u32 { sleep(Duration::from_millis(2000u64)) } else { sleep(Duration::from_millis(10u64)) }
                }
                unsafe fn wake(word: *u32, count: u32) { }
            }

            forall 'm, 'c, 'p, 'q.
            fn body(flags: Mutex[u32, SlowPark, 'm], cv: Condvar[SlowPark, 'm, 'c], lk: Tag!['m, 'p], nd: Tag!['c, 'q], bit: u32) {
                let (v, held) = flags.lock(&lk);
                let (v, held) = cv.wait_while(&lk, &nd, v, held, &|&v| -> bool { v & bit == 0u32 });
                held.discharge(v | 4u32);
                exit(if bit == 1u32 { 0i32 } else { 3i32 })
            }

            // flags: 1 = A set, 2 = B set, 4 = the A-waiter got through
            forall 'm, 'c, 'p, 'q.
            fn waiter(flags: Mutex[u32, SlowPark, 'm], cv: Condvar[SlowPark, 'm, 'c], lk: Tag!['m, 'p], nd: Tag!['c, 'q], bit: u32) -> Thread![()] {
                match spawn(|| -> () { body(flags, cv, lk, nd, bit) }) {
                    Result::Err(f) => trap(),
                    Result::Ok(t) => t,
                }
            }

            forall 'm, 'c.
            fn run(flags: Mutex[u32, SlowPark, 'm], lroot: Exclusive!['m], cv: Condvar[SlowPark, 'm, 'c], croot: Exclusive!['c], g: core::sync::Guarded![u32, SlowPark, Uninit!, 'm], o: core::sync::Occupied![Uninit!, 'c]) -> i32 {
                let exists 'a, 'r. (la, lr, lj) = lroot.split();
                let exists 'b, 'd. (lb, ld, lk) = lr.split();
                let exists 'x, 's. (ca, cr, cj) = croot.split();
                let exists 'y, 'z. (cb, cd, ck) = cr.split();
                let w1 = waiter(flags, cv, la, ca, 1u32);      // waits for A
                sleep(Duration::from_millis(100u64));
                let (v, held) = flags.lock(&ld);
                held.discharge(v | 1u32);                      // A holds
                cv.notify_one(&cd);                            // W1 is the only waiter
                let w2 = waiter(flags, cv, lb, cb, 2u32);      // arrives after the notify, waits for B
                sleep(Duration::from_millis(4000u64));
                let (v, held) = flags.lock(&ld);
                held.discharge(v);
                // W1 would have exited the process with 0 by now
                exit(if v & 4u32 == 0u32 { 99i32 } else { 5i32 })
            }

            fn main() -> i32 {
                let (at, e1) = HeapAllocator::alloc(Mutex::cell_size[u32]()).into_parts();
                let owner = unsafe HeapAllocator::adopt_raw_sized(at, e1);
                let exists 'm. (flags, lroot, guarded) = unsafe Mutex::place[u32, SlowPark, Uninit!](0u32, at, owner);
                let (cat, e2) = HeapAllocator::alloc(Condvar::cell_size()).into_parts();
                let cowner = unsafe HeapAllocator::adopt_raw_sized(cat, e2);
                let exists 'c. (cv, croot, occ) = unsafe Condvar::place(flags, cat, cowner);
                run(flags, lroot, cv, croot, guarded, occ)
            }''', deps=("std", "core"))

    def test_a_lock_hands_its_value_to_one_holder_at_a_time(self):
        # While the value is out, `try_lock` finds the lock held; `update` takes it around one call; a
        # value of no size is held as any other.
        self.expect('''
            use std::option::Option;
            use std::sync::Mutex;
            fn main() -> i32 {
                let exists 'm. (lock, owner, guarded) = std::sync::mutex(5u64);
                let (five, held) = lock.lock(&owner);
                let busy = match lock.try_lock(&owner) { Option::Some(taken) => { let (v, h) = taken; h.discharge(v); 1i32 }, Option::None => 0i32 };
                held.discharge(five + 1u64);
                let six = lock.update(&owner, @|@v| -> u64 { v = v + 1u64; v - 1u64 });
                let (seven, held) = match lock.try_lock(&owner) { Option::Some(taken) => taken, Option::None => (0u64, lock.lock(&owner).1) };
                let seven = guarded.dispose(owner, seven, held);
                let exists 'n. (unit, unit_owner, unit_guarded) = std::sync::mutex(());
                let (nothing, unit_held) = unit.lock(&unit_owner);
                let nothing = unit_guarded.dispose(unit_owner, nothing, unit_held);
                if busy == 0i32 && six == 6u64 && seven == 7u64 { 0 } else { 1 }
            }''')

    def test_another_thread_may_release_a_held_lock(self):
        # `Held!` is a value like any other: a thread it moves to unlocks, and the lock is free again.
        self.expect('''
            use std::option::{Option, Result};
            use std::process::trap;
            use std::sync::{Held!, Mutex};
            use std::thread::spawn;
            forall 'm.
            fn release(value: u32, held: Held![u32, 'm]) {
                match spawn(|| -> () { held.discharge(value + 1u32) }) {
                    Result::Err(failed) => trap(),
                    Result::Ok(t) => t.join(),
                }
            }
            fn main() -> i32 {
                let exists 'm. (lock, owner, guarded) = std::sync::mutex(1u32);
                let (one, held) = lock.lock(&owner);
                release(one, held);
                match lock.try_lock(&owner) {
                    Option::Some(taken) => {
                        let (two, held) = taken;
                        let two = guarded.dispose(owner, two, held);
                        if two == 2u32 { 0 } else { 1 }
                    },
                    Option::None => trap(),
                }
            }''')

    def test_a_lock_is_used_only_as_its_proofs_allow(self):
        header = '''
            use std::arena::Arena!;
            use std::cap::{Exclusive!, Tag!};
            use std::mem::Ref;
            use std::dispose::Dispose;
            use std::sync::{Guarded!, Held!, Mutex};
            use std::thread::Thread!;
            forall 'm, 'k.
        '''
        cases = (
            # every lock reaches a discharge
            ("fn f(lock: Mutex[u32, 'm], owner: Exclusive!['m]) -> Exclusive!['m] { let (v, held) = lock.lock(&owner); owner }",
             "linear value 'held' is not consumed before return"),
            # the capability went back into the lock
            ("fn f(lock: Mutex[Exclusive!['k], 'm], &owner: Exclusive!['m], r: Ref[u32, 'k]) -> u32 "
             "{ let (tag, held) = lock.lock(&owner); held.discharge(tag); r.copy(&tag) }",
             "'tag' has been moved"),
            # a node is still out, so the root is not there to end the lock with
            ("fn f(lock: Mutex[u32, 'm], owner: Exclusive!['m], guarded: Guarded![u32, 'm]) -> u32 { "
             "let exists 'a, 'b. (a, b, split) = owner.split(); let (v, held) = lock.lock(&a); guarded.dispose(owner, v, held) }",
             "'owner' has been moved"),
            # giving up the root strands no value: the `Guarded!` still owes it back, and only the root ends it
            ("fn f(t: Thread![()]) { let exists 'n. (lock, owner, guarded) = std::sync::mutex(t); let ended = Dispose::dispose(owner); }",
             "linear value 'guarded' is not consumed before return"),
            # nothing outside the library makes the record that ends a lock
            ("fn f(lock: Mutex[u32, 'm]) -> Guarded![u32, 'm] { Guarded!.{ lock } }",
             "Guarded! is a type alias; it stands only where a type is written"),
            # the lock's own capability is no capability over the value's domain
            ("fn f(@node: Tag!['m, 'm], r: Ref[u32, 'k]) { r.set(@node, 1u32) }",
             "brand mismatch: 'm and 'k"),
            # nothing outside the library makes a proof of holding
            ("fn f(lock: Mutex[u32, 'm]) -> Held![u32, 'm] { Held!.{ lock } }",
             "Held! is a type alias; it stands only where a type is written"),
        )
        for body, message in cases:
            with self.subTest(body=body):
                self.reject(header + body + "\nfn main() -> i32 { 0 }", message)

    def test_notify_all_wakes_every_waiter(self):
        # Two threads wait for a flag; the main thread sets it under the lock and wakes both with one
        # `notify_all`. Each waiter hands back its nodes, which join back into the roots `dispose` takes.
        self.expect('''
            use std::cap::{Exclusive!, Tag!};
            use std::option::Result;
            use std::process::trap;
            use std::sync::{Condvar, Guarded!, Mutex, Occupied!};
            use std::thread::{spawn, Thread!};
            forall 'm, 'c, 'p, 'q.
            fn wait_for(flag: Mutex[bool, 'm], go: Condvar['m, 'c], lock: Tag!['m, 'p], node: Tag!['c, 'q]) -> (Tag!['m, 'p], Tag!['c, 'q]) {
                let (set, held) = flag.lock(&lock);
                let (set, held) = go.wait_while(&lock, &node, set, held, &|&set| -> bool { !set });
                held.discharge(set);
                (lock, node)
            }
            forall 'm, 'c, 'p, 'q.
            fn waiter(flag: Mutex[bool, 'm], go: Condvar['m, 'c], lock: Tag!['m, 'p], node: Tag!['c, 'q]) -> Thread![(Tag!['m, 'p], Tag!['c, 'q])] {
                match spawn(|| -> (Tag!['m, 'p], Tag!['c, 'q]) { wait_for(flag, go, lock, node) }) {
                    Result::Err(failed) => trap(),
                    Result::Ok(t) => t,
                }
            }
            forall 'm, 'c.
            fn run(flag: Mutex[bool, 'm], lock_owner: Exclusive!['m], guarded: Guarded![bool, 'm], go: Condvar['m, 'c], go_owner: Exclusive!['c], kept: Occupied!['c]) -> i32 {
                let exists 'a, 'r. (la, lr, lj) = lock_owner.split();
                let exists 'b, 'd. (lb, ld, lk) = lr.split();
                let exists 'x, 's. (ca, cr, cj) = go_owner.split();
                let exists 'y, 'z. (cb, cd, ck) = cr.split();
                let first = waiter(flag, go, la, ca);
                let second = waiter(flag, go, lb, cb);
                let (set, held) = flag.lock(&ld);
                held.discharge(true);
                go.notify_all(&cd);
                let (la, ca) = first.join();
                let (lb, cb) = second.join();
                kept.dispose(cj.discharge((ca, ck.discharge((cb, cd)))));
                let lock_owner = lj.discharge((la, lk.discharge((lb, ld))));
                let (set, held) = flag.lock(&lock_owner);
                if guarded.dispose(lock_owner, set, held) { 0 } else { 1 }
            }
            fn main() -> i32 {
                let exists 'm. (flag, lock_owner, guarded) = std::sync::mutex(false);
                let exists 'c. (go, go_owner, kept) = std::sync::condvar(flag);
                run(flag, lock_owner, guarded, go, go_owner, kept)
            }''')

    def test_a_condition_is_used_only_as_its_proofs_allow(self):
        header = '''
            use std::cap::{Brand, Exclusive!, Tag!};
            use std::sync::{Condvar, Held!, Mutex, Occupied!};
            forall 'm, 'n, 'c.
        '''
        cases = (
            # a node is still out, so the root is not there to end the condition with
            ("fn f(go: Condvar['m, 'c], owner: Exclusive!['c], kept: Occupied!['c]) { let exists 'a, 'b. (a, b, split) = owner.split(); "
             "go.notify_one(&a); kept.dispose(owner) }",
             "'owner' has been moved"),
            # a condition waits only with its own lock
            ("fn f(go: Condvar['m, 'c], &lock: Exclusive!['n], &node: Exclusive!['c], held: Held![u32, 'n]) "
             "-> (u32, Held![u32, 'n]) { go.wait(&lock, &node, 1u32, held) }",
             r"brand mismatch: Held!\[u32, Parker, 'n\] and Held!\[u32, Parker, 'm\]"),
            # the lock's token is no token of the condition
            ("fn f(go: Condvar['m, 'c], &lock: Exclusive!['m]) { go.notify_one(&lock) }",
             "brand mismatch: 'c and 'm|brand mismatch: 'm and 'c"),
            # nothing outside the library makes a condition
            ("fn f(a: Brand['m], b: Brand['c]) -> Condvar['m, 'c] { Condvar.{ lock_marker: a, marker: b, raw: a, park: a } }",
             "Condvar is a type alias; it stands only where a type is written"),
        )
        for body, message in cases:
            with self.subTest(body=body):
                self.reject(header + body + "\nfn main() -> i32 { 0 }", message)

    # ----------------------------------------------------------------- arena --

    def test_arena_aligns_addresses(self):
        self.expect('''
            use std::arena::Arena!;
            fn main() -> i32 {
                var exists 'k. (tag, arena) = Arena!::new();
                var bad = 0i32;
                var i = 0usize;
                while i < 5000usize {
                    let b = arena.@alloc(@tag, 1u8);
                    let w = arena.@alloc(@tag, 2u64);
                    if w.address() % 8usize != 0usize || w.copy(&tag) != 2u64 || b.copy(&tag) != 1u8 {
                        bad = 1i32;
                    }
                    i = i + 1usize;
                }
                arena.dispose(tag);
                bad
            }''')

    def test_append_decimal_in_arena(self):
        self.expect('''
            use std::arena::{Domain!, append_decimal};
            use std::str::Str;
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let prefix = Str::from_static(&cx, "%value");
                let zero = append_decimal(@cx, prefix, 0u64);
                let ten = append_decimal(@cx, prefix, 10u64);
                let max = append_decimal(@cx, Str::from_static(&cx, ""), 18446744073709551615u64);
                let ok = zero.is(&cx, "%value0") && ten.is(&cx, "%value10")
                    && max.is(&cx, "18446744073709551615") && prefix.is(&cx, "%value");
                cx.dispose();
                if ok { 0i32 } else { 1i32 }
            }''')

    def test_linear_values_stay_out_of_arenas(self):
        self.reject('''
            use std::arena::Domain!;
            use std::collections::list::List;
            use std::buffer::Buffer!;
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let list = List::empty().cons(@cx, Buffer!::new());
                cx.dispose();
                0
            }''', "type argument must satisfy Copy")

    # -------------------------------------------------------------------- fs --

    def test_files_and_directories_by_text(self):
        # Paths are text in an arena, read in place; each step's failure has its own status.
        self.expect('''
            use std::arena::Domain!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::{Error!, File!};
            use std::fs::{FileKind, canonicalize, metadata, mkdir, path_exists, read_dir, read_to_arena, remove, rename, write};
            use std::option::{Option, Result};
            use std::str::Str;
            // The errno of a failure, or 0 for a success.
            forall T where Copy[T].
            fn errno_of(r: Result[T, Error!]) -> i32 {
                match r {
                    Result::Ok(value) => 0i32,
                    Result::Err(e) => {
                        let errno = e.errno;
                        e.dispose();
                        errno
                    },
                }
            }
            // The answer, or `otherwise` for a failure.
            fn holds(r: Result[bool, Error!], otherwise: bool) -> bool {
                match r {
                    Result::Ok(answer) => answer,
                    Result::Err(e) => {
                        e.dispose();
                        otherwise
                    },
                }
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                var cx = cx;
                let dir = Str::from_static(&cx, "d.dir/");
                let dir = dir.take(5usize);
                let a = Buffer!::new().put("d.dir/a").save(@cx);
                let b = Buffer!::new().put("d.dir/b").save(@cx);
                var status = 0i32;
                if errno_of(mkdir(&cx, dir)) != 0i32 { status = 1; }
                if errno_of(mkdir(&cx, dir)) != 17i32 { status = 2; }
                if errno_of(write(&cx, a, Buffer!::new().put("abc"))) != 0i32 { status = 3; }
                if errno_of(rename(&cx, a, b)) != 0i32 || holds(path_exists(&cx, a), true) || !holds(path_exists(&cx, b), false) { status = 4; }
                match read_to_arena(@cx, b) {
                    Result::Ok(text) => if !text.is(&cx, "abc") { status = 5; },
                    Result::Err(e) => { e.dispose(); status = 5; },
                }
                match metadata(&cx, b) {
                    Result::Ok(m) => match m.kind { FileKind::File => if m.size != 3u64 { status = 6; }, _ => { status = 6; } },
                    Result::Err(e) => { e.dispose(); status = 6; },
                }
                match File!::open_read(&cx, b) {
                    Result::Ok(f) => {
                        var f = f;
                        match f.@file_size() {
                            Result::Ok(size) => if size != 3u64 { status = 6; },
                            Result::Err(e) => { e.dispose(); status = 6; },
                        }
                        f.dispose().ignore();
                    },
                    Result::Err(e) => { e.dispose(); status = 6; },
                }
                match metadata(&cx, dir) {
                    Result::Ok(m) => match m.kind { FileKind::Directory => (), _ => { status = 7; } },
                    Result::Err(e) => { e.dispose(); status = 7; },
                }
                match canonicalize(&cx, b) {
                    Result::Ok(path) => {
                        let full = path.save(@cx);
                        if !full.starts_with(&cx, Str::from_static(&cx, "/")) || !full.ends_with(&cx, Str::from_static(&cx, "/d.dir/b")) { status = 8; }
                    },
                    Result::Err(e) => { e.dispose(); status = 8; },
                }
                var names = 0usize;
                match read_dir(&cx, dir) {
                    Result::Ok(d) => {
                        var d = d;
                        var going = true;
                        while going {
                            match d.@next() {
                                Result::Ok(next) => match next {
                                    Option::Some(entry) => {
                                        let { name, is_directory } = entry;
                                        let n = name.save(@cx);
                                        if !n.is(&cx, "b") || is_directory { status = 9; }
                                        names = names + 1usize;
                                    },
                                    Option::None => { going = false; },
                                },
                                Result::Err(e) => { e.dispose(); going = false; status = 9; },
                            }
                        }
                        d.dispose().ignore();
                    },
                    Result::Err(e) => { e.dispose(); status = 9; },
                }
                if names != 1usize { status = 10; }
                if errno_of(remove(&cx, dir)) != ENOTEMPTYi32 { status = 11; }
                if errno_of(remove(&cx, b)) != 0i32 || errno_of(remove(&cx, dir)) != 0i32 || holds(path_exists(&cx, dir), true) { status = 12; }
                if errno_of(metadata(&cx, dir)) != 2i32 { status = 13; }
                let nul = Buffer!::new().put("a").write_byte(0u8).put("b").save(@cx);
                if errno_of(mkdir(&cx, nul)) != 22i32 { status = 14; }
                cx.dispose();
                status
            }'''.replace("ENOTEMPTY", str(errno.ENOTEMPTY)))

    # ------------------------------------------------------------------- env --

    def test_environment_variables(self):
        os.environ["KURSAL_TEST_VARIABLE"] = "set=yes"
        try:
            self.expect('''
                use std::env::variable;
                use std::io::stdout;
use std::fmt::Write; use std::fmt::writers;
                use std::option::Option;
                fn main() -> i32 {
                    match variable(&(), "KURSAL_TEST_VARIABLE") {
                        Option::Some(value) => { stdout().put(value).dispose().ignore(); },
                        Option::None => (),
                    }
                    match variable(&(), "KURSAL_TEST_UNSET_VARIABLE") {
                        Option::Some(value) => { value.dispose(); 1 },
                        Option::None => match variable(&(), "KURSAL=TEST") {
                            Option::Some(value) => { value.dispose(); 2 },
                            Option::None => 0,
                        },
                    }
                }''', stdout="set=yes")
        finally:
            del os.environ["KURSAL_TEST_VARIABLE"]

    # --------------------------------------------------------------- process --

    def test_args_are_the_entry_parameter(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::stdout;
            use std::option::Option;
            use std::process::Args;
            fn main(args: Args) -> i32 {
                var out = Buffer!::new();
                var i = 1usize;
                while i < args.len() {
                    match args.bytes(i) {
                        Option::Some(arg) => { out = out.put(arg).put("|"); },
                        Option::None => (),
                    }
                    i = i + 1usize;
                }
                stdout().put(out).dispose().ignore();
                if args.bytes(args.len()).is_none() { args.len() as i32 } else { 99 }
            }''', status=4, stdout="one|two words||", args=("one", "two words", ""))

    def test_each_entry_shape_makes_its_exit_status(self):
        """`fn main()`, `-> i32` and `-> Result[(), Error!]`, each with and without `Args`: the exit status
        and stderr of each, and the report of an `Err`."""
        imports = '''
            use std::io::{Error!, File!, print};
            use std::option::Result;
            use std::process::Args;
        '''
        missing = '''
                let file = File!::open_read(&(), "missing")?;
                file.dispose()'''
        cases = (
            ('fn main() { print("unit").ignore(); }', (), "unit", 0, ""),
            ('fn main(args: Args) { if args.len() == 2usize { print("two").ignore(); } }', ("x",), "two", 0, ""),
            ("fn main() -> i32 { 7 }", (), "", 7, ""),
            ("fn main(args: Args) -> i32 { args.len() as i32 }", ("x", "y"), "", 3, ""),
            ('fn main() -> Result[(), Error!] { print("ok") }', (), "ok", 0, ""),
            (f"fn main() -> Result[(), Error!] {{{missing}\n}}", (), "", 1,
             "error: No such file or directory (error 2)\n"),
            ("fn main(args: Args) -> Result[(), Error!] { Result::Err.(Error!.{ errno: args.len() as i32 + 11 }) }",
             ("x",), "", 1, "error: Permission denied (error 13)\n"),
        )
        for source, args, stdout, status, stderr in cases:
            with self.subTest(source=source):
                result = self.run_program(imports + source, args=args)
                self.assertEqual((result.stdout, result.returncode, result.stderr), (stdout, status, stderr))

    def test_an_entry_s_instance_may_need_built_in_traits(self):
        # The entry check decides a premise of a built-in trait as the checker does, by the type's shape.
        for premises, ty, value in (("Copy[T], Sized[T]", "i32", "1i32"), ("Copy[T], Exposed[T]", "u32", "1u32"),
                                    ("Copy[T], AtomicInteger[T]", "u64", "1u64"), ("Copy[T], Atomic[T]", "bool", "true")):
            with self.subTest(premises=premises):
                self.expect(final(premises) + f"fn main() -> Final[{ty}] {{ Final.{{ value: {value} }} }}\n", status=7)

    def test_an_entry_whose_types_have_no_instance_is_rejected(self):
        # C's `main` makes an entry's argument through `FromArgs` and its result the exit status through
        # `ExitStatus`; a type of the same shape as one with an instance is not enough.
        uses = "use std::io::Error!;\nuse std::option::Result;\n"
        no_instance = "for which no instance of core::process::"
        for source, message in (
            ("fn main(argc: i32, argv: *(*u8)) -> i32 { 0 }\n",
             "the entry t::main must be safe, not generic and without premises, and take nothing or one argument by value"),
            ("fn main() -> u32 { 0 }\n", f"the entry t::main returns u32, {no_instance}ExitStatus holds"),
            (uses + "fn main() -> Result[u32, Error!] { Result::Ok.(0) }\n",
             f"the entry t::main returns core::option::Result[u32, std::io::Error!], {no_instance}ExitStatus holds"),
            (uses + "exposed struct ParseError { line: i32 }\nfn main() -> Result[(), ParseError] { Result::Ok.(()) }\n",
             f"the entry t::main returns core::option::Result[unit, t::ParseError], {no_instance}ExitStatus holds"),
            (uses + "enum Outcome! { Ok(()), Err(Error!) }\nfn main() -> Outcome! { Outcome!::Ok.(()) }\n",
             f"the entry t::main returns t::Outcome!, {no_instance}ExitStatus holds"),
            ("exposed struct Line { argv: *(*u8), count: usize }\nfn main(args: Line) -> i32 { 0 }\n",
             f"the entry t::main takes t::Line, {no_instance}FromArgs holds"),
            # Premises of built-in traits that do not hold: `Buffer!` is not Copy, `bool` is no integer
            # and `()` has no size.
            (final("Copy[T]") + "use std::buffer::Buffer!;\nfn main() -> Final[Buffer!] { Final.{ value: Buffer!::new() } }\n",
             f"the entry t::main returns t::Final[alloc::buffer::BufferIn!['static]], {no_instance}ExitStatus holds"),
            (final("Copy[T], AtomicInteger[T]") + "fn main() -> Final[bool] { Final.{ value: true } }\n",
             f"the entry t::main returns t::Final[bool], {no_instance}ExitStatus holds"),
            (final("Copy[T], Sized[T]") + "fn main() -> Final[()] { Final.{ value: () } }\n",
             f"the entry t::main returns t::Final[unit], {no_instance}ExitStatus holds"),
        ):
            with self.subTest(source=source), tempfile.TemporaryDirectory(prefix="kursal-std-") as base:
                directory = Path(base)
                package(directory, source, ("std",))
                with self.assertRaises(KursError) as raised:
                    lowered(directory)
                self.assertIn(message, str(raised.exception))

    def test_a_package_gives_its_own_types_to_an_entry(self):
        # Neither trait knows `std`: a package's instances make its own types an entry's argument and
        # result, and `core`'s `Result` instance exits as what it holds does.
        result = self.run_program('''
            use std::process::{ExitStatus, FromArgs};
            use std::option::Result;
            exposed struct Count { n: usize }
            instance FromArgs[Count] {
                unsafe fn from_args(count: usize, values: *(*u8)) -> Count { Count.{ n: count } }
            }
            exposed struct Code { value: i32 }
            instance ExitStatus[Code] {
                fn exit_status(result: Code) -> i32 { result.value }
            }
            fn main(args: Count) -> Result[(), Code] {
                if args.n == 1usize { Result::Ok.(()) } else { Result::Err.(Code.{ value: args.n as i32 + 40 }) }
            }
        ''', args=("x", "y"))
        self.assertEqual((result.stdout, result.returncode, result.stderr), ("", 43, ""))
        self.assertEqual(self.run_program("fn main() { }").returncode, 0)

    def test_run_reports_exit_signal_and_spawn_errors(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::fs::write;
            use std::io::stdout;
            use std::option::Result;
            use std::process::{Command!, Exit};
            fn outcome(command: Command!) -> Buffer! {
                match command.run() {
                    Result::Ok(exit) => match exit {
                        Exit::Code(c) => Buffer!::new().put("code ").put(c),
                        Exit::Signal(s) => Buffer!::new().put("signal ").put(s),
                    },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); Buffer!::new().put("errno ").put(errno) },
                }
            }
            fn main() -> i32 {
                write(&(), "not-executable", Buffer!::new().put("#!/bin/sh")).ignore();
                stdout().put(outcome(Command!::new(&(), "sh").arg(&(), "-c").arg(&(), "exit 7")).put(",")).dispose().ignore();
                stdout().put(outcome(Command!::new(&(), "sh").arg(&(), "-c").arg(&(), "kill -15 $$")).put(",")).dispose().ignore();
                stdout().put(outcome(Command!::new(&(), "no-such-program-for-kursal")).put(",")).dispose().ignore();
                stdout().put(outcome(Command!::new(&(), "./not-executable")).put(",")).dispose().ignore();
                stdout().put(outcome(Command!::new(&(), "true").arg(&(), "a\\x00b"))).dispose().ignore();
                Command!::new(&(), "never").arg(&(), "run").dispose();
                0
            }''', stdout="code 7,signal 15,errno 2,errno 13,errno 22")

    def test_spawned_children_are_polled_and_waited_for(self):
        self.expect('''
            use std::io::stdout;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Result;
            use std::process::{Child!, Command!, Exit, Polled!, available_parallelism, trap};
            fn started(command: Command!) -> Child! {
                match command.spawn() {
                    Result::Ok(child) => child,
                    Result::Err(e) => trap(),
                }
            }
            fn code(exit: Exit) -> usize {
                match exit {
                    Exit::Code(c) => c as usize,
                    Exit::Signal(s) => 1000usize + s as usize,
                }
            }
            fn main() -> i32 {
                let slow = started(Command!::new(&(), "sh").arg(&(), "-c").arg(&(), "sleep 0.2; exit 3"));
                let quick = started(Command!::new(&(), "sh").arg(&(), "-c").arg(&(), "exit 4"));
                var polls = 0usize;
                var state = Polled!::Running.(slow);
                var polling = true;
                while polling {
                    state = match state {
                        Polled!::Running(child) => match child.try_wait() {
                            Result::Ok(p) => {
                                polls = polls + 1usize;
                                p
                            },
                            Result::Err(e) => trap(),
                        },
                        Polled!::Ended(exit) => {
                            polling = false;
                            Polled!::Ended.(exit)
                        },
                    };
                }
                let slow_code = match state {
                    Polled!::Running(child) => trap(),
                    Polled!::Ended(exit) => code(exit),
                };
                let quick_code = match quick.wait() {
                    Result::Ok(exit) => code(exit),
                    Result::Err(e) => trap(),
                };
                let missing = match Command!::new(&(), "no-such-program-for-kursal").spawn() {
                    Result::Ok(child) => { child.wait().ignore(); 0usize },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); errno as usize },
                };
                stdout().put(Buffer!::new().put(slow_code).put(",").put(quick_code).put(",")
                    .put(missing).put(if polls > 1usize { ",polled" } else { ",ended at once" })
                    .put(if available_parallelism() > 0usize { ",cpus" } else { ",none" })).dispose().ignore();
                0
            }''', stdout="3,4,2,polled,cpus")

    def test_output_captures_both_streams_and_the_exit(self):
        # A child writing 1 MiB to each of its standard output and error, the second first, fills one pipe
        # while this process would wait on the other: both are read as they come.
        self.expect('''use std::io::printf;

            use std::buffer::Buffer!;
            use std::io::stdout;
            use std::option::Result;
            use std::process::{Captured!, Command!, Exit};
            fn main() -> i32 {
                let script = "head -c 1048576 /dev/zero >&2; head -c 1048576 /dev/zero; echo out; echo err >&2; exit 3";
                match Command!::new(&(), "sh").arg(&(), "-c").arg(&(), script).output() {
                    Result::Ok(captured) => {
                        var { exit, stdout: from_out, stderr: from_err } = captured;
                        let code = match exit { Exit::Code(c) => c, Exit::Signal(s) => 0i32 - s };
                        let out = from_out.&len();
                        let err = from_err.&len();
                        let success = exit.success();
                        from_out.dispose();
                        from_err.dispose();
                        printf(f"{code} {out} {err} {success}");
                        0
                    },
                    Result::Err(e) => { e.dispose(); 1 },
                }
            }''', stdout="3 1048580 1048580 false")

    def test_commands_take_their_streams_environment_and_directory(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::fs::{mkdir, write};
            use std::io::{File!, stdout};
            use std::option::{Option, Result};
            use std::process::{Captured!, Command!, Exit, Stdio!};
            // What `command` writes to its standard output, its standard error after a `|`.
            fn run(command: Command!) -> Buffer! {
                match command.output() {
                    Result::Ok(captured) => {
                        let { exit, stdout, stderr } = captured;
                        stdout.put("|").put(stderr)
                    },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); Buffer!::new().writef(f"error {errno}") },
                }
            }
            fn main() -> i32 {
                write(&(), "input.txt", Buffer!::new().put("from a file")).ignore();
                mkdir(&(), "sub").ignore();
                write(&(), "sub/marker", Buffer!::new().put("here")).ignore();
                let sh = "sh";
                var out = run(Command!::new(&(), sh).arg(&(), "-c").arg(&(), "printf %s \\"$KURSAL_A$KURSAL_B\\"; printf e >&2")
                    .env(&(), "KURSAL_A", "set").env(&(), "KURSAL_B", "gone").env_remove(&(), "KURSAL_B"));
                out = out.put(",").put(run(Command!::new(&(), "/usr/bin/env").env_clear().env(&(), "ONLY", "1")));
                out = out.put(",").put(run(Command!::new(&(), "cat").arg(&(), "marker").current_dir(&(), "sub")));
                let input = match File!::open_read(&(), "input.txt") { Result::Ok(f) => Stdio!::File.(f), Result::Err(e) => { e.dispose(); Stdio!::Null } };
                out = out.put(",").put(run(Command!::new(&(), "cat").stdin(input)));
                out = out.put(",").put(run(Command!::new(&(), "cat").stdin(Stdio!::Null)));
                out = out.put(",").put(match Command!::new(&(), sh).arg(&(), "-c").arg(&(), "echo hidden").stdout(Stdio!::Null).spawn() {
                    Result::Ok(child) => {
                        var child = child;
                        let held = match child.@take_stdout() {
                            Option::Some(f) => { f.dispose().ignore(); "piped" },
                            Option::None => "null",
                        };
                        child.wait().ignore();
                        Buffer!::new().put(held)
                    },
                    Result::Err(e) => { e.dispose(); Buffer!::new() },
                });
                out = out.put(",").put(run(Command!::new(&(), "true").env(&(), "A=B", "x")));
                out = out.put(",").put(run(Command!::new(&(), "true").current_dir(&(), "no-such-directory")));
                // Into a pipe and out of another: the child reads to the end once this process closes its end.
                match Command!::new(&(), "tr").arg(&(), "a-z").arg(&(), "A-Z").stdin(Stdio!::Pipe).stdout(Stdio!::Pipe).spawn() {
                    Result::Ok(child) => {
                        var child = child;
                        match child.@take_stdin() {
                            Option::Some(w) => {
                                w.output().put("piped").dispose().ignore();
                            },
                            Option::None => (),
                        }
                        var piped = Buffer!::new();
                        match child.@take_stdout() {
                            Option::Some(r) => {
                                var r = r.input();
                                (r.@read_exact(@piped, 100usize)).ignore();
                                match r.finish() {
                                    Result::Ok(rest) => rest.dispose(),
                                    Result::Err(e) => { e.dispose(); () },
                                }
                            },
                            Option::None => (),
                        }
                        child.wait().ignore();
                        out = out.put(",").put(piped);
                    },
                    Result::Err(e) => { e.dispose(); () },
                }
                stdout().put(out).dispose().ignore();
                0
            }''', stdout="set|e,ONLY=1\n|,here|,from a file|,|,null,error 22,error 2,PIPED")

    def test_children_are_killed_and_signalled(self):
        self.expect('''use std::io::printf;

            use std::io::stdout;
            use std::option::Result;
            use std::process::{Command!, Exit, Polled!};
            fn ended(result: Result[Exit, std::io::Error!]) -> i32 {
                match result {
                    Result::Ok(exit) => match exit { Exit::Code(c) => c, Exit::Signal(s) => 100i32 + s },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); 0i32 - errno },
                }
            }
            fn main() -> i32 {
                let killed = match Command!::new(&(), "sleep").arg(&(), "30").spawn() {
                    Result::Ok(child) => {
                        var child = child;
                        let sent = match child.@kill() { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                        let pid = child.&id() > 0i64;
                        if sent && pid { ended(child.wait()) } else { ended(child.wait()) - 1000i32 }
                    },
                    Result::Err(e) => { e.dispose(); 0i32 },
                };
                let terminated = match Command!::new(&(), "sleep").arg(&(), "30").spawn() {
                    Result::Ok(child) => {
                        var child = child;
                        let sent = match child.@signal(15i32) { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                        let bad = match child.@signal(99999i32) { Result::Err(e) => { let errno = e.errno; e.dispose(); errno }, Result::Ok(u) => 0i32 };
                        let code = ended(child.wait());
                        if sent && bad == 22i32 { code } else { 0i32 }
                    },
                    Result::Err(e) => { e.dispose(); 0i32 },
                };
                printf(f"{killed} {terminated}");
                0
            }''', stdout="109 115")

    def test_a_child_is_reaped_only_by_its_wait_whatever_sigchld_the_parent_left(self):
        # A parent that ignores SIGCHLD hands that on through `exec`, and the kernel would then reap
        # children by itself, so a `Child!`'s pid could name another process by the time it is waited
        # for. Start-up sets the default action back: the child ended long ago, and `wait` still finds it.
        def ignore_sigchld() -> None:
            signal.signal(signal.SIGCHLD, signal.SIG_IGN)
        self.expect('''
            use std::io::stdout;
            use std::option::Result;
            use std::process::{Command!, Exit};
            use std::time::{Duration, sleep};
            fn main() -> i32 {
                match Command!::new(&(), "true").spawn() {
                    Result::Ok(child) => {
                        sleep(Duration::from_millis(300u64));
                        match child.wait() {
                            Result::Ok(exit) => match exit { Exit::Code(c) => c, Exit::Signal(s) => 100i32 + s },
                            Result::Err(e) => { let errno = e.errno; e.dispose(); 1000i32 + errno },
                        }
                    },
                    Result::Err(e) => { e.dispose(); 2000i32 },
                }
            }''', preexec=ignore_sigchld)

    # ------------------------------------------------------------ core::marker --

    def test_no_obligation_is_stored_inside_what_it_is_owed_for(self):
        # Each would park an obligation where nothing can reach it to end it (`core::marker`). The first is
        # a box holding the obligation for its own block; the rest hide the same cycle in std's holders.
        for source, message in (
            ("use std::owned::Allocation!;\nuse std::option::Option;\n"
             "struct Leak! { a: Option[exists 'r. Allocation![Leak!, 'r]] }\n",
             "lib.kur:3:8: .*Allocation!\\[Leak!, 'r\\] cannot be stored inside Leak!; break the cycle$"),
            ("use std::owned::{Allocation!, Box!};\nuse std::option::Option;\n"
             "struct W! { a: Option[exists 'r. Allocation![Leak!, 'r]] }\n"
             "struct Leak! { w: Option[Box![W!]] }\n",
             "lib.kur:3:8: .*Allocation!\\[Leak!, 'r\\] cannot be stored inside W!; break the cycle$"),
            ("use std::collections::vec::BoundVec!;\nuse std::option::Option;\n"
             "struct Leak! { v: Option[exists 'k. BoundVec![Leak!, 'static, 'k]] }\n",
             "lib.kur:3:8: .*BoundVec!\\[Leak!, 'static, 'k\\] cannot be stored inside Leak!; break the cycle$"),
            ("use std::owned::BoundBox!;\nuse std::option::Option;\n"
             "struct Leak! { b: Option[exists 'k. BoundBox![Leak!, 'static, 'k]] }\n",
             "lib.kur:3:8: .*BoundBox!\\[Leak!, 'static, 'k\\] cannot be stored inside Leak!; break the cycle$"),
            ("use std::collections::hashmap::BoundMap!;\nuse std::option::Option;\n"
             "struct Leak! { m: Option[exists 'k. BoundMap![u32, Leak!, std::hash::Seed, 'static, 'k]] }\n",
             "lib.kur:3:8: .*BoundMap!\\[u32, Leak!, Seed, 'static, 'k\\] cannot be stored inside Leak!; break the cycle$"),
            ("use std::sync::Guarded!;\nuse std::option::Option;\n"
             "struct Knot! { g: Option[exists 'm. Guarded![Knot!, 'm]] }\n",
             "lib.kur:3:8: .*Guarded!\\[Knot!, Parker, UninitIn!\\['static\\], 'm\\] cannot be stored inside Knot!; break the cycle$"),
            # A closure's environment is a component of its type.
            ("use std::owned::Allocation!;\nuse std::option::Option;\n"
             "struct C! { f: closure[Option[exists 'r. Allocation![C!, 'r]]]() -> () }\n",
             "lib.kur:3:8: .*Allocation!\\[C!, 'r\\] cannot be stored inside C!; break the cycle$"),
            # A marker is followed after substitution, as are a foreach's components.
            ("use std::owned::Allocation!;\nuse std::marker::Ownership;\n"
             "forall T. struct H! { o: Ownership[T] }\n"
             "struct L! { h: H![exists 'r. Allocation![L!, 'r]] }\n",
             "lib.kur:4:8: .*Allocation!\\[L!, 'r\\] cannot be stored inside L!; break the cycle$"),
            ("use std::owned::Allocation!;\nuse std::option::Option;\n"
             "forall T. struct Spread! { f: foreach F of T => Option[F] }\n"
             "struct D! { s: Spread![(u32, exists 'r. Allocation![D!, 'r])] }\n",
             "lib.kur:4:8: .*Allocation!\\[D!, 'r\\] cannot be stored inside D!; break the cycle$"),
            # A fused owner's elements may not owe the type that holds it.
            ("use std::collections::vec::Vec!;\nuse std::owned::Allocation!;\nuse std::option::Option;\n"
             "struct U! { a: Option[exists 'r. Allocation![T!, 'r]] }\n"
             "struct T! { v: Vec![U!] }\n",
             "lib.kur:4:8: .*Allocation!\\[T!, 'r\\] cannot be stored inside U!; break the cycle$"),
        ):
            with self.subTest(source=source):
                self.reject(source + "fn main() -> i32 { 0 }\n", message)

    def test_what_owes_nothing_for_its_holder_is_no_cycle(self):
        # A pointer back to the holder, an obligation for another type, a parameter that holds nothing, and a
        # mutex handle, whose value is owed by its `Guarded!`, not by the handle.
        self.expect("""
            use std::owned::{Allocation!, Box!};
            use std::sync::Mutex;
            use std::option::Option;
            struct Node! { back: *Node!, debt: Option[exists 'r. Allocation![u32, 'r]], next: Option[Box![Node!]] }
            forall T. struct Ph { n: u8 }
            struct L! { p: Ph[Option[exists 'r. Allocation![L!, 'r]]] }
            struct W! { a: Option[exists 'r. Allocation![Leak!, 'r]] }
            struct Leak! { m: Option[exists 'm. Mutex[W!, 'm]] }
            fn main() -> i32 { 0 }
        """)

    def test_an_owner_may_hold_its_own_type(self):
        # A tree: each node owns its children, and nothing it holds is owed for it.
        self.expect("""
            use std::collections::vec::Vec!;
            use std::collections::hashmap::HashMap!;
            use std::owned::Box!;
            use std::option::Option;
            struct Tree! { value: u32, kids: Vec![Tree!] }
            struct Dir! { size: u32, subdirs: HashMap![u32, Dir!] }
            struct Node! { value: u32, next: Option[Box![Node!]] }
            fn sum(t: Tree!) -> u32 {
                let { value, kids } = t;
                var kids = kids;
                var total = value;
                while kids.&len() > 0usize {
                    match kids.@pop() { Option::Some(k) => { total = total + sum(k); }, Option::None => () }
                }
                kids.dispose_with(drop_tree);
                total
            }
            fn drop_tree(t: Tree!) -> () { let n = sum(t); }
            fn length(n: Node!) -> u32 {
                let { value, next } = n;
                match next { Option::Some(b) => 1u32 + length(b.into_value()), Option::None => 1u32 }
            }
            fn main() -> i32 {
                let leaf = Tree!.{ value: 4u32, kids: Vec!::new() };
                var grand = Vec![Tree!]::new();
                grand.@push(leaf);
                var kids = Vec![Tree!]::new();
                kids.@push(Tree!.{ value: 2u32, kids: Vec!::new() });
                kids.@push(Tree!.{ value: 3u32, kids: grand });
                let total = sum(Tree!.{ value: 1u32, kids });
                let tail = Node!.{ value: 2u32, next: Option::None };
                let list = Node!.{ value: 1u32, next: Option::Some.(Box!::new(tail)) };
                (total + length(list)) as i32
            }
        """, status=12)

    def test_text_is_read_while_the_context_holds_its_token(self):
        # A `Read` context may hold its token only while `read` runs, here keeping it in a mutex the
        # rest of the time. `view` reads, and runs its closure, inside `read`: the token is out of the
        # mutex then, so nobody can take it and free the bytes being read.
        self.expect('''use std::io::printf;

            use std::buffer::{Buffer!, BoundBuffer!};
            use std::cap::{Exclusive!, Read, Tag!, Witness!};
            use std::fmt::Write; use std::fmt::writers;
            use std::io::stdout;
            use std::option::Option;
            use std::process::{exit, trap};
            use std::str::Str;
            use std::sync::Mutex;

            forall 'm, 'q, 'k.
            struct Ctx! { lock: Mutex[Option[(Exclusive!['k], BoundBuffer!['static, 'k])], 'm], node: Tag!['m, 'q] }

            // A context holding its token only while `read` runs: the rest of the time
            // the token is in the mutex, for anyone with a node of 'm to take.
            forall 'm, 'q, 'k.
            instance Read[Ctx!['m, 'q, 'k] -> 'k] {
                forall Ret.
                fn read(&cx: Ctx!['m, 'q, 'k], f: closure(&_: Witness!['k]) -> Ret) -> Ret {
                    let (v, held) = cx.lock.lock(&cx.node);
                    match v {
                        Some(pair) => {
                            let (tag, ob) = pair;
                            let out = Read[Exclusive!['k] -> 'k]::read(&tag, f);
                            held.discharge(Option::Some.((tag, ob)));
                            out
                        },
                        None => trap(),
                    }
                }
            }

            // Whether the token is out of the mutex, so nobody else can take it.
            forall 'm, 'r, 'k.
            fn held(lock: Mutex[Option[(Exclusive!['k], BoundBuffer!['static, 'k])], 'm], n: Tag!['m, 'r]) -> (bool, Tag!['m, 'r]) {
                match lock.try_lock(&n) {
                    Some(pair) => { let (v, h) = pair; h.discharge(v); (false, n) },
                    None => (true, n),
                }
            }

            // Whether the token is held while `view` runs `f`, for text and for a
            // slice, and after.
            forall 'm, 'q, 'r, 'k.
            fn probe(&ctx: Ctx!['m, 'q, 'k], s: Str['k], slice: std::slice::Slice[u8, 'k], lock: Mutex[Option[(Exclusive!['k], BoundBuffer!['static, 'k])], 'm], n: Tag!['m, 'r]) -> (bool, bool, bool, Tag!['m, 'r]) {
                let (in_str, n) = s.view(&ctx, |&a| held(lock, n));
                let (in_slice, n) = slice.view(&ctx, |&a| held(lock, n));
                let (after, n) = held(lock, n);
                (in_str, in_slice, after, n)
            }

            fn main() -> i32 {
                let b = Buffer!::new().put("text");
                let exists 'k. (tag, slice, ob) = b.bind();
                let s = slice.as_str();
                let exists 'm. (lock, owner, guarded) = std::sync::mutex(Option::Some.((tag, ob)));
                let exists 'q, 'r. (n1, n2, sp) = owner.split();
                let ctx = Ctx!.{ lock, node: n1 };
                let (in_str, in_slice, after, n2) = probe(&ctx, s, slice, lock, n2);
                printf(f"{in_str} {in_slice} {after}");
                exit(0i32)
            }''', stdout="true true false")

    def test_arena_vec_reads_its_element_while_the_context_holds_its_token(self):
        # A `Read` context may give up its token as soon as `read` returns. This one keeps it in a mutex
        # and, the moment each `read` ends, adds 100 to element 0 through a `Ref` to it, as whoever took the
        # token next could.
        # `get` and `at` read the header and the element inside one `read`, so each sees the element as
        # it was before its own read ended: 5, then 105.
        self.expect('''use std::io::printf;

            use std::arena::Domain!;
            use std::cap::{Exclusive!, Read, Tag!, Witness!};
            use std::collections::arena_vec::ArenaVec;
            use std::mem::Ref;
            use std::option::Option;
            use std::process::{exit, trap};
            use std::sync::Mutex;

            forall 'm, 'q, 'k.
            struct Ctx! { lock: Mutex[Option[Exclusive!['k]], 'm], node: Tag!['m, 'q], slot: Ref[u32, 'k] }

            forall 'm, 'q, 'k.
            instance Read[Ctx!['m, 'q, 'k] -> 'k] {
                forall Ret.
                fn read(&cx: Ctx!['m, 'q, 'k], f: closure(&_: Witness!['k]) -> Ret) -> Ret {
                    let (v, held) = cx.lock.lock(&cx.node);
                    match v {
                        Some(tag) => {
                            var tag = tag;
                            let out = Read[Exclusive!['k] -> 'k]::read(&tag, f);
                            // The read is over: whoever holds the token may write.
                            let now = cx.slot.replace(@tag, 0u32);
                            let zero = cx.slot.replace(@tag, now + 100u32);
                            held.discharge(Option::Some.(tag));
                            out
                        },
                        None => trap(),
                    }
                }
            }

            fn main() -> i32 {
                var exists 'k. d = Domain!::new(std::process::hash_seed());
                let vec: ArenaVec[u32, 'k] = ArenaVec::one(@d, 5u32);
                let slot = match vec.get_ref(&d, 0usize) { Option::Some(r) => r, Option::None => trap() };
                let { tag, arena, seed } = d;
                let exists 'm. (lock, owner, guarded) = std::sync::mutex(Option::Some.(tag));
                let exists 'q, 'r. (n1, n2, sp) = owner.split();
                let ctx = Ctx!.{ lock, node: n1, slot };
                let got = match vec.get(&ctx, 0usize) { Option::Some(x) => x, Option::None => 0u32 };
                let then = vec.at(&ctx, 0usize);
                printf(f"{got} {then}");
                exit(0i32)
            }''', stdout="5 105")

    def test_a_nul_in_an_environment_change_fails_the_spawn(self):
        # A NUL would end a name or value early and start a change of its own in the bytes `spawn`
        # hands the C runtime: `x`, NUL, `sB` would set B and swallow the `env_remove` after it.
        self.expect('''use std::io::printf;

            use std::io::stdout;
            use std::option::Result;
            use std::process::{Command!, Exit};
            fn run(c: Command!) -> i32 {
                match c.spawn() {
                    Result::Ok(child) => match child.wait() {
                        Result::Ok(exit) => match exit { Exit::Code(c) => c, Exit::Signal(s) => 100i32 + s },
                        Result::Err(e) => { let errno = e.errno; e.dispose(); 1000i32 + errno },
                    },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); 0i32 - errno },
                }
            }
            fn main() -> i32 {
                let value = run(Command!::new(&(), "true").env(&(), "A", "x\\x00sB").env_remove(&(), "C"));
                let removed = run(Command!::new(&(), "true").env_remove(&(), "C\\x00sB"));
                let cleared = run(Command!::new(&(), "true").env(&(), "A\\x00", "x").env_clear().env(&(), "A", "x"));
                printf(f"{value} {removed} {cleared}");
                0
            }''', stdout="-22 -22 0")

    def test_errors_describe_themselves(self):
        self.expect('''use std::io::printf;

            use std::io::{Error!, ErrorKind, File!, stdout};
            use std::option::Result;
            fn kind_of(errno: i32) -> ErrorKind {
                let e = Error!.{ errno };
                let kind = e.&kind();
                e.dispose();
                kind
            }
            fn found(kind: ErrorKind) -> bool { match kind { ErrorKind::NotFound => true, _ => false } }
            fn denied(kind: ErrorKind) -> bool { match kind { ErrorKind::PermissionDenied => true, _ => false } }
            fn present(kind: ErrorKind) -> bool { match kind { ErrorKind::AlreadyExists => true, _ => false } }
            fn other(kind: ErrorKind) -> bool { match kind { ErrorKind::Other => true, _ => false } }
            fn main() -> i32 {
                match File!::open_read(&(), "no-such-file") {
                    Result::Ok(f) => { f.dispose().ignore(); 1 },
                    Result::Err(e) => {
                        let kinds = found(e.&kind()) && denied(kind_of(13i32)) && present(kind_of(17i32))
                            && other(kind_of(9999i32));
                        var message = e.&message();
                        let n = message.&len();
                        printf(f"{&e}; {n} {kinds}");
                        message.dispose();
                        e.dispose();
                        0
                    },
                }
            }''', stdout="No such file or directory (error 2); 25 true")

    def test_an_error_formats_without_allocating(self):
        # Writing an error reads its description into the formatting frame: 1000 writes into a
        # buffer that has room make no allocation.
        self.expect('''
            use std::fmt::Write; use std::fmt::writers;
            use std::io::File!;
            use std::option::Result;
            use std::buffer::Buffer!;
            extern "C" fn probe_allocations() -> u64;
            fn main() -> i32 {
                match File!::open_read(&(), "no-such-file") {
                    Result::Ok(f) => { f.dispose().ignore(); 1 },
                    Result::Err(e) => {
                        var out = Buffer!::with_capacity(65536usize);
                        let before = unsafe probe_allocations();
                        var i = 0u32;
                        while i < 1000u32 {
                            out = out.writef(f"{&e}\\n");
                            i = i + 1u32;
                        }
                        let made = unsafe probe_allocations() - before;
                        let n = out.&len();
                        out.dispose();
                        e.dispose();
                        if made != 0u64 { 2 } else if n != 36000usize { 3 } else { 0 }
                    },
                }
            }''', counted=True)

    # ------------------------------------------------------------------ time --

    def test_sleep_waits_for_its_duration(self):
        self.expect('''
            use std::time::{Duration, Instant, sleep};
            fn main() -> i32 {
                let start = Instant::now();
                sleep(Duration::from_millis(20u64));
                let slept = start.elapsed();
                let d = Duration::from_secs(18446744073709551615u64);
                if slept.as_millis() >= 20u64 && Duration::from_nanos(1500000000u64).as_secs() == 1u64
                    && d.as_nanos() == 18446744073709551615u64 { 0 } else { 1 }
            }''')

    def test_durations_and_instants_add_subtract_and_compare(self):
        self.expect('''
            use std::time::{Duration, Instant};
            use std::cmp::{Ord, max, min};
            use std::cmp::Eq;
            fn main() -> i32 {
                let second = Duration::from_secs(1u64);
                let half = Duration::from_millis(500u64);
                let most = Duration::from_nanos(18446744073709551615u64);
                let sums = second.add(half).as_millis() == 1500u64 && second.sub(half).as_millis() == 500u64
                    && half.sub(second).is_zero() && half.mul(3u64).as_millis() == 1500u64
                    && most.add(second).as_nanos() == 18446744073709551615u64 && most.mul(2u64).as_nanos() == 18446744073709551615u64;
                let order = Ord[Duration, Duration, ()]::cmp(&(), &half, &second);
                let nanos = Duration::from_nanos(500000000u64);
                let same = Eq[Duration, Duration, ()]::eq(&(), &half, &nanos);
                let compared = order.is_lt() && same && max(half, second).as_secs() == 1u64 && min(half, second).as_millis() == 500u64;
                let start = Instant::now();
                let later = start.add(second);
                let before = Ord[Instant, Instant, ()]::cmp(&(), &start, &later);
                let instants = later.since(start).as_secs() == 1u64 && start.since(later).is_zero() && before.is_lt()
                    && start.elapsed().as_secs() < 60u64;
                if sums && compared && instants { 0 } else { 1 }
            }''')

    def test_a_package_on_core_alone_has_durations_and_sorting(self):
        # `Duration` needs no clock and the block sorts no allocator: both are `core`'s, with no runtime.
        result = self.run_program('''
            use core::cmp::Ord;
            use core::sort::{sort_stable_at, sort_unstable_at};
            use core::time::Duration;
            fn main() -> i32 {
                let block = unsafe core::mem::alloca[(u32, u32, u32, u32)]();
                let scratch = unsafe core::mem::alloca[(u32, u32, u32, u32)]();
                unsafe *block = (4u32, 1u32, 3u32, 2u32);
                unsafe sort_unstable_at(unsafe (block as *u32), 4usize, &|&a: u32, &b: u32| Ord[u32, u32, ()]::cmp(&(), &a, &b));
                let (a, b, c, d) = unsafe *block;
                unsafe *block = (1u32, 4u32, 2u32, 3u32);
                unsafe sort_stable_at(&(), unsafe (block as *u32), unsafe (scratch as *u32), 4usize,
                    &|&cx: (), x: u32, y: u32| Ord[u32, u32, ()]::cmp(&cx, &y, &x));
                let (e, f, g, h) = unsafe *block;
                let span = Duration::from_secs(1u64).add(Duration::from_millis(500u64)).mul(2u64);
                if a == 1u32 && b == 2u32 && c == 3u32 && d == 4u32 && e == 4u32 && f == 3u32 && g == 2u32 && h == 1u32
                    && span.as_millis() == 3000u64 { 7 } else { 1 }
            }''', deps=("core",))
        self.assertEqual(result.returncode, 7, result.stderr)

    def test_core_gives_float_digits_radix_writing_and_float_conversion(self):
        # The mechanism under `Format` and `Parse` for numbers, for layouts and grammars of other code.
        self.expect('''
            use std::buffer::Buffer!;
            use std::cursor::Cursor;
            use core::dtoa::{Decimal, shortest_f32, shortest_f64};
            use core::atof::{Spelling, nearest_f32, nearest_f64};
            use std::fmt::{Write, write_u64_radix}; use std::fmt::writers;
            use std::io::stdout;
            use std::option::Option;
            fn digits(d: Option[Decimal]) -> (u64, u32, i32) {
                match d {
                    Some(decimal) => (decimal.digits(), decimal.count(), decimal.point()),
                    None => (0u64, 0u32, 0i32),
                }
            }
            fn main() {
                let out = Buffer!::new();
                let out = write_u64_radix(out, 255u64, 16u32, false).put(" ");
                let out = write_u64_radix(out, 255u64, 16u32, true).put(" ");
                let out = write_u64_radix(out, 5u64, 2u32, false).put(" ");
                let out = write_u64_radix(out, 0u64, 8u32, false).put(" ");
                let out = write_u64_radix(out, 35u64, 36u32, false).put(" ");
                let out = write_u64_radix(out, 18446744073709551615u64, 2u32, false).put("\\n");
                let (a, b, c) = digits(shortest_f64(0.1));
                let (d, e, f) = digits(shortest_f64(-1.5e300));
                let (g, h, i) = digits(shortest_f32(0.1f32));
                let none = shortest_f64(0.0).is_none() && shortest_f64(1.0 / 0.0).is_none() && shortest_f32(0.0f32).is_none();
                let out = out.put(a).put(" ").put(b).put(" ").put(c).put(" ").put(d).put(" ").put(e).put(" ").put(f).put(" ")
                    .put(g).put(" ").put(h).put(" ").put(i).put(" ").put(none).put("\\n");
                // TOML-like `1_234.5e1`: the parser finds the digits, then converts them.
                let src = Cursor::new("1234.5e1");
                let x = nearest_f64(&(), &src, Spelling.{ int_start: 0usize, int_end: 4usize, frac_start: 5usize, frac_end: 6usize, exponent: 1i64 });
                let y = nearest_f32(&(), &src, Spelling.{ int_start: 0usize, int_end: 0usize, frac_start: 5usize, frac_end: 6usize, exponent: -50i64 });
                let big = nearest_f64(&(), &src, Spelling.{ int_start: 0usize, int_end: 4usize, frac_start: 0usize, frac_end: 0usize, exponent: 400i64 });
                let bad = nearest_f64(&(), &src, Spelling.{ int_start: 0usize, int_end: 5usize, frac_start: 0usize, frac_end: 0usize, exponent: 0i64 }).is_none()
                    && nearest_f64(&(), &src, Spelling.{ int_start: 3usize, int_end: 1usize, frac_start: 0usize, frac_end: 0usize, exponent: 0i64 }).is_none();
                let zero = 0.0;
                let out = out.put(x.unwrap_or(zero)).put(" ").put(y.unwrap_or(1.0f32)).put(" ").put(big.unwrap_or(zero)).put(" ").put(bad);
                stdout().put(out.put("\\n")).dispose().ignore();
            }''', stdout="ff FF 101 0 z " + "1" * 64 + "\n1 1 0 15 2 301 1 1 0 true\n12345 0 inf true\n",
           deps=("std", "core"))

    def test_every_errno_kind_reads_as_its_kind(self):
        # The kinds are libc's named numbers on both sides, so `ErrorKind`'s order is std's own.
        import errno
        kinds = (("NotFound", errno.ENOENT), ("PermissionDenied", errno.EACCES), ("PermissionDenied", errno.EPERM),
                 ("AlreadyExists", errno.EEXIST), ("IsADirectory", errno.EISDIR), ("NotADirectory", errno.ENOTDIR),
                 ("DirectoryNotEmpty", errno.ENOTEMPTY), ("InvalidInput", errno.EINVAL), ("BrokenPipe", errno.EPIPE),
                 ("Interrupted", errno.EINTR), ("WouldBlock", errno.EAGAIN), ("TimedOut", errno.ETIMEDOUT),
                 ("Busy", errno.EBUSY), ("StorageFull", errno.ENOSPC), ("OutOfMemory", errno.ENOMEM),
                 ("Unsupported", errno.ENOSYS), ("Unsupported", errno.ENOTSUP), ("Other", errno.EIO), ("Other", 0))
        checks = " && ".join(f"is_{k}(kind_of({n}i32))" for k, n in kinds)
        matchers = "".join(f"fn is_{k}(k: ErrorKind) -> bool {{ match k {{ ErrorKind::{k} => true, _ => false }} }}\n"
                           for k in sorted({k for k, _ in kinds}))
        self.expect(matchers + '''
            use std::io::{Error!, ErrorKind};
            fn kind_of(errno: i32) -> ErrorKind {
                let e = Error!.{ errno };
                let kind = e.&kind();
                e.dispose();
                kind
            }
            fn main() -> i32 { if ''' + checks + ''' { 0 } else { 1 } }''')

    def test_options_results_orders_and_units_compare_and_hash(self):
        """`Eq` and `Hash` for every enum in core, each payload lent where it lies, so a linear one works;
        `Ord` for `Order` and `()`, and none for `Option` or `Result`."""
        self.expect('''
            use std::buffer::Buffer!;
            use std::cmp::{Eq, Ord, Order};
            use std::fmt::Write; use std::fmt::writers;
            use std::hash::{Seed, key_hash};
            use std::option::{Option, Result};
            fn h(o: Option[u32]) -> u64 { key_hash(&(), &o, &(Seed::new(1u64, 2u64))) }
            fn end(o: Option[Buffer!]) {
                match o {
                    Some(b) => b.dispose(),
                    None => (),
                }
            }
            fn main() -> i32 {
                let some = Option::Some.(3u32);
                let other = Option::Some.(4u32);
                let none: Option[u32] = Option::None;
                let options = Eq[Option[u32], Option[u32], ()]::eq(&(), &some, &some)
                    && !Eq[Option[u32], Option[u32], ()]::eq(&(), &some, &other)
                    && !Eq[Option[u32], Option[u32], ()]::eq(&(), &some, &none)
                    && Eq[Option[u32], Option[u32], ()]::eq(&(), &none, &none)
                    && h(some) == h(Option::Some.(3u32)) && h(some) != h(other) && h(some) != h(none);
                let ok: Result[u32, bool] = Result::Ok.(1u32);
                let err: Result[u32, bool] = Result::Err.(true);
                let results = Eq[Result[u32, bool], Result[u32, bool], ()]::eq(&(), &ok, &ok)
                    && !Eq[Result[u32, bool], Result[u32, bool], ()]::eq(&(), &ok, &err)
                    && Eq[Result[u32, bool], Result[u32, bool], ()]::eq(&(), &err, &err)
                    && key_hash(&(), &ok, &(Seed::new(1u64, 2u64))) != key_hash(&(), &err, &(Seed::new(1u64, 2u64)));
                let less = Order::Less;
                let orders = Ord[Order, Order, ()]::cmp(&(), &less, &(Order::Greater)).is_lt()
                    && Eq[Order, Order, ()]::eq(&(), &less, &(Order::Less))
                    && Ord[(), (), ()]::cmp(&(), &(), &()).is_eq() && Eq[(), (), ()]::eq(&(), &(), &());
                let a = Option::Some.(Buffer!::new().put("text"));
                let b = Option::Some.(Buffer!::new().put("text"));
                let linear = Eq[Option[Buffer!], Option[Buffer!], ()]::eq(&(), &a, &b)
                    && key_hash(&(), &a, &(Seed::new(1u64, 2u64))) == key_hash(&(), &b, &(Seed::new(1u64, 2u64)));
                end(a);
                end(b);
                if options && results && orders && linear { 0 } else { 1 }
            }''')

    def test_option_and_result_have_no_order(self):
        for ty in ("Option[u32]", "Result[u32, u32]"):
            with self.subTest(ty=ty):
                self.reject(f'''
                    use std::cmp::Ord;
                    use std::option::{{Option, Result}};
                    fn f(a: {ty}, b: {ty}) -> bool {{ Ord[{ty}, {ty}, ()]::cmp(&(), &a, &b).is_lt() }}
                    fn main() -> i32 {{ 0 }}''',
                            "no instance")

    def test_arrays_of_linear_elements_compare_and_hash_in_place(self):
        """An array's `Eq`, `Ord` and `Hash` lend each element where it lies: one of `Buffer!`s, which are not
        `Copy`, works."""
        self.expect('''
            use std::array::Array!;
            use std::buffer::Buffer!;
            use std::cmp::{Eq, Ord};
            use std::fmt::Write; use std::fmt::writers;
            use std::hash::{Seed, key_hash};
            use std::mem::alloca;
            fn ends(a: Array![Buffer!]) {
                let (p, n) = unsafe a.into_parts_unchecked();
                (unsafe *p).dispose();
            }
            fn main() -> i32 {
                let px = unsafe alloca[Buffer!]();
                unsafe *px = Buffer!::new().put("b");
                let py = unsafe alloca[Buffer!]();
                unsafe *py = Buffer!::new().put("b");
                let pz = unsafe alloca[Buffer!]();
                unsafe *pz = Buffer!::new().put("c");
                let x = unsafe Array!::from_parts(px, 1usize);
                let y = unsafe Array!::from_parts(py, 1usize);
                let z = unsafe Array!::from_parts(pz, 1usize);
                let seed = Seed::new(5u64, 6u64);
                let ok = Eq[Array![Buffer!], Array![Buffer!], ()]::eq(&(), &x, &y)
                    && !Eq[Array![Buffer!], Array![Buffer!], ()]::eq(&(), &x, &z)
                    && Ord[Array![Buffer!], Array![Buffer!], ()]::cmp(&(), &x, &z).is_lt()
                    && key_hash(&(), &x, &seed) == key_hash(&(), &y, &seed)
                    && key_hash(&(), &x, &seed) != key_hash(&(), &z, &seed);
                ends(x);
                ends(y);
                ends(z);
                if ok { 0 } else { 1 }
            }''')

    def test_instant_reads_the_monotonic_clock_through_the_c_library(self):
        # `Instant::now` reads CLOCK_MONOTONIC through time.c, which names the host's clock, so no clock
        # number (Linux's 1, FreeBSD's 4, macOS's 6) is written in Kursal: the time between two readings
        # around a sleep is the sleep's at least, and no more than the whole run's.
        started = time.monotonic_ns()
        result = self.run_program('''use std::io::printf;

            use std::time::{Duration, Instant, sleep};
            use std::io::stdout;
            fn main() -> i32 {
                let start = Instant::now();
                sleep(Duration::from_millis(30u64));
                let elapsed = Instant::now().since(start).as_nanos();
                printf(f"{elapsed}");
                0
            }''')
        whole = time.monotonic_ns() - started
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        self.assertTrue(30_000_000 <= int(result.stdout) <= whole, (result.stdout, whole))
        self.assertFalse("clock_gettime" in (LIB / "std/time.kur").read_text(), "std::time names a clock itself")

    @unittest.skipUnless(hasattr(os, "sched_setaffinity"), "this system cannot set a process's affinity")
    def test_available_parallelism_counts_the_processors_of_the_affinity_mask(self):
        # Allowed to run on one processor (`taskset -c 0`), the process can run one thread at a time.
        def one_processor() -> None:
            os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        self.expect('''
            use std::process::available_parallelism;
            fn main() -> i32 {
                available_parallelism() as i32
            }''', status=1, preexec=one_processor)

    def test_current_exe_is_the_program_resolved(self):
        # The executable the program runs from, absolute and past every symbolic link (macOS's
        # temporary directory is under one), wherever it was started from.
        result = self.run_program('''
            use std::option::Result;
            use std::process::current_exe;
            use std::io::printf;
            fn main() -> i32 {
                match current_exe() {
                    Result::Ok(path) => { printf(f"{&path}"); path.dispose(); 0 },
                    Result::Err(e) => { e.dispose(); 1 },
                }
            }''')
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        root = re.escape(os.path.realpath(tempfile.gettempdir()))
        self.assertRegex(result.stdout, rf"^{root}/kursal-std-[^/]+/main$")

    # -------------------------------------------------------------------- io --

    def test_reading_a_directory_is_an_error(self):
        self.expect('''
            use std::option::Result;
            use std::io::File!;
use std::fmt::Write;
            fn main() -> i32 {
                match File!::open_read(&(), ".") {
                    Result::Err(code) => { code.dispose(); 1 },
                    Result::Ok(file) => match file.input().read_to_end() {
                        Result::Ok(contents) => { contents.dispose(); 2 },
                        Result::Err(e) => { let errno = e.errno; e.dispose(); if errno == 21i32 { 0 } else { 3 } },
                    },
                }
            }''')

    def test_files_that_are_not_regular_are_read_to_their_end(self):
        # A pipe (/dev/stdin fed by one) and a device (/dev/null) have no size to read by: `fs::read` and
        # `Input!::read_to_end` read them until they end. A regular file is read whole, a directory is
        # EISDIR.
        text = "line\n" * 20000
        self.expect('''use std::io::printf;

            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::fs::{read, write};
            use std::io::{Error!, File!, stdout};
            use std::option::Result;
            fn length(r: Result[Buffer!, Error!]) -> i32 {
                match r {
                    Result::Ok(b) => { var b = b; let n = b.&len(); b.dispose(); n as i32 },
                    Result::Err(e) => { let errno = e.errno; e.dispose(); 0i32 - errno },
                }
            }
            fn main() -> i32 {
                let none = length(read(&(), "/dev/null"));
                let directory = length(read(&(), "."));
                let written = match write(&(), "file.txt", Buffer!::new().put("12345")) { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                let regular = length(read(&(), "file.txt"));
                let piped = match File!::open_read(&(), "/dev/stdin") {
                    Result::Ok(file) => length(file.input().read_to_end()),
                    Result::Err(e) => { let errno = e.errno; e.dispose(); 0i32 - errno },
                };
                printf(f"{none} {directory} {regular} {piped}");
                if written { 0 } else { 1 }
            }''', stdout=f"0 -21 5 {len(text)}", stdin=text)

    def test_path_exists_tells_absence_from_failure(self):
        # A missing name and a path through a file are absent; a directory that cannot be searched says
        # nothing, and is the error (EACCES), unless permissions do not bind this user.
        with tempfile.TemporaryDirectory(prefix="kursal-exists-") as base:
            locked = Path(base) / "locked"
            locked.mkdir()
            (Path(base) / "file").write_text("")
            locked.chmod(0o000)
            try:
                self.expect(f'''
                    use std::fs::path_exists;
                    use std::io::Error!;
                    use std::option::Result;
                    fn holds(r: Result[bool, Error!], otherwise: bool) -> bool {{
                        match r {{
                            Result::Ok(answer) => answer,
                            Result::Err(e) => {{ e.dispose(); otherwise }},
                        }}
                    }}
                    fn main() -> i32 {{
                        let found = path_exists(&(), "{base}/file");
                        let missing = path_exists(&(), "{base}/missing");
                        let through_a_file = path_exists(&(), "{base}/file/inner");
                        let found = holds(found, false);
                        let missing = holds(missing, true);
                        let through_a_file = holds(through_a_file, true);
                        if !found || missing || through_a_file {{
                            return 1;
                        }}
                        match path_exists(&(), "{base}/locked/inner") {{
                            Result::Ok(found) => 0,
                            Result::Err(e) => {{ let errno = e.errno; e.dispose(); errno }},
                        }}
                    }}''', status=0 if os.geteuid() == 0 else 13)
            finally:
                locked.chmod(0o755)

    def test_input_reads_a_file(self):
        # An `Input!` over a file: `read` and `read_exact` hand out the bytes `read_line` read ahead before
        # they read more, and `read_to_end` returns the rest and closes the file; `finish` closes it and
        # hands back what was read ahead and not returned. At the end `read_line` is `None` and `read` 0. A
        # directory is EISDIR, and the buffer stays as it was.
        self.expect_program(*IO_PROGRAMS["input over a file"])

    def test_input_reads_a_file_to_its_end_without_reading_ahead(self):
        # `read_to_end` of a file sizes its buffer by the file, reads it with one `read(2)` and finds the end
        # with another, and never makes the 64 KiB buffer `read_line` reads ahead into.
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write;
            use std::fs::write;
            use std::io::File!;
            use std::option::Result;
            use std::process::trap;
            extern "C" fn probe_allocated() -> u64;
            extern "C" fn probe_reads() -> u64;
            fn main() -> i32 {
                var text = Buffer!::new();
                var i = 0usize;
                while i < 20000usize {
                    text = text.write_byte(b'a');
                    i = i + 1usize;
                }
                write(&(), "big.txt", text).ignore();
                let allocated = unsafe probe_allocated();
                let reads = unsafe probe_reads();
                let input = match File!::open_read(&(), "big.txt") { Result::Ok(f) => f.input(), Result::Err(e) => trap(), };
                let n = match input.read_to_end() {
                    Result::Ok(all) => { var all = all; let n = all.&len(); all.dispose(); n },
                    Result::Err(e) => { e.dispose(); 0usize },
                };
                let allocated = unsafe probe_allocated() - allocated;
                let reads = unsafe probe_reads() - reads;
                if n != 20000usize { 1 } else if allocated >= 65536u64 { 2 } else if reads != 2u64 { 3 } else { 0 }
            }''', counted=True)

    @unittest.skipUnless(HAS_DEV_FULL, "this system has no /dev/full")
    def test_output_writes_a_file(self):
        # An `Output!` over a file: what is put and written, and the bytes of a large buffer, written where
        # they lie, all in order; `finish` closes the file. A failed write is the error `finish` reports,
        # for a small write gathered and for a large one alike.
        self.expect_program(*IO_PROGRAMS["output over a file"])

    def test_print_and_eprint_write_to_stdout_and_stderr(self):
        result = self.run_program('''
            use std::arena::Domain!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::{eprint, print, stderr, stdout};
            use std::str::Str;
            fn main() {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                var cx = cx;
                print("a").ignore();
                stdout().write(&(), "b").dispose().ignore();
                stdout().put(Buffer!::new().put("c")).dispose().ignore();
                stdout().write(&cx, Str::from_static(&cx, "d")).dispose().ignore();
                eprint("A").ignore();
                stderr().write(&(), "B").dispose().ignore();
                stderr().put(Buffer!::new().put("C")).dispose().ignore();
                stderr().write(&cx, Str::from_static(&cx, "D")).dispose().ignore();
                cx.dispose();
            }''')
        self.assertEqual((result.stdout, result.stderr, result.returncode), ("abcd", "ABCD", 0))

    def test_put_takes_every_formatted_type_into_stdout_and_a_buffer(self):
        # Each type `Format` covers, put straight into stdout, and into a buffer that is put there.
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::{Error!, File!, stdout};
            use std::option::Result;
            fn error() -> Error! {
                match File!::open_read(&(), "/nonexistent/kursal") {
                    Result::Ok(f) => {
                        f.dispose().ignore();
                        Error!::io()
                    },
                    Result::Err(e) => e,
                }
            }
            fn main() {
                stdout().put("str ").put(1u8).put(" ").put(2u16).put(" ").put(3u32).put(" ").put(4u64).put(" ")
                    .put(5usize).put(" ").put(-6i8).put(" ").put(-7i16).put(" ").put(-8i32).put(" ").put(-9i64).put(" ")
                    .put(-10isize).put(" ").put(0.1f32).put(" ").put(2.5f64).put(" ").put(true).put(" ")
                    .put(Buffer!::new().put("buf")).put(" ").put(error()).put("\n").dispose().ignore();
                stdout().put(Buffer!::new().put("str ").put(1u8).put(" ").put(2u16).put(" ").put(3u32).put(" ").put(4u64).put(" ")
                    .put(5usize).put(" ").put(-6i8).put(" ").put(-7i16).put(" ").put(-8i32).put(" ").put(-9i64).put(" ")
                    .put(-10isize).put(" ").put(0.1f32).put(" ").put(2.5f64).put(" ").put(false).put(" ")
                    .put(Buffer!::new().put("buf")).put(" ").put(error()).put("\n")).dispose().ignore();
            }''', stdout="str 1 2 3 4 5 -6 -7 -8 -9 -10 0.1 2.5 true buf No such file or directory (error 2)\n"
                         "str 1 2 3 4 5 -6 -7 -8 -9 -10 0.1 2.5 false buf No such file or directory (error 2)\n")

    def test_every_writer_takes_put_and_write(self):
        # `put` and `write`, the methods of every writer, on each writer of the library.
        self.expect('''
            use std::arena::Domain!;
            use std::buffer::Buffer!;
            use std::fmt::{CountingWriter, FixedWriter!, Write}; use std::fmt::writers;
            use std::io::stdout;
            use std::option::Result;
            use std::str::Str;
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                var cx = cx;
                let word = Str::from_static(&cx, "text");
                let printed = match stdout().put("output ").put(1u8).put(" ").write(&cx, word).put("\n").dispose() { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                stdout().put(Buffer!::new().put("buffer ").put(2u16).put(" ").write(&(), "static").put("\n")).dispose().ignore();
                let (fixed, status) = FixedWriter!::new(9usize).put("fixed ").put(345u32).write(&(), "dropped").finish();
                let full = match status {
                    Result::Ok(nothing) => false,
                    Result::Err(e) => true,
                };
                stdout().put(fixed.put("\n")).dispose().ignore();
                let { count } = CountingWriter::new().put("count ").put(-12i32).write(&(), "xyz");
                let out = Buffer!::new().put("reading ").put(true).put(" ").write(&(), "x");
                stdout().put(out.put(" ").write(&cx, word).put("\n")).dispose().ignore();
                cx.dispose();
                if printed && full && count == 12usize { 0 } else { 1 }
            }''', stdout="output 1 text\nbuffer 2 static\nfixed 345\nreading true x text\n")

    def test_one_write_of_an_output_never_mixes_with_another_threads(self):
        # Two threads print lines into the same pipe, each line gathered in a buffer and written in one
        # call; the C library locks the stream for that call, so no line lands inside another. An
        # `Output!` holds no lock between calls: one may move to another thread and print there, and a
        # thread holding one may print again.
        result = self.run_program('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::{print, stdout};
            use std::option::Result;
            use std::process::trap;
            use std::thread;
            fn lines(open: u8, close: u8) {
                var i = 0u32;
                while i < 3000u32 {
                    stdout().put(Buffer!::new().writef(f"{open} {i}|{i} {close}\\n")).dispose().ignore();
                    i = i + 1;
                }
            }
            fn main() -> i32 {
                let other = match thread::spawn(|| -> () { lines(1u8, 2u8) }) {
                    Result::Err(failed) => {
                        let (f, error) = failed;
                        f();
                        trap()
                    },
                    Result::Ok(t) => t,
                };
                lines(3u8, 4u8);
                other.join();
                let moved = stdout().put("moved ");
                let mover = match thread::spawn(|| -> () { moved.put("away\\n").dispose().ignore(); }) {
                    Result::Err(failed) => {
                        let (f, error) = failed;
                        f();
                        trap()
                    },
                    Result::Ok(t) => t,
                };
                mover.join();
                let held = stdout().put("held ");
                print("inner ").ignore();
                held.put("end\\n").dispose().ignore();
                0
            }''')
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        *body, moved, last = result.stdout.split("\n")[:-1]
        self.assertEqual(moved, "moved away")
        self.assertEqual(last, "held inner end")
        self.assertEqual(len(body), 6000)
        for line in body:
            self.assertRegex(line, r"^(1 (\d+)\|\2 2|3 (\d+)\|\3 4)$")

    def test_a_static_placeholder_is_written_as_text_is(self):
        # No `Format` instance takes a `Str['static]`: an f-string writes one with `write_static`, as it writes
        # its literal text, here into writers a generic function knows only by `Write`, and lent.
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::{Format, Write}; use std::fmt::writers;
            use std::io::stdout;
            use std::str::Str;
            forall W where Write[W].
            fn label(out: W, name: Str['static]) -> W {
                let open = "<";
                out.writef(f"{open}{name}>")
            }
            forall T, W where Format[T, W, ()], Write[W], Copy[T].
            fn twice(out: W, x: T) -> W {
                let sep: Str['static] = ", ";
                out.writef(f" {x}{sep}{x}")
            }
            fn main() {
                var lent = " lent";
                let out = twice(label(Buffer!::new(), "tag"), 7u32);
                stdout().put(out.writef(f"{&lent}\n")).dispose().ignore();
            }''', stdout="<tag> 7, 7 lent\n")

    def test_static_text_formats_under_unit(self):
        # `()` reads 'static (`Read[() -> 'static]`), so a literal formats where `.write(out)` lends it.
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::{Format, Write}; use std::fmt::writers;
            use std::io::stdout;
            forall T, W where Format[T, W, ()], Write[W], Copy[T].
            fn show(out: W, x: T) -> W {
                out.writef(f"{x}")
            }
            fn main() {
                stdout().put(show(Buffer!::new(), "text\\n")).dispose().ignore();
            }''', stdout="text\n")

    def test_branded_text_formats_through_the_lent_context(self):
        # `Format[Str['t], W, C]`: text reads through the capability `.write(&cx, out)`
        # lends, an open buffer's `Exclusive!` or a domain, whether it views a byte slice or a literal.
        self.expect('''
            use std::arena::Domain!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::io::stdout;
            use std::str::Str;
            fn main() {
                var exists 'b. (tag, bytes, open) = Buffer!::new().put(42u32).bind();
                let digits = bytes.as_str();
                var text = Buffer!::new().writef_with(&tag, f"[{digits}]");
                open.discharge(tag).dispose();
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let zs = (cx.arena.@alloc_slice(@cx.tag, 3usize, b'z')).as_str();
                let planted = Str::from_static(&cx, "planted");
                let line = Buffer!::new().writef_with(&cx, f"{&text} {zs} {planted}\n");
                text.dispose();
                stdout().put(line).dispose().ignore();
                cx.dispose();
            }''', stdout="[42] zzz planted\n")

    @unittest.skipUnless(HAS_DEV_FULL, "this system has no /dev/full")
    def test_print_reports_a_failed_write(self):
        with open("/dev/full", "w") as full:
            result = self.run_program('''
                use std::io::print;
                use std::option::Result;
                fn main() -> i32 {
                    match print("lost") {
                        Result::Ok(nothing) => 1,
                        Result::Err(e) => { let errno = e.errno; e.dispose(); errno },
                    }
                }''', stdout=full)
        self.assertEqual(result.returncode, 28)

    def test_print_reports_a_closed_pipe(self):
        # The pipe's reader is gone before the program starts: each write fails with EPIPE (32), which
        # `print` returns, rather than SIGPIPE ending the process. A child started meanwhile gets SIGPIPE's
        # default action back, so a shell that sends itself one ends by it (status 3 if it does not).
        reader, writer = os.pipe()
        os.close(reader)
        with os.fdopen(writer, "w") as pipe:
            result = self.run_program('''
                use std::io::print;
                use std::option::Result;
                use std::process::{Command!, Exit};
                fn main() -> i32 {
                    let child = match Command!::new(&(), "sh").arg(&(), "-c").arg(&(), "kill -s PIPE $$; exit 3").run() {
                        Result::Ok(exit) => match exit {
                            Exit::Signal(s) => s,
                            Exit::Code(c) => 100 + c,
                        },
                        Result::Err(e) => { e.dispose(); 200 },
                    };
                    if child != 13 {
                        return child;
                    }
                    var i = 0u32;
                    while i < 3u32 {
                        match print("lost") {
                            Result::Ok(nothing) => (),
                            Result::Err(e) => { let errno = e.errno; e.dispose(); return errno; },
                        }
                        i = i + 1u32;
                    }
                    1
                }''', stdout=pipe)
        self.assertEqual(result.returncode, 32)

    def test_standard_streams_the_process_started_without_stay_out_of_reach(self):
        # Started with descriptors 0, 1 and 2 closed, the program still has them, on /dev/null, so the file
        # it creates takes another number: `print`, `eprint` and `stdin` work and reach /dev/null, and the
        # file holds only what was written to it.
        def close_standard_streams() -> None:
            for fd in (0, 1, 2):
                os.close(fd)
        self.expect('''
            use std::fmt::Write; use std::fmt::writers;
            use std::io::{File!, eprint, print, stdin};
            use std::option::{Option, Result};
            fn main() -> i32 {
                let out = match File!::create(&(), "owned.txt") {
                    Result::Ok(f) => f.output(),
                    Result::Err(e) => { e.dispose(); return 1; },
                };
                let out = out.put("the file's own\\n");
                let printed = match print("stdout\\n") { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                let printed_error = match eprint("stderr\\n") { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                let printed = printed && printed_error;
                var input = stdin();
                let line = match input.@read_line() {
                    Result::Ok(found) => match found {
                        Option::Some(text) => { text.dispose(); 4 },
                        Option::None => 0,
                    },
                    Result::Err(e) => { e.dispose(); 5 },
                };
                let line = match input.finish() {
                    Result::Ok(rest) => { rest.dispose(); line },
                    Result::Err(e) => { e.dispose(); 5 },
                };
                let written = match out.dispose() { Result::Ok(u) => true, Result::Err(e) => { e.dispose(); false } };
                let reader = match File!::open_read(&(), "owned.txt") {
                    Result::Ok(f) => f.input(),
                    Result::Err(e) => { e.dispose(); return 6; },
                };
                let length = match reader.read_to_end() {
                    Result::Ok(text) => { var text = text; let n = text.&len(); text.dispose(); n },
                    Result::Err(e) => { e.dispose(); 0usize },
                };
                if !written { 2 } else if !printed { 3 } else if line != 0 { line } else if length != 15usize { 7 } else { 0 }
            }''', preexec=close_standard_streams)

    def test_read_line_tells_an_empty_line_from_the_end(self):
        self.expect('''
            use std::io::{stdin, stdout};
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::{Option, Result};
            fn main() -> i32 {
                var input = stdin();
                var lines = 0i32;
                var reading = true;
                while reading {
                    match input.@read_line() {
                        Result::Err(e) => {
                            e.dispose();
                            lines = 9i32;
                            reading = false;
                        },
                        Result::Ok(line) => match line {
                            Option::None => {
                                reading = false;
                            },
                            Option::Some(text) => {
                                lines = lines + 1i32;
                                stdout().put(Buffer!::new().write_byte(b'[').put(text).write_byte(b']')).dispose().ignore();
                            },
                        },
                    }
                }
                match input.finish() {
                    Result::Ok(rest) => rest.dispose(),
                    Result::Err(e) => { e.dispose(); return 8; },
                }
                lines
            }''', status=3, stdout="[a][][b]", stdin="a\n\nb")

    def test_stdin_readers_share_the_c_librarys_buffer_and_lose_no_byte(self):
        # An `Input!` over standard input returns lines; `read` stops after a newline and `read_exact`
        # goes on past it. Standard input reads through the C library's buffer, so any number of
        # `stdin` readers may live at once and none skips a byte another read ahead: `finish` has
        # nothing of its own to hand back, and the next reader goes on where the last stopped.
        self.expect_program(*IO_PROGRAMS["input over stdin"])

    def test_input_reads_many_lines_in_few_reads(self):
        # 20000 lines, 200 KB, take a few reads of 64 KiB, not one per byte; a line longer than the buffer
        # comes whole.
        lines = [f"line {i}" for i in range(20000)] + ["x" * 100000, "end"]
        self.expect('''
            use std::io::{Input!, stdin};
            use std::option::{Option, Result};
            extern "C" fn probe_reads() -> u64;
            fn main() -> i32 {
                var input = stdin();
                var lines = 0u64;
                var longest = 0usize;
                var reading = true;
                while reading {
                    match input.@read_line() {
                        Result::Ok(found) => match found {
                            Option::Some(text) => {
                                var text = text;
                                let n = text.&len();
                                if n > longest { longest = n; }
                                text.dispose();
                                lines = lines + 1u64;
                            },
                            Option::None => { reading = false; },
                        },
                        Result::Err(e) => { e.dispose(); reading = false; },
                    }
                }
                match input.finish() {
                    Result::Ok(rest) => rest.dispose(),
                    Result::Err(e) => { e.dispose(); return 1; },
                }
                let reads = unsafe probe_reads();
                if lines != 20002u64 || longest != 100000usize { 2 } else if reads > 64u64 { 3 } else { 0 }
            }''', stdin="\n".join(lines), counted=True)

    def test_a_read_error_is_not_the_end_of_the_input(self):
        directory = os.open(".", os.O_RDONLY)
        try:
            result = self.run_program('''
                use std::io::stdin;
                use std::option::Result;
                fn main() -> i32 {
                    match stdin().read_to_end() {
                        Result::Ok(text) => { text.dispose(); 1 },
                        Result::Err(e) => { let errno = e.errno; e.dispose(); errno },
                    }
                }''', stdin_fd=directory)
        finally:
            os.close(directory)
        self.assertEqual(result.returncode, 21)

    # -------------------------------------------------- buffers, text, maps --

    def test_a_zero_capacity_buffer_grows(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            fn main() -> i32 {
                var b = Buffer!::with_capacity(0usize).write_byte(b'a').put("bc");
                let n = b.&len();
                b.dispose();
                var z = Buffer!::new_zeroed(0usize);
                var c = z.&clone();
                var c = c.write_byte(b'x');
                let m = c.&len();
                z.dispose();
                c.dispose();
                if n == 3usize && m == 1usize { 0 } else { 1 }
            }''')

    def test_split_on_an_empty_separator_is_the_whole_text(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_vec::ArenaVec;
            use std::str::Str;
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let text = Str::from_static(&cx, "a,b");
                let whole = ArenaVec::split(@cx, text, Str::from_static(&cx, ""));
                let parts = ArenaVec::split(@cx, text, Str::from_static(&cx, ","));
                let status = if whole.len(&cx) == 1usize && whole.at(&cx, 0usize).len() == 3usize
                    && parts.len(&cx) == 2usize { 0 } else { 1 };
                cx.dispose();
                status
            }''')

    def test_arena_map_grows_and_stays_small_under_churn(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::ArenaMap;
            use std::option::Option;
            fn is(o: Option[u32], v: u32) -> bool {
                match o { Option::Some(x) => x == v, Option::None => false }
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let map: ArenaMap[u32, u32, std::hash::Seed, 'k] = ArenaMap::new(@cx);
                map.insert(@cx, 1u32, 10u32);
                map.insert(@cx, 2u32, 20u32);
                var i = 0u32;
                while i < 100000u32 {
                    map.insert(@cx, 100u32 + i % 7u32, i);
                    map.remove(@cx, 100u32 + (i + 3u32) % 7u32);
                    i = i + 1u32;
                }
                var bad = 0i32;
                if !is(map.get(&cx, 1u32), 10u32) || !is(map.get(&cx, 2u32), 20u32) {
                    bad = 1i32;
                }
                // 100000 keys came and went; the dead ones were dropped as the map grew.
                if map.positions(&cx) > 1000usize || !is(map.key_at(&cx, 0usize), 1u32) {
                    bad = bad + 2i32;
                }
                cx.dispose();
                bad
            }''')

    def test_arena_map_churn_takes_no_more_of_the_arena(self):
        # A map of at most 8 keys, removed and inserted again a million times after a warm-up of a thousand:
        # the arena (whose chunks come from `malloc`) takes no more memory, where a new slot array at each
        # `grow` took some 35 MB.
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::ArenaMap;
            extern "C" fn probe_allocated() -> u64;
            forall 'k.
            fn churn(@cx: Domain!['k], map: ArenaMap[u32, u32, std::hash::Seed, 'k], from: u32, to: u32) {
                var i = from;
                while i < to {
                    map.insert(@cx, i % 8u32, i);
                    map.remove(@cx, (i + 3u32) % 8u32);
                    i = i + 1u32;
                }
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                var cx = cx;
                let map: ArenaMap[u32, u32, std::hash::Seed, 'k] = ArenaMap::new(@cx);
                churn(@cx, map, 0u32, 1000u32);
                let before = unsafe probe_allocated();
                churn(@cx, map, 1000u32, 1001000u32);
                let taken = unsafe probe_allocated() - before;
                let live = map.len(&cx);
                cx.dispose();
                if live > 8usize { 1 } else if taken != 0u64 { 2 } else { 0 }
            }''', counted=True)

    def test_hash_chains_of_colliding_keys(self):
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::cmp::Eq;
            use std::hash::{Hash, Hasher};
            use std::option::Option;
            exposed struct Key { n: u32 }
            forall C, H where Hasher[H].
            instance Hash[Key, C, H] {
                fn hash(&cx: C, &key: Key, state: H) -> H { state }
            }
            forall C.
            instance Eq[Key, Key, C] {
                fn eq(&cx: C, &a: Key, &b: Key) -> bool { a.n == b.n }
            }
            fn drop_entry(key: Key, value: u32) {}
            fn one(f: Option[(Key, u32)]) -> i32 {
                match f { Option::Some(kv) => 1i32, Option::None => 0i32 }
            }
            fn main() -> i32 {
                var map = HashMap![Key, u32]::new(std::process::hash_seed());
                var i = 0u32;
                while i < 3000u32 {
                    let old = map.@insert(&(), Key.{ n: i }, i);
                    i = i + 1u32;
                }
                let replaced = match map.@insert(&(), Key.{ n: 1500u32 }, 7u32) { Option::Some(kv) => kv.1 == 1500u32, Option::None => false };
                let k0 = Key.{ n: 0u32 };
                let k1 = Key.{ n: 1000u32 };
                let k2 = Key.{ n: 2999u32 };
                let k3 = Key.{ n: 1500u32 };
                let first = map.@remove(&(), &k0);
                let middle = map.@remove(&(), &k1);
                let last = map.@remove(&(), &k2);
                let again = map.@remove(&(), &k1);
                let removed = one(first) + one(middle) + one(last) + one(again);
                let kept = (map.&get(&(), &k3)).unwrap_or(0u32) == 7u32 && map.&at(&(), &k3) == 7u32;
                let present = map.&contains(&(), &k3) && !map.&contains(&(), &k1);
                let n = map.&len();
                map.dispose_with(drop_entry);
                if replaced && removed == 3i32 && kept && present && n == 2997usize { 0 } else { 1 }
            }''')

    def test_long_lists_and_scans_take_no_stack(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::list::List;
            use std::buffer::Buffer!;
            use std::fmt::Write;
            use std::cursor::Cursor;
            use std::option::Result;
            fn is_a(b: u8) -> bool { b == b'a' }
            forall 'k.
            fn lists(@cx: Domain!['k]) -> bool {
                var list: List[u32, 'k] = List::empty();
                var i = 0u32;
                while i < 1000000u32 {
                    list = list.cons(@cx, i);
                    i = i + 1u32;
                }
                let doubled = list.map(@cx, |@c, x: u32| x * 2u32);
                let evens = doubled.filter_map(@cx, |@c, x: u32| if x % 4u32 == 0u32 { std::option::Option::Some.(x) } else { std::option::Option::None });
                let both = doubled.append(@cx, evens);
                let total = both.try_fold(@cx, 0u64, |@c, acc: u64, x: u32| -> Result[u64, ()] { Result::Ok.(acc + (x as u64)) });
                let long = both.len(&cx);
                let first = doubled.first(&cx);
                let sums = match total { Result::Ok(t) => t == 999999000000u64 + 499999000000u64, Result::Err(e) => false };
                let head = match first { std::option::Option::Some(x) => x, std::option::Option::None => 0u32 };
                long == 1500000usize && sums && head == 1999998u32
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let listed = lists(@cx);
                cx.dispose();
                var b = Buffer!::new();
                var j = 0usize;
                while j < 1000000usize {
                    b = b.write_byte(b'a');
                    j = j + 1usize;
                }
                var exists 't. (tag, bytes, open) = b.bind();
                var cur = Cursor::new(bytes.as_str());
                let run = cur.@take_while(&tag, is_a);
                let beyond = cur.peek_at(&tag, 18446744073709551615usize);
                open.discharge(tag).dispose();
                if listed && run.len() == 1000000usize && beyond.is_none() { 0 } else { 1 }
            }''')

    def test_every_iterators_fold_gives_what_next_gives(self):
        # Each iterator's own `fold` against `fold_by_next` over a copy, both after one item taken by
        # `next`: the same items in the same order (an order-sensitive digest), and both run out after.
        self.expect('''
            use std::collections::vec::{Vec!, VecIter!};
            use std::iter::{Iterate, fold_by_next, range}; use std::iter;
            use std::option::Option;
            fn mix(acc: u64, x: u64) -> u64 {
                acc * 31u64 + x + 1u64
            }
            fn numbers(n: u64) -> Vec![u64] {
                var v = Vec![u64]::new();
                var i = 0u64;
                while i < n {
                    v.@push((i * 2654435761u64) % 1000u64);
                    i = i + 1u64;
                }
                v
            }
            // Whether the two copies agree, with the copies.
            forall I where Iterate[I -> u64].
            fn agree(a: I, b: I) -> (I, I, bool) {
                var a = a;
                var b = b;
                let x = a.@next();
                let y = b.@next();
                let (a, s1) = a.fold(7u64, |acc, x| mix(acc, x));
                let (b, s2) = fold_by_next(b, 7u64, |acc, x| mix(acc, x));
                var a = a;
                var b = b;
                let done = (a.@next()).is_none() && (b.@next()).is_none();
                (a, b, s1 == s2 && done)
            }
            fn main() -> i32 {
                var bad = 0i32;
                let (a, b, ok) = agree(range(3usize, 40usize).map(|x| x as u64), range(3usize, 40usize).map(|x| x as u64));
                if !ok { bad = bad + 1i32; }
                let (a, b, ok) = agree(numbers(50u64).iter(), numbers(50u64).iter());
                a.dispose(); b.dispose();
                if !ok { bad = bad + 2i32; }
                let (a, b, ok) = agree(numbers(50u64).iter().filter(|x| x % 3u64 != 0u64), numbers(50u64).iter().filter(|x| x % 3u64 != 0u64));
                let { inner: ai, pred: _p } = a; let { inner: bi, pred: _q } = b; ai.dispose(); bi.dispose();
                if !ok { bad = bad + 4i32; }
                let (a, b, ok) = agree(numbers(30u64).iter().enumerate().map(|p| (p.a as u64) * 1000u64 + p.b), numbers(30u64).iter().enumerate().map(|p| (p.a as u64) * 1000u64 + p.b));
                let { inner: ai, f: _f } = a; let { inner: bi, f: _g } = b;
                let { inner: ai, index: _i } = ai; let { inner: bi, index: _j } = bi; ai.dispose(); bi.dispose();
                if !ok { bad = bad + 8i32; }
                let (a, b, ok) = agree(numbers(20u64).iter().chain(numbers(9u64).iter()), numbers(20u64).iter().chain(numbers(9u64).iter()));
                let { a: aa, b: ab, a_done: _d } = a; let { a: ba, b: bb, a_done: _e } = b;
                aa.dispose(); ab.dispose(); ba.dispose(); bb.dispose();
                if !ok { bad = bad + 16i32; }
                // A first side that runs out at once: the one item taken comes from the second.
                let (a, b, ok) = agree(range(5usize, 5usize).map(|x| x as u64).chain(range(0usize, 9usize).map(|x| x as u64)), range(5usize, 5usize).map(|x| x as u64).chain(range(0usize, 9usize).map(|x| x as u64)));
                if !ok { bad = bad + 32i32; }
                let (a, b, ok) = agree(numbers(40u64).iter().zip(range(0usize, 25usize)).map(|p| p.a ^ (p.b as u64)), numbers(40u64).iter().zip(range(0usize, 25usize)).map(|p| p.a ^ (p.b as u64)));
                let { inner: ai, f: _f } = a; let { inner: bi, f: _g } = b;
                let { a: ai, b: _r, done: _d } = ai; let { a: bi, b: _s, done: _e } = bi; ai.dispose(); bi.dispose();
                if !ok { bad = bad + 64i32; }
                let (a, b, ok) = agree(range(0usize, 100usize).map(|x| x as u64).take(7usize), range(0usize, 100usize).map(|x| x as u64).take(7usize));
                if !ok { bad = bad + 128i32; }
                let (a, b, ok) = agree(range(0usize, 30usize).map(|x| x as u64).skip(4usize), range(0usize, 30usize).map(|x| x as u64).skip(4usize));
                if !ok { bad = bad + 256i32; }
                let (a, b, ok) = agree(range(0usize, 30usize).map(|x| x as u64).take_while(|x| x < 17u64), range(0usize, 30usize).map(|x| x as u64).take_while(|x| x < 17u64));
                if !ok { bad = bad + 512i32; }
                bad
            }''')

    def test_chain_and_zip_stop_pulling_a_finished_side(self):
        self.expect('''
            use std::iter::{Iterate, fold_by_next, zip}; use std::iter;
            use std::option::Option;
            // Ends after three items, then would start again: a side that is pulled after it ended.
            exposed struct Flaky { n: u32 }
            instance Iterate[Flaky -> u32] {
                fn next(@it: Flaky) -> Option[u32] {
                    let n = it.n;
                    it = Flaky.{ n: n + 1u32 };
                    if n == 3u32 { Option::None } else { Option::Some.(n) }
                }
                forall Acc, Env where Copy[Env].
                fn fold(it: Flaky, acc: Acc, f: closure[Env](Acc, u32) -> Acc) -> (Flaky, Acc) {
                    fold_by_next(it, acc, f)
                }
            }
            fn main() -> i32 {
                var chained = Flaky.{ n: 0u32 }.chain(Flaky.{ n: 10u32 });
                var sum = 0u32;
                var count = 0u32;
                while count < 6u32 {
                    match chained.@next() {
                        Option::Some(x) => { sum = sum + x; },
                        Option::None => (),
                    }
                    count = count + 1u32;
                }
                var zipped = zip(Flaky.{ n: 0u32 }, Flaky.{ n: 0u32 });
                var pairs = 0u32;
                count = 0u32;
                while count < 8u32 {
                    match zipped.@next() {
                        Option::Some(p) => { pairs = pairs + 1u32; },
                        Option::None => (),
                    }
                    count = count + 1u32;
                }
                if sum == 0u32 + 1u32 + 2u32 + 10u32 + 11u32 + 12u32 && pairs == 3u32 { 0 } else { 1 }
            }''')

    def test_take_and_skip_stop_pulling_a_finished_iterator(self):
        self.expect('''
            use std::iter::{Iterate, fold_by_next}; use std::iter;
            use std::option::Option;
            // Ends after three items, then would start again: an iterator pulled after it ended.
            exposed struct Flaky { n: u32 }
            instance Iterate[Flaky -> u32] {
                fn next(@it: Flaky) -> Option[u32] {
                    let n = it.n;
                    it = Flaky.{ n: n + 1u32 };
                    if n == 3u32 { Option::None } else { Option::Some.(n) }
                }
                forall Acc, Env where Copy[Env].
                fn fold(it: Flaky, acc: Acc, f: closure[Env](Acc, u32) -> Acc) -> (Flaky, Acc) {
                    fold_by_next(it, acc, f)
                }
            }
            fn main() -> i32 {
                var taken = Flaky.{ n: 0u32 }.take(10usize);
                var skipped_past = Flaky.{ n: 0u32 }.skip(5usize);
                var skipped = Flaky.{ n: 0u32 }.skip(1usize);
                var took = 0u32;
                var past = 0u32;
                var sum = 0u32;
                var count = 0u32;
                while count < 8u32 {
                    match taken.@next() {
                        Option::Some(x) => { took = took + 1u32; },
                        Option::None => (),
                    }
                    match skipped_past.@next() {
                        Option::Some(x) => { past = past + 1u32; },
                        Option::None => (),
                    }
                    match skipped.@next() {
                        Option::Some(x) => { sum = sum + x; },
                        Option::None => (),
                    }
                    count = count + 1u32;
                }
                if took == 3u32 && past == 0u32 && sum == 1u32 + 2u32 { 0 } else { 1 }
            }''')

    # -------------------------------------------------------------- core::num --

    def test_integer_overflow_and_bit_operations_match_exact_arithmetic(self):
        """For every integer type and edge values of it (its bounds, 0, +-1, halves), the overflowing,
        checked and saturating sums, differences and products, the bit counts and the rotations agree
        with exact arithmetic (pointer-sized types at 64 bits)."""
        types = {"i8": (8, True), "i16": (16, True), "i32": (32, True), "i64": (64, True), "isize": (64, True),
                 "u8": (8, False), "u16": (16, False), "u32": (32, False), "u64": (64, False), "usize": (64, False)}

        def literal(t: str, v: int) -> str:
            bits, signed = types[t]
            if signed and v == -(1 << (bits - 1)):
                return f"{t}::MIN"
            return f"(-{-v}{t})" if v < 0 else f"{v}{t}"

        def wrap(v: int, bits: int, signed: bool) -> int:
            v &= (1 << bits) - 1
            return v - (1 << bits) if signed and v >> (bits - 1) else v

        functions, calls, lines = [], [], []
        for t, (bits, signed) in types.items():
            low, high = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
            values = sorted({low, low + 1, high, high - 1, 0, 1, 2, high // 2, high // 2 + 1, 3 * high // 4,
                             *((-1, -2, low // 2) if signed else ())})
            functions.append(f"""
            fn arith_{t}(a: {t}, b: {t}) {{
                let (s, so) = a.overflowing_add(b);
                let (d, dov) = a.overflowing_sub(b);
                let (p, po) = a.overflowing_mul(b);
                let cs = match a.checked_add(b) {{ Some(x) => Buffer!::new().writef(f"{{x}}"), None => Buffer!::new().put("-") }};
                let cd = match a.checked_sub(b) {{ Some(x) => Buffer!::new().writef(f"{{x}}"), None => Buffer!::new().put("-") }};
                let cp = match a.checked_mul(b) {{ Some(x) => Buffer!::new().writef(f"{{x}}"), None => Buffer!::new().put("-") }};
                let (ss, sd, sp) = (a.saturating_add(b), a.saturating_sub(b), a.saturating_mul(b));
                printf(f"{{s}} {{so}} {{d}} {{dov}} {{p}} {{po}} {{&cs}} {{&cd}} {{&cp}} {{ss}} {{sd}} {{sp}}\\n");
                cs.dispose();
                cd.dispose();
                cp.dispose();
            }}
            fn bits_{t}(a: {t}, n: u32) {{
                let (o, l, z) = (a.count_ones(), a.leading_zeros(), a.trailing_zeros());
                let (rl, rr) = (a.rotate_left(n), a.rotate_right(n));
                printf(f"{{o}} {{l}} {{z}} {{rl}} {{rr}}\\n");
            }}""")
            for a in values:
                for b in values:
                    calls.append(f"arith_{t}({literal(t, a)}, {literal(t, b)});")
                    exact = {"+": a + b, "-": a - b, "*": a * b}
                    fields = []
                    for op in "+-*":
                        fields += [str(wrap(exact[op], bits, signed)), str(not low <= exact[op] <= high).lower()]
                    fields += [str(exact[op]) if low <= exact[op] <= high else "-" for op in "+-*"]
                    fields += [str(min(max(exact[op], low), high)) for op in "+-*"]
                    lines.append(" ".join(fields))
                for n in (0, 1, 3, bits - 1, bits, bits + 5):
                    calls.append(f"bits_{t}({literal(t, a)}, {n}u32);")
                    u = a & ((1 << bits) - 1)
                    k = n % bits
                    left = ((u << k) | (u >> (bits - k))) & ((1 << bits) - 1)
                    right = ((u >> k) | (u << (bits - k))) & ((1 << bits) - 1)
                    lead = bits - u.bit_length()
                    trail = (u & -u).bit_length() - 1 if u else bits
                    lines.append(f"{bin(u).count('1')} {lead} {trail} {wrap(left, bits, signed)} {wrap(right, bits, signed)}")
        source = "use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nuse std::io::printf;\n" + "\n".join(functions) + \
            "\nfn main() {\n" + "\n".join("    " + c for c in calls) + "\n}\n"
        result = self.run_program(source)
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        self.assertEqual(result.stdout.splitlines(), lines)

    def test_a_closure_passed_through_a_generic_function_is_called_by_its_code(self):
        # `keep` takes the closure as a `T`: the copy of the closure's caller that knows its code reads
        # the closure's members from the type `T` stands for. 3 + 4.
        self.expect('''
            forall T.
            fn keep(x: T) -> T { x }

            fn main() -> i32 {
                let a = 4i32;
                let f = keep(|x: i32| x + a);
                f(3i32)
            }''', status=7)

    def test_a_lent_closure_s_parameters_share_no_name_with_another_parameter(self):
        # `f`'s environment and code are parameters of `run`'s specialization; `c_f` and `e_f` are its own.
        self.expect('''
            fn run(&f: closure(i32) -> i32, c_f: i32, e_f: i32) -> i32 {
                f(c_f) + e_f
            }

            fn main() -> i32 {
                run(&|x| x + 2i32, 5i32, 1i32)
            }''', status=8)

    def test_an_exponent_past_every_float_gives_an_infinity_or_0(self):
        # The digits' places move an exponent at the end of `i64` past it: the value is still past every
        # float, an infinity above and 0 below, not the other way round.
        self.expect('''
            use std::cursor::Cursor;
            use core::atof::{Spelling, nearest_f32, nearest_f64};
            use std::io::printf;
            fn at(int_end: usize, frac_start: usize, frac_end: usize, exponent: i64) -> Spelling {
                Spelling.{ int_start: 0usize, int_end, frac_start, frac_end, exponent }
            }
            fn main() {
                let src = Cursor::new("1 01");
                // 1e(i64::MAX), 0.01e(i64::MAX), 1e(i64::MIN), 0.01e(i64::MIN)
                let a = nearest_f64(&(), &src, at(1usize, 0usize, 0usize, i64::MAX)).unwrap();
                let b = nearest_f64(&(), &src, at(0usize, 2usize, 4usize, i64::MAX)).unwrap();
                let c = nearest_f64(&(), &src, at(1usize, 0usize, 0usize, i64::MIN)).unwrap();
                let d = nearest_f64(&(), &src, at(0usize, 2usize, 4usize, i64::MIN)).unwrap();
                let e = nearest_f32(&(), &src, at(1usize, 0usize, 0usize, i64::MAX)).unwrap();
                let f = nearest_f32(&(), &src, at(0usize, 2usize, 4usize, i64::MIN)).unwrap();
                printf(f"{a} {b} {c} {d} {e} {f}\\n");
            }''', stdout="inf inf 0 0 inf 0\n", deps=("std", "core"))

    def test_digits_whose_integer_wraps_to_0_are_significant(self):
        # 18446744073709551616 is 2^64: the integer of its digits wraps to 0, and they are still 20
        # significant ones, so they are converted exactly, not as 0.
        self.expect('''
            use std::parse::{ParseError, parse_all};
            use std::option::Result;
            use std::io::printf;
            fn show(r: Result[f64, ParseError]) {
                match r {
                    Ok(v) => printf(f"{v} "),
                    Err(_e) => printf(f"error "),
                };
            }
            fn main() {
                show(parse_all(&(), "18446744073709551616"));
                show(parse_all(&(), "1.8446744073709551616"));
                show(parse_all(&(), "18446744073709551616e400"));
            }''', stdout="18446744073709552000 1.8446744073709551 inf ")

    def test_an_unsigned_number_is_at_most_its_limit_whatever_the_limit(self):
        # A digit past the limit is an overflow, and the cursor stays: 9 is read again under a limit it fits.
        self.expect('''
            use std::cursor::Cursor;
            use std::parse::parse_unsigned;
            use std::option::Result;
            fn main() -> i32 {
                var cur = Cursor::new("9");
                let first = match parse_unsigned(&(), @cur, 5u64) {
                    Ok(_v) => 100i32,
                    Err(_e) => 0i32,
                };
                match parse_unsigned(&(), @cur, 10u64) {
                    Ok(v) => first + v as i32,
                    Err(_e) => 50i32,
                }
            }''', status=9)

    def test_a_negated_literal_is_its_value(self):
        # An integer's -0 is 0; a float's -0 keeps its sign; an f32 literal just under the midpoint past
        # the largest f32 is that f32, rounded once. 0 + 1 + 2 + 0.
        self.expect('''
            fn main() -> i32 {
                let z = -0.0f64;
                let negative = (1.0f64 / z) < 0.0f64;
                let x = 3.4028235677973366163e38f32;
                (-0i32) + (if negative { 1i32 } else { 0i32 }) + (if x == f32::MAX { 2i32 } else { 0i32 }) + ((-0i64) as i32)
            }''', status=3)

    def test_a_decimal_is_made_only_by_dtoa(self):
        # `write_decimal` spells a `Decimal` into scratch of fixed size, sized for the digits and point
        # `dtoa` makes. Outside `core`, a `Decimal` is read through its accessors and cannot be built.
        self.reject('''
            use std::buffer::Buffer!;
            use core::dtoa::Decimal;
            use core::fmt::write_decimal; use core::fmt;
            fn main() -> i32 {
                let d = Decimal.{ digits: 7u64, count: 4000u32, point: 4000i32 };
                let b = write_decimal(Buffer!::new(), d, false);
                b.dispose();
                0
            }''', "the shape of core::dtoa_impl::Decimal is not exposed here", deps=("std", "core"))
        self.expect('''
            use core::dtoa::shortest_f64;
            fn main() -> i32 {
                let d = shortest_f64(0.125f64).unwrap();
                if d.digits() == 125u64 && d.count() == 3u32 && d.point() == 0i32 { 0 } else { 1 }
            }''', deps=("std", "core"))

    # ------------------------------------------------------------ core::parse --

    def test_parsing_reads_back_what_formatting_writes(self):
        """`parse_all` of what `Format` writes is the value written, for every integer type (edge values
        and a fixed random sample) and `bool`."""
        import random
        rng = random.Random(7)
        types = {"i8": (8, True), "i16": (16, True), "i32": (32, True), "i64": (64, True), "isize": (64, True),
                 "u8": (8, False), "u16": (16, False), "u32": (32, False), "u64": (64, False), "usize": (64, False)}

        def literal(t: str, v: int) -> str:
            bits, signed = types[t]
            if signed and v == -(1 << (bits - 1)):
                return f"{t}::MIN"
            return f"(-{-v}{t})" if v < 0 else f"{v}{t}"

        functions, calls = [], []
        for t, (bits, signed) in [*types.items(), ("bool", (1, False))]:
            functions.append(f"""
            fn round_{t}(v: {t}) -> u32 {{
                var exists 'b. (tag, bytes, open) = Buffer!::new().put(v).bind();
                let back: Result[{t}, ParseError] = parse_all(&tag, bytes.as_str());
                let same = match back {{ Ok(w) => w == v, Err(_e) => false }};
                open.discharge(tag).dispose();
                if same {{ 0u32 }} else {{ 1u32 }}
            }}""")
            if t == "bool":
                calls += ["round_bool(true)", "round_bool(false)"]
                continue
            low, high = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
            values = {low, low + 1, high, high - 1, 0, 1, 9, 10, 99, 100, *(rng.randint(low, high) for _ in range(20))}
            if signed:
                values |= {-1, -9, -10}
            calls += [f"round_{t}({literal(t, v)})" for v in sorted(values)]
        source = """use std::buffer::Buffer!;
use std::fmt::Write; use std::fmt::writers;
use std::option::Result;
use std::parse::{ParseError, parse_all};
""" + "\n".join(functions) + "\nfn main() -> i32 {\n    let failed = " + " + ".join(calls) + ";\n    failed as i32\n}\n"
        self.expect(source)

    def test_a_parse_reads_a_prefix_and_reports_what_and_where(self):
        """`parse` reads the value at the front and moves past it; an error names its kind and the byte
        it is at, and leaves the source where it was; `parse_all` also needs the end of the text."""
        cases = [("u8", "0", "ok 0 1"), ("u8", "255", "ok 255 3"), ("u8", "007", "ok 7 3"), ("u8", "12,34", "ok 12 2"),
                 ("u8", "256", "overflow 2 0"), ("u8", "", "end 0 0"), ("u8", "x", "unexpected 0 0"),
                 ("u8", "-1", "unexpected 0 0"), ("u8", "+1", "unexpected 0 0"), ("u8", " 1", "unexpected 0 0"),
                 ("i8", "-128", "ok -128 4"), ("i8", "127", "ok 127 3"), ("i8", "-129", "overflow 3 0"),
                 ("i8", "128", "overflow 2 0"), ("i8", "-", "end 1 0"), ("i8", "-x", "unexpected 1 0"),
                 ("i8", "-0", "ok 0 2"), ("i8", "--1", "unexpected 1 0"),
                 ("u64", "18446744073709551615", "ok 18446744073709551615 20"),
                 ("u64", "18446744073709551616", "overflow 19 0"),
                 ("i64", "-9223372036854775808", "ok -9223372036854775808 20"),
                 ("i64", "9223372036854775808", "overflow 18 0"),
                 ("bool", "true", "ok true 4"), ("bool", "false!", "ok false 5"), ("bool", "tru", "end 3 0"),
                 ("bool", "trux", "unexpected 3 0"), ("bool", "fals", "end 4 0"), ("bool", "", "end 0 0"),
                 ("bool", "yes", "unexpected 0 0"), ("bool", "True", "unexpected 0 0"),
                 ("f64", "1.5", "ok 1.5 3"), ("f64", "007.50", "ok 7.5 6"), ("f64", "2.5e-3x", "ok 0.0025 6"),
                 ("f64", "-0", "ok -0 2"), ("f64", "1.", "ok 1 1"), ("f64", "1e", "ok 1 1"), ("f64", "1e-", "ok 1 1"),
                 ("f64", "1E5", "ok 1 1"), ("f64", "1e+5", "ok 1 1"), ("f64", ".5", "unexpected 0 0"),
                 ("f64", "-.5", "unexpected 1 0"), ("f64", "+1", "unexpected 0 0"), ("f64", "-", "end 1 0"),
                 ("f64", "", "end 0 0"), ("f64", "inf", "ok inf 3"), ("f64", "-inf", "ok -inf 4"),
                 ("f64", "info", "ok inf 3"), ("f64", "in", "end 2 0"), ("f64", "-ix", "unexpected 2 0"),
                 ("f64", "NaN", "ok NaN 3"), ("f64", "Na", "end 2 0"), ("f64", "nan", "unexpected 0 0"),
                 ("f64", "-NaN", "unexpected 1 0"), ("f64", "1e400", "ok inf 5"), ("f64", "-1e-400", "ok -0 7"),
                 ("f64", "1e99999999999999999999", "ok inf 22"), ("f64", "5e-324", "ok 5e-324 6"),
                 ("f64", "2e-324", "ok 0 6"), ("f64", "3e-324", "ok 5e-324 6"),
                 ("f32", "0.1", "ok 0.1 3"), ("f32", "3.4028235e38", "ok 3.4028235e38 12"),
                 ("f32", "3.4028236e38", "ok inf 12"), ("f32", "1e-45", "ok 1e-45 5"), ("f32", "-NaN", "unexpected 1 0")]
        alls = [("u32", "42", "ok 42"), ("u32", "42 ", "unexpected 2"), ("u32", "4x2", "unexpected 1"),
                ("bool", "true", "ok true"), ("bool", "truer", "unexpected 4"), ("i16", "", "end 0"),
                ("f64", "0.1", "ok 0.1"), ("f64", "1.", "unexpected 1"), ("f64", "1e5x", "unexpected 3")]
        calls = []
        for t, text, _ in cases:
            calls.append(f'{{ var cur = Cursor::new("{text}"); let r: Result[{t}, ParseError] = Parse[{t}, Cursor[\'static], ()]::parse(&(), @cur); '
                         f'report(r, cur.pos()); }}')
        for t, text, _ in alls:
            calls.append(f'{{ let r: Result[{t}, ParseError] = parse_all(&(), "{text}"); whole(r); }}')
        source = """use std::cursor::Cursor;
use std::fmt::{Format, Write}; use std::fmt::writers;
use std::io::stdout;
use std::option::Result;
use std::parse::{Parse, ParseError, ParseErrorKind, parse_all};
use std::io::printf;
fn kind(e: ParseError) -> Str['static] {
    match e.kind { End => "end", Unexpected => "unexpected", Overflow => "overflow" }
}
forall T where Format[T, Output!, ()], Dispose[T -> ()].
fn report(r: Result[T, ParseError], pos: usize) {
    match r {
        Ok(v) => { stdout().put("ok ").put(v).put(" ").put(pos).put("\\n").dispose().ignore(); },
        Err(e) => { printf(f"{kind(e)} {e.at} {pos}\\n"); },
    }
}
forall T where Format[T, Output!, ()], Dispose[T -> ()].
fn whole(r: Result[T, ParseError]) {
    match r {
        Ok(v) => { stdout().put("ok ").put(v).put("\\n").dispose().ignore(); },
        Err(e) => { printf(f"{kind(e)} {e.at}\\n"); },
    }
}
fn main() {
""" + "\n".join("    " + c for c in calls) + "\n}\n"
        source = source.replace("use std::io::stdout;", "use std::io::{Output!, stdout};\nuse std::str::Str;")
        self.expect(source, stdout="".join(f"{want}\n" for *_, want in cases) + "".join(f"{want}\n" for *_, want in alls))

    # ------------------------------------------------------- core accessors --

    ACCESSORS = '''
        use std::option::{Option, Result};
        use std::str::Str;
        use std::buffer::Buffer!;
        use std::fmt::Write; use std::fmt::writers;
        fn main() -> i32 {
            let a = Option::Some.(3u32).unwrap();
            let r: Result[u32, u32] = Result::Ok.(4u32);
            let b = r.unwrap();
            var exists 'b. (tag, bytes, open) = Buffer!::new().put("pq").bind();
            let c = bytes.at(&tag, 0usize);
            let (p, n, m) = bytes.into_parts();
            let text = unsafe Str::from_raw_parts(&tag, p, n);
            let d = text.at(&tag, 1usize);
            let status = if a == 3u32 && b == 4u32 && c == b'p' && d == b'q' { MISS } else { 1 };
            open.discharge(tag).dispose();
            status
        }'''

    def test_aborting_accessors_return_what_is_there(self):
        self.expect(self.ACCESSORS.replace("MISS", "0"))

    def test_shared_lends_read_any_binding_in_place(self):
        # `&` lends a `let`, a by-value parameter, a field, a linear value and one Copy place twice; the
        # callee only reads, and every value is still the caller's afterwards.
        self.expect('''
            exposed struct Token! { n: u32 }
            exposed struct Pair { a: u32, b: u32 }
            impl Pair { fn sum(&self) -> u32 { self.a + self.b } }
            exposed enum Shape { Square(u32), Dot }
            fn twice(&x: u32, &y: u32) -> u32 { x + y }
            fn peek(&t: Token!) -> u32 { t.n }
            fn side(&s: Shape) -> u32 { match &s { Shape::Square(n) => n, Shape::Dot => 0u32 } }
            fn by_value(p: Pair) -> u32 { p.&sum() + twice(&p.a, &p.a) }
            fn main() -> i32 {
                let p = Pair.{ a: 3u32, b: 4u32 };
                let k = 5u32;
                let token = Token!.{ n: 4u32 };
                let shape = Shape::Square.(6u32);
                let total = by_value(p) + twice(&k, &k) + p.&sum() + peek(&token) + side(&shape);
                let { n } = token;
                if total == 7u32 + 6u32 + 10u32 + 7u32 + 4u32 + 6u32 { 0 } else { 1 }
            }
        ''')

    def test_temporaries_are_lent_shared(self):
        # `&` lends a temporary holding a literal or a parenthesized group's value; `&x.m()` still lends `x`,
        # and a parenthesized place is still a place.
        self.expect('''
            use std::str::Str;
            exposed struct P { a: u32, b: u32 }
            impl P { fn sum(&self) -> u32 { self.a + self.b } }
            fn add(&x: u32, &y: u32) -> u32 { x + y }
            fn size(&s: Str['static]) -> usize { s.len() }
            fn twice(x: u32) -> u32 { x * 2u32 }
            fn first(&p: (u32, u32)) -> u32 { p.0 }
            fn main() -> i32 {
                let p = P.{ a: 1u32, b: 2u32 };
                let pair = ((1u32, 5u32), 3u32);
                let n = add(&7u32, &(twice(3u32))) + add(&(p.a + 1u32), &(p.&sum())) + first(&(pair.0)) + first(&(1u32, 4u32));
                let text: Str['static] = "four";
                let s = size(&"four") + size(&text);
                if n == 7u32 + 6u32 + 2u32 + 3u32 + 1u32 + 1u32 && s == 8usize { 0 } else { 1 }
            }
        ''')

    def test_aborting_accessors_stop_on_a_miss(self):
        misses = ('{ let n: Option[u32] = Option::None; n.unwrap(); 0 }',
                  '{ let e: Result[u32, u32] = Result::Err.(1u32); e.unwrap(); 0 }',
                  '{ bytes.at(&tag, 2usize); 0 }',
                  '{ text.at(&tag, 2usize); 0 }')
        for miss in misses:
            with self.subTest(miss=miss):
                result = self.run_program(self.ACCESSORS.replace("MISS", miss))
                self.assertLess(result.returncode, 0)


    # ------------------------------------------------------------ core API --

    def test_core_helpers(self):
        self.expect('''
            use std::cmp::{Order, min, max};
            use std::cmp::Eq;
            use std::hash::{Hash, Hasher, Seed, SipHash};
            use std::mem::{alignof, swap};
            use std::option::{Option, Result};
            use std::ptr::{null, is_null, offset};
            use std::str::Str;
            use std::utf8::{encode, validate, width};
            use std::buffer::Buffer!;
            use std::fmt::Write;
            use std::array::Array!;
            fn main() -> i32 {
                var a = 1u32;
                var b = 2u32;
                swap(@a, @b);
                let mem = a == 2u32 && b == 1u32 && alignof[u64]() == 8usize && alignof[u8]() == 1usize && alignof[()]() == 1usize;
                let order = min(3u32, 5u32) == 3u32 && max(3u32, 5u32) == 5u32 && Order::Less.reverse().is_gt()
                    && Order::Equal.reverse().is_eq() && !Order::Greater.is_eq();
                let r: Result[u32, u32] = Result::Err.(4u32);
                let k: Result[u32, u32] = Result::Ok.(6u32);
                let none: Option[u32] = Option::None;
                let results = r.unwrap_or(9u32) == 9u32 && r.unwrap_or_else(|e: u32| e + 1u32) == 5u32 && r.err().unwrap_or(0u32) == 4u32
                    && r.ok().is_none() && k.ok().unwrap_or(0u32) == 6u32 && k.err().is_none()
                    && none.unwrap_or_else(|| 8u32) == 8u32 && Option::Some.(2u32).unwrap_or_else(|| 8u32) == 2u32;
                let p = null[u32]();
                let pointers = is_null(p) && !is_null(unsafe offset(p, 1usize));
                let pair = (1u32, 2u64);
                let twin = (1u32, 2u64);
                let h1 = Hash[(u32, u64), (), SipHash]::hash(&(), &pair, SipHash::new(Seed::new(3u64, 4u64)));
                let h2 = Hash[(u32, u64), (), SipHash]::hash(&(), &twin, SipHash::new(Seed::new(3u64, 4u64)));
                let same = Eq[(u32, u64), (u32, u64), ()]::eq(&(), &pair, &twin);
                let low = (1u32, 2u32, 3u32);
                let high = (1u32, 2u32, 4u32);
                let diff = Eq[(u32, u32, u32), (u32, u32, u32), ()]::eq(&(), &low, &high);
                let tuples = same && !diff && h1.finish() == h2.finish();
                let good = Buffer!::new().write_byte(104u8).write_byte(195u8).write_byte(169u8);
                let bad = Buffer!::new().write_byte(237u8).write_byte(160u8).write_byte(128u8);
                var exists 'g. (gt, gs, gr) = good.bind();
                var exists 'b. (bt, bs, br) = bad.bind();
                var text = encode(encode(encode(Buffer!::new(), 233u32), 128512u32), 55296u32);
                let n = text.&len();
                text.dispose();
                let utf8 = gs.view(&gt, |&a| validate(&a)) && !bs.view(&bt, |&a| validate(&a)) && width(55296u32) == 0usize && width(128u32) == 2usize
                    && width(1114112u32) == 0usize && n == 2usize + 4usize + 3usize;
                gr.discharge(gt).dispose();
                br.discharge(bt).dispose();
                let empty: Str['static] = "";
                let slices = empty.is_empty() && !"a".is_empty();
                var store = Buffer!::new_zeroed(12usize);
                let base = unsafe (unsafe store.&as_ptr() as *u32);
                var array = unsafe Array!::from_parts(base, 3usize);
                let old = array.@replace(1usize, 7u32);
                let missed = array.@replace(3usize, 9u32);
                array.@set(2usize, 5u32);
                let arrays = array.&at(1usize) == 7u32 && array.&at(2usize) == 5u32 && (array.&get(3usize)).is_none() && array.&len() == 3usize
                    && missed.is_err() && old.is_ok();
                let (pb, pn) = array.into_parts();
                store.dispose();
                if mem && order && results && pointers && tuples && utf8 && slices && arrays { 0 } else { 1 }
            }''')

    def test_iterators_and_writers_take_a_context(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::list::List;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::str::Str;
            use std::slice::Slice;
            forall 'k.
            fn run(cx: Domain!['k]) -> (Domain!['k], bool) {
                var cx = cx;
                var list: List[u32, 'k] = List::empty();
                list = list.cons(@cx, 3u32).cons(@cx, 2u32).cons(@cx, 1u32);
                var it = list.iter(cx);
                var sum = 0u32;
                for x in @it {
                    sum = sum * 10u32 + x;
                }
                var cx = it.finish();
                let name = Str::from_static(&cx, "world");
                let text = Buffer!::new().writef_with(&cx, f"hello {name}");
                let exists 'b. (tag, bytes, open) = text.bind();
                var bit = bytes.iter(tag);
                var count = 0usize;
                for b in @bit {
                    count = count + 1usize;
                }
                open.discharge(bit.finish()).dispose();
                (cx, sum == 123u32 && count == 11usize)
            }
            fn main() -> i32 {
                let exists 'k. cx = Domain!::new(std::process::hash_seed());
                let (cx, ok) = run(cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_cursor_reads_through_any_reader(self):
        self.expect('''
            use std::cursor::Cursor;
            use std::ascii::is_alpha;
            fn main() -> i32 {
                var cur = Cursor::new("abc1");
                let word = cur.@take_while(&(), is_alpha);
                if word.len() == 3usize && cur.peek(&()).unwrap_or(0u8) == b'1' && cur.starts_with(&(), "1") { 0 } else { 1 }
            }''')

    def test_slice_set_iterate_and_tuple_order(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::cmp::Ord;
            use std::fmt::Write; use std::fmt::writers;
            fn main() -> i32 {
                var exists 't. (tag, bytes, open) = Buffer!::new().put("abc").bind();
                bytes.set(@tag, 1usize, b'x');
                var it = bytes.iter(tag);
                var sum = 0u32;
                for b in @it {
                    sum = sum + (b as u32);
                }
                let tag = it.finish();
                let set = sum == 97u32 + 120u32 + 99u32;
                open.discharge(tag).dispose();
                let pair = Ord[(u32, u32), (u32, u32), ()]::cmp(&(), &(1u32, 5u32), &(1u32, 7u32));
                let triple = Ord[(u32, u32, bool), (u32, u32, bool), ()]::cmp(&(), &(2u32, 3u32, true), &(2u32, 3u32, false));
                if set && pair.is_lt() && triple.is_gt() { 0 } else { 1 }
            }''')

    def test_zip_leaves_the_longer_side_unread(self):
        self.expect('''
            use std::iter::{range, Iterate}; use std::iter;
            fn main() -> i32 {
                var z = range(0usize, 2usize).zip(range(0usize, 10usize));
                var pairs = 0usize;
                for p in @z {
                    pairs = pairs + 1usize;
                }
                let { a, b, done } = z;
                var b = b;
                let next = (b.@next()).unwrap_or(99usize);
                if pairs == 2usize && next == 2usize { 0 } else { 1 }
            }''')

    def test_split_and_merge_round_trip(self):
        self.expect('''
            use std::owned::Box!;
            fn main() -> i32 {
                let exists 'r. (tag, whole, alloc) = Box!::new((10u32, 20u32)).bind();
                let (fields, parts) = whole.split(tag);
                var tag = fields.discharge(parts);
                let pair = whole.replace(@tag, (1u32, 2u32));
                let back = alloc.discharge(tag).into_value();
                let fallible = match Box!::try_new(5u32) {
                    std::option::Result::Ok(owned) => owned.into_value(),
                    std::option::Result::Err(failed) => 0u32,
                };
                if pair.0 == 10u32 && pair.1 == 20u32 && back.0 == 1u32 && back.1 == 2u32 && fallible == 5u32 { 0 } else { 1 }
            }''')

    def test_readers_of_a_shared_tree_use_slices_and_text(self):
        # A token split from the `Exclusive!`, not the `Exclusive!`, reads a slice's element through `get_ref`
        # and text's bytes through its read methods; the writer comes back once the tree is joined.
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::str::Str;
            fn main() -> i32 {
                var exists 'b. (tag, bytes, open) = Buffer!::new().put("  key=value \\n").bind();
                var exists 'l, 'r. (left, right, split) = tag.split();
                let second = match bytes.get_ref(2usize) {
                    std::option::Option::Some(at) => at.copy(&left),
                    std::option::Option::None => 0u8,
                };
                let whole = bytes.as_str();
                let text = whole.trim(&left);
                let key = text.take(text.find_byte(&right, b'=', 0usize).unwrap_or(0usize));
                let trimmed = key.is(&left, "key") && text.ends_with(&right, whole.slice(6usize, 11usize))
                    && text.get(&left, 0usize).unwrap_or(0u8) == b'k' && text.rfind_byte(&right, b'e').unwrap_or(0usize) == 8usize
                    && text.cmp(&left, key).is_gt() && !text.eq(&right, key) && text.contains(&left, key);
                let searched = whole.trim(&right).is(&left, "key=value") && whole.trim_start(&left).len() == 11usize
                    && whole.trim_end(&right).len() == 11usize && whole.skip(2usize).starts_with(&left, whole.slice(2usize, 5usize))
                    && whole.find(&right, whole.slice(6usize, 8usize), 0usize).unwrap_or(0usize) == 6usize
                    && whole.rfind_byte(&left, b' ').unwrap_or(0usize) == 11usize && whole.byte_or_zero(&right, 99usize) == 0u8;
                var tag = split.discharge((left, right));
                let written = match bytes.get_ref(0usize) {
                    std::option::Option::Some(at) => { at.set(@tag, b'#'); at.copy(&tag) },
                    std::option::Option::None => 0u8,
                };
                open.discharge(tag).dispose();
                if second == b'k' && trimmed && searched && written == b'#' { 0 } else { 1 }
            }''')

    def test_readers_of_a_shared_tree_cannot_write(self):
        self.reject('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            fn main() -> i32 {
                let exists 'b. (tag, bytes, open) = Buffer!::new().put("ab").bind();
                var exists 'l, 'r. (left, right, split) = tag.split();
                match bytes.get_ref(0usize) {
                    std::option::Option::Some(at) => at.set(@left, b'#'),
                    std::option::Option::None => (),
                }
                open.discharge(split.discharge((left, right))).dispose();
                0
            }''', "no instance of Mutate")

    def test_text_of_the_same_bytes_hashes_alike(self):
        # Text over a buffer's bytes, a literal, and that literal planted in a domain hash alike.
        self.expect('''
            use std::arena::Domain!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::hash::{Hash, Hasher, Seed, SipHash, key_eq, key_hash};
            use std::cap::Exclusive!;
            use std::str::Str;
            fn main() -> i32 {
                var exists 'b. (tag, bytes, open) = Buffer!::new().put("name").bind();
                let text = bytes.as_str();
                let literal: Str['static] = "name";
                let seed = std::process::hash_seed();
                var exists 'k. cx = Domain!::new(seed);
                let planted = Str::from_static(&cx, literal);
                let name = Str::from_static(&cx, "name");
                let nam = Str::from_static(&cx, "nam");
                let same = key_hash(&tag, &text, &seed) == key_hash(&(), &literal, &seed) && key_hash(&cx, &planted, &seed) == key_hash(&(), &literal, &seed)
                    && key_eq(&cx, &planted, &name) && !key_eq(&cx, &planted, &nam)
                    && Hash[Str['b], Exclusive!['b], SipHash]::hash(&tag, &text, SipHash::new(seed)).finish() == key_hash(&tag, &text, &seed);
                cx.dispose();
                open.discharge(tag).dispose();
                if same { 0 } else { 1 }
            }''')

    def test_the_hash_is_siphash_1_3_of_the_encoding(self):
        """A key's hash is SipHash-1-3, under the seed, of the bytes its instance writes, little-endian: an
        integer at its own width (`usize` at 64 bits), a `bool` one byte, a byte string its length as 8 bytes and
        then its bytes, the last word padded with zeros, and a tuple its parts in order, across word ends."""
        seed = (0x0706050403020100, 0x0f0e0d0c0b0a0908)
        # The reference vectors' key, and their first SipHash-1-3 output, of the empty message.
        self.assertEqual(siphash13(seed, b""), 0xabac0158050fc4dc)

        def le(value: int, width: int) -> bytes:
            return (value % (1 << (8 * width))).to_bytes(width, "little")

        cases = [
            ("42u64", le(42, 8)),
            ("42usize", le(42, 8)),
            ("42u32", le(42, 4)),
            ("(1u32, true)", le(1, 4) + le(1, 1)),
            ("(0i16 - 2i16, 9u8)", le(-2, 2) + le(9, 1)),
            ("(7u8, 0x0102030405060708u64, 0xabcdu16)", le(7, 1) + le(0x0102030405060708, 8) + le(0xabcd, 2)),
            ("(0x11u8, (0x2233u16, 0x44556677u32), 0i64 - 1i64)", le(0x11, 1) + le(0x2233, 2) + le(0x44556677, 4) + le(-1, 8)),
            ('"aBaBaB"', le(6, 8) + b"aBaBaB" + bytes(2)),
        ]
        text = "0123456789abcdef!"
        for length in range(len(text) + 1):
            data = text[:length].encode()
            cases.append((f'"{text[:length]}"', le(length, 8) + data + bytes(-length % 8)))
        lines = "".join(f"                let h{i} = key_hash(&(), &({key}), &seed);\n                out = out.writef(f\"{{h{i}}}\\n\");\n"
                        for i, (key, _) in enumerate(cases))
        self.expect('''
            use std::hash::{Hash, Seed, key_hash};
            use std::io::{Error!, stdout};
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Result;
            fn main() -> Result[(), Error!] {
                let seed = Seed::new(''' + f"{seed[0]}u64, {seed[1]}u64" + ''');
                var out = stdout();
''' + lines + '''                out.dispose()
            }''', stdout="".join(f"{siphash13(seed, data)}\n" for _, data in cases))

    def test_keys_that_collide_under_a_multiply_add_hash_do_not_collide(self):
        """`aB` and `b!` make the same `acc * 33 + b`, and so do any two keys that swap one for the other: 4096
        keys of 12 such pairs once shared one hash. Under each seed they spread over the buckets as random keys
        do, so no bucket of 4096 holds more than a handful, and the three keys of the review are apart."""
        result = self.run_program('''
            use std::buffer::Buffer!;
            use std::hash::{Hash, Seed, key_hash};
            use std::collections::vec::Vec!;

            use std::io::{Error!, stdout};
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Result;
            fn most_in_one_bucket(seed: Seed) -> u32 {
                var counts = Vec![u32]::new();
                var b = 0usize;
                while b < 4096usize {
                    counts.@push(0u32);
                    b = b + 1usize;
                }
                var most = 0u32;
                var i = 0usize;
                while i < 4096usize {
                    var key = Buffer!::new();
                    var bit = 0usize;
                    while bit < 12usize {
                        key = if (i >> bit) % 2usize == 0usize { key.put("aB") } else { key.put("b!") };
                        bit = bit + 1usize;
                    }
                    var exists 'k. (tag, bytes, open) = key.bind();
                    let text = bytes.as_str();
                    let bucket = (key_hash(&tag, &text, &seed) % 4096u64) as usize;
                    open.discharge(tag).dispose();
                    let before = counts.&at(bucket);
                    let n = before + 1u32;
                    counts.@set(bucket, n);
                    if n > most {
                        most = n;
                    }
                    i = i + 1usize;
                }
                counts.dispose();
                most
            }
            fn apart(seed: Seed) -> bool {
                let a = key_hash(&(), &"aBaBaB", &seed);
                let b = key_hash(&(), &"b!b!b!", &seed);
                let c = key_hash(&(), &"aBb!aB", &seed);
                a != b && b != c && a != c
            }
            fn main() -> Result[(), Error!] {
                var out = stdout();
                let s0 = Seed::new(0u64, 0u64);
                let s1 = Seed::new(1u64, 2u64);
                let s2 = Seed::new(18446744073709551615u64, 12345u64);
                let s3 = std::process::hash_seed();
                out = out.writef(f"{most_in_one_bucket(s0)} {most_in_one_bucket(s1)} {most_in_one_bucket(s2)} {most_in_one_bucket(s3)}\\n");
                let all_apart = if apart(s0) && apart(s1) && apart(s2) && apart(s3) { 1u32 } else { 0u32 };
                out = out.writef(f"{all_apart}\\n");
                out.dispose()
            }''')
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        loads, apart = result.stdout.splitlines()
        self.assertEqual(apart, "1")
        for load in loads.split():
            self.assertLessEqual(int(load), 16, loads)

    def test_a_hosted_program_draws_one_seed(self):
        """`std::process::hash_seed` is the same throughout a process, and another process draws another: a
        string hashed twice in one run hashes alike, and differently in the next run."""
        source = '''
            use std::hash::{Hash, Seed, key_hash};
            use std::process::hash_seed;
            use std::io::{Error!, stdout};
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Result;
            fn main() -> Result[(), Error!] {
                let first = key_hash(&(), &"a fixed string", &(hash_seed()));
                let second = key_hash(&(), &"a fixed string", &(hash_seed()));
                var out = stdout();
                out = out.writef(f"{first} {second}\\n");
                out.dispose()
            }'''
        runs = []
        for _ in range(2):
            result = self.run_program(source)
            self.assertEqual(result.returncode, 0, result.stderr[:500])
            first, second = result.stdout.split()
            self.assertEqual(first, second)
            runs.append(first)
        self.assertNotEqual(runs[0], runs[1])

    @unittest.skipUnless(shutil.which("strace"), "strace not installed")
    def test_only_a_program_that_reads_the_seed_asks_for_entropy(self):
        """The seed is drawn on its first read: a program that never hashes makes no blocking `getrandom`
        call, and one that reads the seed twice makes one (`getentropy`'s, with no flags). The C library's
        own start-up asks too, every program alike, but with `GRND_NONBLOCK`, which never waits."""
        def getrandom_calls(source: str) -> int:
            with tempfile.TemporaryDirectory(prefix="kursal-strace-") as base:
                trace = Path(base) / "trace"
                result = self.run_program(source, runner=("strace", "-f", "-qq", "-e", "trace=getrandom", "-o", str(trace)))
                self.assertEqual(result.returncode, 0, result.stderr[:500])
                return sum(re.search(r"getrandom\(.*, \d+, 0\) = ", line) is not None for line in trace.read_text().splitlines())
        self.assertEqual(getrandom_calls('''
            use std::io::print;
            fn main() { print("no hashing\\n").ignore(); }'''), 0)
        self.assertEqual(getrandom_calls('''
            use std::hash::key_hash;
            use std::process::hash_seed;
            fn main() -> i32 {
                let a = key_hash(&(), &1u64, &(hash_seed()));
                let b = key_hash(&(), &1u64, &(hash_seed()));
                if a == b { 0 } else { 1 }
            }'''), 1)

    def test_threads_reading_the_seed_first_see_one_seed(self):
        """Threads that each read the seed first, at once, wait for one draw and see the same seed."""
        self.expect('''
            use std::hash::key_hash;
            use std::process::hash_seed;
            use std::thread::{Thread!, spawn};
            use std::option::Result;
            fn hashed() -> u64 { key_hash(&(), &"a fixed string", &(hash_seed())) }
            fn started() -> Thread![u64] {
                match spawn(|| -> u64 { hashed() }) {
                    Result::Ok(t) => t,
                    Result::Err(failed) => {
                        let (f, error) = failed;
                        error.dispose();
                        std::process::exit(2)
                    },
                }
            }
            fn main() -> i32 {
                let a = started();
                let b = started();
                let c = started();
                let d = started();
                let here = hashed();
                let (x, y, z, w) = (a.join(), b.join(), c.join(), d.join());
                if x == here && y == here && z == here && w == here { 0 } else { 1 }
            }''')

    def test_a_freestanding_map_needs_no_new_c_symbol(self):
        """C made for a freestanding target (`kursal c --entry`, not hosted) of a program with a `HashMap!`
        and an arena's `ArenaMap`, seeded by the program, calls only what `alloc` declares: no seed, no
        randomness, nothing of `lib/libc`."""
        source = '''
            use alloc::arena::Domain!;
            use alloc::collections::arena_map::ArenaMap;
            use alloc::collections::hashmap::HashMap!;
            use core::hash::Seed;
            use core::option::Option;
            fn main() -> i32 {
                let seed = Seed::new(1u64, 2u64);
                var m = HashMap![u64, u64]::new(seed);
                let old = m.@insert(&(), 7u64, 8u64);
                let k = 7u64;
                let seven = m.&at(&(), &k);
                m.dispose();
                var exists 'k. cx = Domain!::new(seed);
                let a: ArenaMap[u32, u32, core::hash::Seed, 'k] = ArenaMap::new(@cx);
                let none = a.insert(@cx, 1u32, 2u32);
                let two = a.at(&cx, 1u32);
                cx.dispose();
                (seven + (two as u64)) as i32
            }'''
        with tempfile.TemporaryDirectory(prefix="kursal-std-") as base:
            directory = Path(base)
            package(directory, source, ("core", "alloc"))
            resolver, sigs, program = lowered(directory)
            c_file, o_file = directory / "main.c", directory / "main.o"
            c_file.write_text(emit_c(program, check_program(program), program.entry))
            # Without the C compiler's own stack protector, which a distribution may turn on by default
            # and which a freestanding program supplies or turns off: what is left is what the program's
            # own C calls.
            built = subprocess.run([c_compiler(), *FLAGS, "-fno-stack-protector", "-c", str(c_file), "-o", str(o_file)],
                                   capture_output=True, text=True)
            self.assertEqual(built.returncode, 0, built.stderr[:500])
            symbols = subprocess.run(["nm", "-u", str(o_file)], capture_output=True, text=True, check=True).stdout.split()
        # macOS puts an underscore before every C symbol
        undefined = {name.removeprefix("_") if sys.platform == "darwin" else name for name in symbols if name != "U"}
        self.assertLessEqual(undefined, {"kur_heap_allocate", "kur_heap_reallocate", "kur_heap_free", "memcpy",
                                         "memmove", "memset", "memcmp"})

    def test_a_program_allocates_from_the_heap_its_package_names(self):
        """The package whose manifest has a `[package.heap]` names the C functions `alloc::heap` allocates,
        resizes and frees with: a freestanding program, with no `libc`, grows a vector through a heap of its
        own, which counts its blocks and calls, and frees it there."""
        source = '''
            use alloc::collections::vec::Vec!;
            extern "C" fn counted_blocks() -> u64;
            extern "C" fn counted_calls() -> u64;
            fn main() -> i32 {
                var v: Vec![u64] = Vec!::new();
                var i = 0u64;
                while i < 100u64 {
                    v.@push(i);
                    i = i + 1u64;
                }
                let held = unsafe counted_blocks();
                v.dispose();
                if held == 1u64 && unsafe counted_blocks() == 0u64 && unsafe counted_calls() > 2u64 { 0 } else { 1 }
            }'''
        heap = """
            #include <stdint.h>
            #include <stdlib.h>
            static uint64_t blocks, calls;
            void *counted_allocate(size_t size) { blocks++; calls++; return malloc(size); }
            void *counted_reallocate(void *block, size_t size) { calls++; return realloc(block, size); }
            void counted_free(void *block) { blocks--; calls++; free(block); }
            uint64_t counted_blocks(void) { return blocks; }
            uint64_t counted_calls(void) { return calls; }
        """
        with tempfile.TemporaryDirectory(prefix="kursal-std-") as base:
            directory = Path(base)
            package(directory, source, ("core", "alloc"))
            manifest = (directory / "kur.toml").read_text().replace(
                MANIFEST, MANIFEST + 'c_sources=["heap.c"]\n[package.heap]\nallocate="counted_allocate"\n'
                                     'reallocate="counted_reallocate"\nfree="counted_free"\n')
            (directory / "kur.toml").write_text(manifest)
            (directory / "heap.c").write_text(heap)
            resolver, sigs, program = lowered(directory)
            c_file, executable = directory / "main.c", directory / "main"
            c_file.write_text(emit_c(program, check_program(program), program.entry, runtime_of(resolver.packages)))
            c_sources, flags = linked(resolver.packages)
            built = subprocess.run(cc_command([str(c_file), *c_sources], str(executable), *flags), capture_output=True, text=True)
            self.assertEqual(built.returncode, 0, built.stderr[:500])
            ran = subprocess.run([str(executable)], capture_output=True, text=True, timeout=60)
        self.assertEqual(ran.returncode, 0, ran.stderr[:500])

    def test_c_strings_read_their_bytes_safely(self):
        self.expect('''
            use std::process::Args;
            use std::option::Option;
            fn main(args: Args) -> i32 {
                match args.get(1usize) {
                    Option::Some(arg) => if arg.len() == 5usize && arg.bytes().is(&(), "hello") && args.bytes(1usize).unwrap().is(&(), "hello") { 0 } else { 1 },
                    Option::None => 2,
                }
            }''', args=("hello",))

    # ------------------------------------------------------ collections API --

    def test_vectors_sort_stably_and_edit_in_place(self):
        self.expect('''
            use std::collections::vec::Vec!;
            use std::cmp::Order;
            fn by_first(a: (u32, u32), b: (u32, u32)) -> Order {
                if a.0 < b.0 { Order::Less } else if a.0 > b.0 { Order::Greater } else { Order::Equal }
            }
            fn main() -> i32 {
                var v = Vec![(u32, u32)]::new();
                var i = 0u32;
                while i < 40u32 {
                    v.@push((i % 3u32, i));
                    i = i + 1u32;
                }
                v.@sort_by(&(), &|&n, a: (u32, u32), b: (u32, u32)| by_first(a, b));
                var stable = true;
                var j = 1usize;
                while j < 40usize {
                    let a = v.&at(j - 1usize);
                    let b = v.&at(j);
                    stable = stable && (a.0 < b.0 || (a.0 == b.0 && a.1 < b.1));
                    j = j + 1usize;
                }
                v.@set(0usize, (9u32, 9u32));
                let set = v.&at(0usize).0 == 9u32 && v.&last().unwrap_or((0u32, 0u32)).1 == 38u32;
                v.@truncate(2usize);
                let truncated = v.&len() == 2usize && !v.&is_empty();
                v.@clear();
                let cleared = v.&is_empty();
                v.dispose();
                var w = Vec![u32]::new();
                w.@push(5u32);
                w.@push(1u32);
                w.@push(4u32);
                w.@sort();
                var u = Vec![u32]::new();
                u.@push(5u32);
                u.@push(1u32);
                u.@push(4u32);
                u.@sort_unstable();
                let sorted = w.&at(0usize) == 1u32 && w.&at(2usize) == 5u32 && u.&at(1usize) == 4u32;
                w.dispose();
                u.dispose();
                if stable && set && truncated && cleared && sorted { 0 } else { 1 }
            }''')

    def test_sorts_keep_order_and_elements_on_every_shape(self):
        # Every length up to past the small sorts' thresholds (their networks of 4, 9 and 13, the halves
        # of 8 and 16) and the pivot's, some long ones, and every pattern quicksorts handle apart: each sort orders the elements and keeps them all (a sum and an xor),
        # and the stable one keeps equal keys in their first order. Linear elements sort unstably by
        # moves alone: disposing of each buffer once afterwards frees each block once.
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::vec::Vec!;
            use std::cmp::Order;
            use std::fmt::Write; use std::fmt::writers;
            fn next(s: u64) -> u64 {
                var x = s ^ (s << 13u64);
                x = x ^ (x >> 7u64);
                x ^ (x << 17u64)
            }
            // Element `i` of `n` in pattern `k`: random, few distinct, ascending, descending, organ pipe, all equal.
            fn value(k: u32, i: u64, n: u64, r: u64) -> u64 {
                if k == 0u32 { r } else if k == 1u32 { r % 4u64 } else if k == 2u32 { i } else if k == 3u32 { n - i }
                else if k == 4u32 { if i < n / 2u64 { i } else { n - i } } else { 7u64 }
            }
            fn order(a: u64, b: u64) -> Order {
                if a < b { Order::Less } else if a > b { Order::Greater } else { Order::Equal }
            }
            fn check(n: u64, k: u32, seed: u64) -> bool {
                var s = seed;
                var stable = Vec![u64]::new();
                var unstable = Vec![u64]::new();
                var pairs = Vec![(u64, u64)]::new();
                var sum = 0u64;
                var xor = 0u64;
                var i = 0u64;
                while i < n {
                    s = next(s);
                    let v = value(k, i, n, s);
                    stable.@push(v);
                    unstable.@push(v);
                    pairs.@push((v % 8u64, i));
                    sum = sum + v;
                    xor = xor ^ v;
                    i = i + 1u64;
                }
                stable.@sort();
                unstable.@sort_unstable();
                pairs.@sort_by(&(), &|&none, a: (u64, u64), b: (u64, u64)| order(a.0, b.0));
                var ok = true;
                var sums = (0u64, 0u64, 0u64, 0u64);
                var j = 0usize;
                while j < (n as usize) {
                    let a = stable.&at(j);
                    let b = unstable.&at(j);
                    sums = (sums.0 + a, sums.1 ^ a, sums.2 + b, sums.3 ^ b);
                    if j > 0usize {
                        let p = pairs.&at(j - 1usize);
                        let q = pairs.&at(j);
                        ok = ok && stable.&at(j - 1usize) <= a && unstable.&at(j - 1usize) <= b
                            && (p.0 < q.0 || (p.0 == q.0 && p.1 < q.1));
                    }
                    j = j + 1usize;
                }
                stable.dispose();
                unstable.dispose();
                pairs.dispose();
                ok && sums.0 == sum && sums.1 == xor && sums.2 == sum && sums.3 == xor
            }
            fn by_len(&a: Buffer!, &b: Buffer!) -> Order {
                order((a.&len() as u64), (b.&len() as u64))
            }
            fn main() -> i32 {
                var failures = 0i32;
                var k = 0u32;
                while k < 6u32 {
                    var t = 0usize;
                    while t < 74usize {
                        let n = if t < 71usize { t as u64 } else if t == 71usize { 100u64 } else if t == 72usize { 1000u64 }
                            else { 5000u64 };
                        if !check(n, k, 88172645463325252u64 + (n * 31u64) + (k as u64)) { failures = failures + 1i32; }
                        t = t + 1usize;
                    }
                    k = k + 1u32;
                }
                var buffers = Vec![Buffer!]::new();
                var i = 0usize;
                while i < 300usize {
                    var b = Buffer!::new();
                    var len = (i * 7919usize) % 300usize;
                    while len > 0usize {
                        b = b.put("x");
                        len = len - 1usize;
                    }
                    buffers.@push(b);
                    i = i + 1usize;
                }
                buffers.@sort_unstable_by(&|&a: Buffer!, &b: Buffer!| by_len(&a, &b));
                var j = 0usize;
                var lens_ok = true;
                while true {
                    let b = match buffers.@pop() {
                        Some(b) => b,
                        None => break,
                    };
                    j = j + 1usize;
                    lens_ok = lens_ok && b.&len() == 300usize - j;
                    b.dispose();
                }
                buffers.dispose();
                if failures == 0i32 && lens_ok && j == 300usize { 0 } else { 1 }
            }''')

    def test_a_stable_sort_keeps_every_element_under_an_order_that_is_not_one(self):
        # A merge from both ends at once can take an element twice and skip another when its two ends'
        # answers contradict each other: the usual partial comparator on floats holding NaN, or one
        # that answers at random, must still give back each element once, in some order.
        self.expect('''
            use std::collections::vec::Vec!;
            use std::cmp::Order;
            fn next(s: u64) -> u64 {
                var x = s ^ (s << 13u64);
                x = x ^ (x >> 7u64);
                x ^ (x << 17u64)
            }
            fn main() -> i32 {
                var failures = 0i32;
                var seed = 88172645463325252u64;
                var n = 2usize;
                while n < 120usize {
                    var floats = Vec![f64]::new();
                    var ints = Vec![u64]::new();
                    var sum = 0u64;
                    var xor = 0u64;
                    var total = 0u64;
                    var nans = 0usize;
                    var i = 0usize;
                    while i < n {
                        seed = next(seed);
                        let v = seed % 1000u64;
                        let nan = seed % 5u64 == 0u64;
                        floats.@push(if nan { 0.0 / 0.0 } else { v as f64 });
                        nans = nans + (if nan { 1usize } else { 0usize });
                        sum = sum + (if nan { 0u64 } else { v });
                        ints.@push(v);
                        xor = xor ^ v;
                        total = total + v;
                        i = i + 1usize;
                    }
                    floats.@sort_by(&(), &|&none, a: f64, b: f64| if a < b { Order::Less } else if a > b { Order::Greater } else { Order::Equal });
                    // An answer for each ordered pair, at random: neither transitive nor antisymmetric.
                    ints.@sort_by(&seed, &|&salt, a: u64, b: u64| {
                        let c = next(salt ^ (a * 1000003u64) ^ (b * 7919u64) ^ 1u64);
                        if c % 3u64 == 0u64 { Order::Less } else if c % 3u64 == 1u64 { Order::Greater } else { Order::Equal }
                    });
                    var float_sum = 0u64;
                    var float_nans = 0usize;
                    var int_xor = 0u64;
                    var int_sum = 0u64;
                    var j = 0usize;
                    while j < n {
                        let f = floats.&at(j);
                        if f.is_nan() { float_nans = float_nans + 1usize; } else { float_sum = float_sum + (f as u64); }
                        let k = ints.&at(j);
                        int_xor = int_xor ^ k;
                        int_sum = int_sum + k;
                        j = j + 1usize;
                    }
                    if float_sum != sum || float_nans != nans || int_xor != xor || int_sum != total { failures = failures + 1i32; }
                    floats.dispose();
                    ints.dispose();
                    n = n + 1usize;
                }
                failures
            }''')

    def test_vector_at_stops_on_a_miss(self):
        result = self.run_program('''
            use std::collections::vec::Vec!;
            fn main() -> i32 {
                var v = Vec![u32]::new();
                v.@push(1u32);
                let x = v.&at(1usize);
                v.dispose();
                0
            }''')
        self.assertLess(result.returncode, 0)

    def test_running_out_of_memory_traps_and_says_where(self):
        # A request the heap cannot meet traps like a failed check: what standard output holds is
        # written, then the function that asked, before the trap instruction stops the process.
        result = self.run_program('''
            use std::io::stdout;
            use std::fmt::Write; use std::fmt::writers;
            use std::collections::vec::Vec!;
            fn main() -> i32 {
                var out = stdout();
                out = out.writef(f"before\\n");
                let v = Vec![u8]::with_capacity(!0usize);
                v.dispose();
                out.dispose().ignore();
                0
            }''')
        self.assertLess(result.returncode, 0)
        self.assertEqual((result.stdout, result.stderr), ("before\n", "trap in alloc::collections::vec_impl::VecIn!::with_capacity_in\n"))

    def test_a_trap_writes_standard_output_and_says_where(self):
        # Into a pipe, standard output waits in its buffer: a trap writes it out, as an exit does, then
        # names the function it is in, by its Kursal path, before the trap instruction stops the process.
        result = self.run_program('''
            use std::io::stdout;
            use std::fmt::Write; use std::fmt::writers;
            use std::collections::vec::Vec!;
            fn divide(a: u32, b: u32) -> u32 { a / b }
            fn main() -> i32 {
                var v = Vec![u32]::new();
                v.@push(1u32);
                var out = stdout();
                var i = 0usize;
                while i < 3usize {
                    out = out.writef(f"item {i}\\n");
                    let x = v.&at(i);
                    i = i + 1usize;
                }
                v.dispose();
                out.dispose().ignore();
                divide(1u32, 0u32) as i32
            }''')
        self.assertLess(result.returncode, 0)
        self.assertEqual((result.stdout, result.stderr), ("item 0\nitem 1\n", "trap in alloc::collections::vec_impl::VecIn!::at\n"))
        result = self.run_program('''
            fn divide(a: u32, b: u32) -> u32 { a / b }
            fn main() -> i32 { divide(1u32, 0u32) as i32 }''')
        self.assertLess(result.returncode, 0)
        self.assertEqual(result.stderr, "trap in t::divide\n")
        # A copy of a function for the function value it is given is named as the function.
        result = self.run_program('''
            fn same(x: u32) -> u32 { x }
            fn apply(f: fn(u32) -> u32, x: u32) -> u32 { let y = f(x); x / (y - x) }
            fn main() -> i32 { apply(same, 1u32) as i32 }''')
        self.assertLess(result.returncode, 0)
        self.assertEqual(result.stderr, "trap in t::apply\n")

    def test_owned_maps_look_up_by_place(self):
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::dispose::Discharge;
            use std::option::Option;
            // A `Ref` to the value, through the bound map's view.
            fn find(@named: HashMap![u32, u32], &probe: u32) -> bool {
                let exists 'k. (tag, view, bound) = named.bind();
                let found = match view.get_ref(&tag, &(), &probe) { Option::Some(r) => r.copy(&tag) == 11u32, Option::None => false };
                named = bound.discharge(tag);
                found
            }
            fn main() -> i32 {
                var m = HashMap![u32, u32]::new(std::process::hash_seed());
                let cx = ();
                let one = 1u32;
                let two = 2u32;
                let none = m.@insert(&(), 1u32, 10u32);
                let replaced = match m.@insert(&(), 1u32, 11u32) { Option::Some(kv) => kv.1 == 10u32, Option::None => false };
                let looked = m.&contains(&(), &one) && !m.&contains(&(), &two) && m.&at(&(), &one) == 11u32 && (m.&get(&(), &two)).is_none();
                let found = find(@m, &one) && !find(@m, &two);
                let updated = (m.@update(&(), &one, @|@v| { let old = v; v = v + 1u32; old })).unwrap_or(0u32) == 11u32 && m.&at(&(), &one) == 12u32;
                let removed = match m.@remove(&(), &one) { Option::Some(kv) => kv.1 == 12u32, Option::None => false };
                let empty = m.&is_empty();
                let none2 = m.@insert(&(), 3u32, 30u32);
                m.@clear();
                let cleared = m.&is_empty() && m.&len() == 0usize;
                m.dispose();
                if replaced && looked && found && updated && removed && empty && cleared { 0 } else { 1 }
            }''')

    def test_maps_hash_with_a_builder_of_the_programs_own(self):
        # A hash of the program's own, FNV-1a without a key, for keys an attacker cannot choose: an
        # `HashMapIn!` is made with its builder, and an `ArenaMap` makes its own from the arena's seed,
        # which FNV ignores. The maps work as under SipHash, and the hash is the program's: the empty
        # key's is FNV's offset basis.
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::ArenaMap;
            use std::collections::hashmap::HashMapIn!;
            use std::hash::{BuildHash, Hasher, Seed, key_hash};
            use std::option::Option;
            struct Fnv { h: u64 }
            fn byte(h: u64, b: u64) -> u64 { (h ^ (b % 256u64)) * 0x0000_0100_0000_01b3u64 }
            instance Hasher[Fnv] {
                fn write_u64(state: Fnv, v: u64) -> Fnv {
                    var h = state.h;
                    var i = 0u64;
                    while i < 8u64 { h = byte(h, v >> (i * 8u64)); i = i + 1u64; }
                    Fnv.{ h }
                }
                fn write_u32(state: Fnv, v: u32) -> Fnv { state.write_u64(v as u64) }
                fn write_u16(state: Fnv, v: u16) -> Fnv { state.write_u64(v as u64) }
                fn write_u8(state: Fnv, v: u8) -> Fnv { Fnv.{ h: byte(state.h, v as u64) } }
                fn finish(state: Fnv) -> u64 { state.h }
            }
            struct FnvHash {}
            instance BuildHash[FnvHash -> Fnv] {
                fn from_seed(seed: Seed) -> FnvHash { FnvHash.{} }
                fn start(&builder: FnvHash) -> Fnv { Fnv.{ h: 0xcbf2_9ce4_8422_2325u64 } }
            }
            fn main() -> i32 {
                var m = HashMapIn![u32, u32, FnvHash, 'static]::new(FnvHash.{});
                var i = 0u32;
                while i < 100u32 { let none = m.@insert(&(), i, i * 2u32); i = i + 1u32; }
                let owned = m.&len() == 100usize && m.&at(&(), &(7u32)) == 14u32 && (m.&get(&(), &(100u32))).is_none();
                m.dispose();
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let a: ArenaMap[u64, u64, FnvHash, 'k] = ArenaMap::new(@cx);
                var j = 0u64;
                while j < 100u64 { let none = a.insert(@cx, j, j + 1u64); j = j + 1u64; }
                let arena = a.len(&cx) == 100usize && a.at(&cx, 41u64) == 42u64;
                cx.dispose();
                let basis = key_hash(&(), &(), &(FnvHash.{})) == 0xcbf2_9ce4_8422_2325u64;
                if owned && arena && basis { 0 } else { 1 }
            }''')

    def test_owned_maps_are_visited_cleared_and_searched_by_a_probe(self):
        # Counting the words of a text in a map keyed by `Buffer!`: a word seen before is found through a
        # view of the text, with no key built for it; the map is visited in place, twice, and cleared,
        # keeping its room.
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::cap::Exclusive!;
            use std::str::Str;
            use std::cursor::Cursor;
            use std::option::Option;
            forall 'b.
            fn count(@m: HashMap![Buffer!, u64], &tag: Exclusive!['b], word: Str['b]) {
                let bumped = m.@update(&tag, &word, @|@n| { n = n + 1u64; });
                if bumped.is_none() {
                    match m.@insert(&tag, Buffer!::new().write(&tag, word), 1u64) {
                        Option::Some(old) => { let (k, v) = old; k.dispose(); },
                        Option::None => (),
                    }
                }
            }
            fn main() -> i32 {
                var m = HashMap![Buffer!, u64]::new(std::process::hash_seed());
                var exists 'b. (tag, bytes, open) = Buffer!::new().put("to be or not to be again").bind();
                let text = bytes.as_str();
                var tag = tag;
                var cur = Cursor::new(text);
                var words = 0usize;
                while words < 6usize {
                    match cur.@word(&tag) {
                        Option::Some(word) => count(@m, &tag, word),
                        Option::None => (),
                    }
                    words = words + 1usize;
                }
                let probe = text.take(2usize);
                let to = (m.&get(&tag, &probe)).unwrap_or(0u64);
                let doubled = (m.@update(&tag, &probe, @|@n| { let old = n; n = n * 2u64; old })).unwrap_or(0u64);
                var total = (0u64, 0usize);
                m.@each(@|@word, @n| {
                    let (sum, letters) = total;
                    total = (sum + n, letters + word.&len());
                });
                m.@each(@|@word, @n| { n = n + 100u64; });
                var shown = Buffer!::new();
                m.@each(@|@word, @n| {
                    if n > 103u64 {
                        shown = shown.put(word.&clone()).put("=").put(n);
                    }
                });
                let before = m.&len();
                m.@clear();
                let cleared = m.&is_empty() && (m.&get(&tag, &probe)).is_none();
                count(@m, &tag, text.skip(19usize));
                let after = m.&len();
                open.discharge(tag).dispose();
                m.dispose();
                let (sum, letters) = total;
                var exists 's. (stag, sbytes, sopen) = shown.bind();
                let one = sbytes.as_str().is(&stag, "to=104");
                sopen.discharge(stag).dispose();
                if to == 2u64 && doubled == 2u64 && sum == 8u64 && letters == 9usize && one && before == 4usize && cleared && after == 1usize { 0 } else { 1 }
            }''')

    def test_maps_of_copy_entries_clear_in_place(self):
        self.expect('''
            use std::collections::hashmap::HashMap!;
            fn main() -> i32 {
                var m = HashMap![u32, u32]::new(std::process::hash_seed());
                var i = 0u32;
                while i < 100u32 {
                    let old = m.@insert(&(), i, i * 2u32);
                    i = i + 1u32;
                }
                m.@clear();
                let empty = m.&is_empty();
                let again = m.@insert(&(), 7u32, 1u32);
                let seven = 7u32;
                let found = m.&at(&(), &seven) == 1u32 && m.&len() == 1usize;
                m.dispose();
                if empty && found { 0 } else { 1 }
            }''')

    def test_vectors_insert_remove_swap_and_reverse(self):
        # Linear elements move: `insert` and `remove` shift the rest, `swap` and `reverse` exchange them.
        self.expect('''
            use std::collections::vec::Vec!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Option;
            fn label(n: u64) -> Buffer! { Buffer!::new().put(n) }
            fn drop(b: Buffer!) { b.dispose(); }
            fn main() -> i32 {
                var v = Vec![Buffer!]::new();
                v.@insert(0usize, label(1u64));
                v.@insert(1usize, label(3u64));
                v.@insert(1usize, label(2u64));
                v.@insert(0usize, label(0u64));
                v.@swap(0usize, 3usize);
                v.@reverse();
                let taken = match v.@remove(1usize) {
                    Option::Some(b) => { var b = b; let n = b.&len(); b.dispose(); n },
                    Option::None => 9usize,
                };
                let missed = match v.@remove(7usize) {
                    Option::Some(b) => { b.dispose(); false },
                    Option::None => true,
                };
                var shown = Buffer!::new();
                while !v.&is_empty() {
                    match v.@pop() {
                        Option::Some(b) => { shown = shown.put(b); },
                        Option::None => (),
                    }
                }
                v.dispose_with(drop);
                var n = Vec![u32]::new();
                n.@push(5u32);
                n.@push(6u32);
                n.@push(7u32);
                let copies = (n.&first()).unwrap_or(0u32) == 5u32 && n.&contains(&(), 6u32) && !n.&contains(&(), 8u32);
                n.dispose();
                var raw = Vec![u32]::new();
                raw.@push(4u32);
                let exists 'k. (tag, view, bound) = raw.bind();
                let branded = (view.get(&tag, 0usize)).unwrap_or(0u32) == 4u32 && view.at(&tag, 0usize) == 4u32 && (view.get(&tag, 1usize)).is_none();
                bound.discharge(tag).dispose();
                var exists 'b. (btag, bytes, open) = shown.bind();
                let order = bytes.as_str().is(&btag, "310");
                open.discharge(btag).dispose();
                if taken == 1usize && missed && order && copies && branded { 0 } else { 1 }
            }''')

    def test_vector_insert_past_the_end_stops(self):
        result = self.run_program('''
            use std::collections::vec::Vec!;
            fn main() -> i32 {
                var v = Vec![u32]::new();
                v.@insert(1usize, 5u32);
                v.dispose();
                0
            }''')
        self.assertLess(result.returncode, 0)

    def test_vector_remove_out_of_range_moves_nothing(self):
        # An index past the end, `usize::MAX` included (whose `+ 1` wraps to 0), finds nothing and
        # leaves every element where it was, on a vector of linear elements and on one of copies.
        self.expect('''
            use std::collections::vec::Vec!;
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Option;
            fn label(n: u64) -> Buffer! { Buffer!::new().put(n) }
            fn drop(b: Buffer!) { b.dispose(); }
            fn main() -> i32 {
                var v = Vec![Buffer!]::new();
                v.@push(label(1u64));
                v.@push(label(2u64));
                v.@push(label(3u64));
                var missed = true;
                match v.@remove(usize::MAX) { Option::Some(b) => { b.dispose(); missed = false; }, Option::None => (), }
                match v.@remove(3usize) { Option::Some(b) => { b.dispose(); missed = false; }, Option::None => (), }
                var shown = Buffer!::new();
                while !v.&is_empty() {
                    match v.@pop() {
                        Option::Some(b) => { shown = shown.put(b); },
                        Option::None => (),
                    }
                }
                v.dispose_with(drop);
                var raw = Vec![u64]::new();
                raw.@push(7u64);
                let none = raw.@remove(usize::MAX);
                let none2 = raw.@remove(1usize);
                let kept = raw.&len() == 1usize && (raw.&get(0usize)).unwrap_or(0u64) == 7u64;
                raw.dispose();
                var exists 'b. (btag, bytes, open) = shown.bind();
                let order = bytes.as_str().is(&btag, "321");
                open.discharge(btag).dispose();
                if missed && none.is_none() && none2.is_none() && kept && order { 0 } else { 1 }
            }''')

    def test_maps_agree_with_a_model_under_churn(self):
        # 20000 random inserts, replacements, removals, lookups and updates over 512 keys, checked against
        # an array of the values each key should have: the removed slots pile up, and the table is built
        # again both larger and at its own size. A second map holds the same entries as linear buffers, each
        # as long as its value modulo 37, so every entry it hands back is checked by length and disposed of.
        # Then a visit, a partial drain disposed of with entries left, `clear`, and the map used again.
        self.expect('''
            use std::buffer::Buffer!;
            use std::collections::hashmap::HashMap!;
            use std::collections::vec::Vec!;
            use std::fmt::Write; use std::fmt::writers;
            use std::option::Option;
            fn next(s: u64) -> u64 {
                var x = s ^ (s << 13u64);
                x = x ^ (x >> 7u64);
                x ^ (x << 17u64)
            }
            fn buffer(v: u64) -> Buffer! {
                var b = Buffer!::new();
                var n = v % 37u64;
                while n > 0u64 {
                    b = b.put("x");
                    n = n - 1u64;
                }
                b
            }
            // Whether `b`, handed back for a key whose value was `v`, is its buffer; disposes of it.
            fn is_buffer_of(b: Buffer!, v: u64) -> bool {
                let ok = (b.&len() as u64) == v % 37u64;
                b.dispose();
                ok
            }
            fn main() -> i32 {
                var m = HashMap![u64, u64]::new(std::process::hash_seed());
                var bufs = HashMap![u64, Buffer!]::new(std::process::hash_seed());
                // model[k] is 0 for an absent key, its value + 1 otherwise.
                var model = Vec![u64]::new();
                var i = 0usize;
                while i < 512usize {
                    model.@push(0u64);
                    i = i + 1usize;
                }
                var s = 88172645463325252u64;
                var bad = 0u32;
                var live = 0usize;
                var step = 0u32;
                while step < 20000u32 {
                    s = next(s);
                    // Few keys early, all of them later: the map grows, then churns at a steady size.
                    let range = if step < 4000u32 { 64u64 } else { 512u64 };
                    let idx = ((s >> 8u64) % range) as usize;
                    let key = (idx as u64) * 11400714819323198485u64;
                    let want = model.&at(idx);
                    let op = s % 8u64;
                    let v = s >> 20u64;
                    if op < 3u64 {
                        match m.@insert(&(), key, v) {
                            Option::Some(old) => { if want == 0u64 || old.0 != key || old.1 != want - 1u64 { bad = bad + 1u32; } },
                            Option::None => { if want != 0u64 { bad = bad + 1u32; } live = live + 1usize; },
                        }
                        match bufs.@insert(&(), key, buffer(v)) {
                            Option::Some(old) => { let (k, b) = old; if !is_buffer_of(b, want - 1u64) || k != key { bad = bad + 1u32; } },
                            Option::None => (),
                        }
                        model.@set(idx, v + 1u64);
                    } else if op < 5u64 {
                        match m.@remove(&(), &key) {
                            Option::Some(old) => { if want == 0u64 || old.1 != want - 1u64 { bad = bad + 1u32; } live = live - 1usize; },
                            Option::None => { if want != 0u64 { bad = bad + 1u32; } },
                        }
                        match bufs.@remove(&(), &key) {
                            Option::Some(old) => { let (k, b) = old; if !is_buffer_of(b, want - 1u64) { bad = bad + 1u32; } },
                            Option::None => (),
                        }
                        model.@set(idx, 0u64);
                    } else if op < 7u64 {
                        let got = match m.&get(&(), &key) { Option::Some(x) => x + 1u64, Option::None => 0u64 };
                        if got != want || bufs.&contains(&(), &key) != (want != 0u64) { bad = bad + 1u32; }
                    } else {
                        let r = m.@update(&(), &key, @|@x: u64| -> u64 { x = x + 1u64; x });
                        match r {
                            Option::Some(x) => { if want == 0u64 || x != want { bad = bad + 1u32; } model.@set(idx, want + 1u64); },
                            Option::None => { if want != 0u64 { bad = bad + 1u32; } },
                        }
                        // The value is now `want`: give the buffer map the buffer of it.
                        if want != 0u64 {
                            match bufs.@insert(&(), key, buffer(want)) {
                                Option::Some(old) => { let (k, b) = old; if !is_buffer_of(b, want - 1u64) { bad = bad + 1u32; } },
                                Option::None => { bad = bad + 1u32; },
                            }
                        }
                    }
                    step = step + 1u32;
                }
                var expected = 0u64;
                var j = 0usize;
                while j < 512usize {
                    let w = model.&at(j);
                    if w != 0u64 { expected = expected + (w - 1u64); }
                    j = j + 1usize;
                }
                var sum = 0u64;
                m.@each(@|@k: u64, @v: u64| { sum = sum + v; });
                let lengths_ok = m.&len() == live && bufs.&len() == live;
                // Take a few entries out, then end the drain with the rest still in it.
                var drain = bufs.drain();
                var taken = 0u32;
                while taken < 5u32 {
                    match drain.@take() { Option::Some(e) => { let (k, b) = e; b.dispose(); }, Option::None => () }
                    taken = taken + 1u32;
                }
                drain.dispose();
                m.@clear();
                let one = 1u64 * 11400714819323198485u64;
                let cleared = m.&is_empty() && !m.&contains(&(), &one);
                let again = m.@insert(&(), one, 5u64);
                let reused = m.&get(&(), &one);
                let reused_ok = match reused { Option::Some(x) => x == 5u64, Option::None => false };
                m.dispose();
                model.dispose();
                if bad != 0u32 { 1 } else if sum != expected { 2 } else if !lengths_ok { 3 } else if !cleared || !reused_ok { 4 } else { 0 }
            }''')

    def test_a_bound_map_is_looked_up_with_any_token_of_its_brand(self):
        # A bound map's view reads the table with a token of the binding's brand lent, the root or a
        # node split from it, and the `Ref` it finds reads the value in place under either.
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::dispose::Discharge;
            use std::option::Option;
            fn main() -> i32 {
                var m = HashMap![u32, u32]::new(std::process::hash_seed());
                var i = 0u32;
                while i < 20u32 { let old = m.@insert(&(), i, i * 3u32); i = i + 1u32; }
                let exists 'k. (root, view, bound) = m.bind();
                let (five, nine, absent) = (5u32, 9u32, 40u32);
                let by_root = match view.get_ref(&root, &(), &five) { Option::Some(r) => r.copy(&root), Option::None => 0u32 };
                let exists 'a, 'b. (left, right, split) = root.split();
                let by_node = match view.get_ref(&left, &(), &nine) { Option::Some(r) => r.copy(&right), Option::None => 0u32 };
                let missing = view.contains(&right, &(), &absent);
                let root = split.discharge((left, right));
                var m = bound.discharge(root);
                m.dispose();
                if by_root == 15u32 && by_node == 27u32 && !missing { 0 } else { 1 }
            }''')

    def test_map_entries_allocate_nothing_of_their_own(self):
        # The entries live in the table: 100000 inserts make only the tables they grow through.
        self.expect('''
            use std::collections::hashmap::HashMap!;
            extern "C" fn probe_allocations() -> u64;
            fn main() -> i32 {
                let before = unsafe probe_allocations();
                var m = HashMap![u64, u64]::new(std::process::hash_seed());
                var i = 0u64;
                while i < 100000u64 {
                    let old = m.@insert(&(), i * 11400714819323198485u64, i);
                    i = i + 1u64;
                }
                let made = unsafe probe_allocations() - before;
                let n = m.&len();
                m.dispose();
                if n != 100000usize { 1 } else if made > 20u64 { 2 } else { 0 }
            }''', counted=True)

    def test_map_lookups_allocate_nothing(self):
        # A key that is only looked up is lent, not copied into a block of its own: 10000 lookups through
        # each of `get`, `contains`, `MapView::get_ref` and a `remove` of a missing key make no allocation.
        self.expect('''
            use std::collections::hashmap::HashMap!;
            use std::dispose::Discharge;
            use std::option::Option;
            extern "C" fn probe_allocations() -> u64;
            fn find(@named: HashMap![u64, u64], &probe: u64) -> bool {
                let exists 'k. (tag, view, bound) = named.bind();
                let found = (view.get_ref(&tag, &(), &probe)).is_some();
                named = bound.discharge(tag);
                found
            }
            fn main() -> i32 {
                var m = HashMap![u64, u64]::new(std::process::hash_seed());
                let cx = ();
                let none = m.@insert(&(), 1u64, 10u64);
                let before = unsafe probe_allocations();
                var hits = 0u64;
                var i = 0u64;
                while i < 10000u64 {
                    let key = i % 2u64;
                    match m.&get(&(), &key) { Option::Some(v) => { hits = hits + v; }, Option::None => () }
                    if m.&contains(&(), &key) && find(@m, &key) { hits = hits + 1u64; }
                    let missing = 2u64;
                    let gone = m.@remove(&(), &missing);
                    i = i + 1u64;
                }
                let made = unsafe probe_allocations() - before;
                m.dispose();
                if hits != 55000u64 { 1 } else if made != 0u64 { 2 } else { 0 }
            }''', counted=True)

    def test_arena_maps_update_retain_and_combine(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::{ArenaMap, ArenaSet};
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let m: ArenaMap[u32, u32, std::hash::Seed, 'k] = ArenaMap::new(@cx);
                let a = m.get_or_insert(@cx, 1u32, 10u32);
                let b = m.get_or_insert(@cx, 1u32, 20u32);
                var c = m.upsert(@cx, 1u32, 0u32, |@cx, v: u32| v + 5u32);
                let d = m.upsert(@cx, 2u32, 7u32, |@cx, v: u32| v * 2u32);
                let e = m.insert(@cx, 3u32, 30u32);
                m.retain(@cx, |&c, k: u32, v: u32| k != 2u32);
                let maps = a == 10u32 && b == 10u32 && c == 15u32 && d == 14u32 && !m.contains(&cx, 2u32)
                    && m.len(&cx) == 2usize && m.at(&cx, 3u32) == 30u32 && m.key_at(&cx, 0usize).unwrap_or(0u32) == 1u32;
                let x: ArenaSet[u32, std::hash::Seed, 'k] = ArenaSet::new(@cx);
                let y: ArenaSet[u32, std::hash::Seed, 'k] = ArenaSet::new(@cx);
                x.insert_all(@cx, m.keys(@cx));
                let more = x.insert(@cx, 2u32);
                let also = y.insert(@cx, 2u32);
                let other = y.insert(@cx, 4u32);
                let both = x.intersection(@cx, y);
                let only = x.difference(@cx, y);
                let sets = both.len(&cx) == 1usize && both.contains(&cx, 2u32) && only.len(&cx) == 2usize
                    && only.key_at(&cx, 0usize).unwrap_or(0u32) == 1u32 && only.contains(&cx, 3u32);
                maps && sets
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_arena_set_subset_with_collisions_and_removed_keys(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::ArenaSet;
            use std::cmp::Eq;
            use std::hash::{Hash, Hasher};
            struct Key { value: u32 }
            forall C, H where Hasher[H].
            instance Hash[Key, C, H] {
                fn hash(&cx: C, &key: Key, state: H) -> H { state }
            }
            forall C.
            instance Eq[Key, Key, C] {
                fn eq(&cx: C, &a: Key, &b: Key) -> bool { a.value == b.value }
            }
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let left: ArenaSet[Key, std::hash::Seed, 'k] = ArenaSet::new(@cx);
                let right: ArenaSet[Key, std::hash::Seed, 'k] = ArenaSet::new(@cx);
                let a = Key.{ value: 1u32 };
                let b = Key.{ value: 2u32 };
                let c = Key.{ value: 3u32 };
                let empty = left.is_subset(&cx, right);
                left.insert(@cx, a);
                left.insert(@cx, b);
                right.insert(@cx, b);
                right.insert(@cx, a);
                let equal = left.is_subset(&cx, right) && right.is_subset(&cx, left);
                right.remove(@cx, a);
                right.insert(@cx, c);
                let distinct = !left.is_subset(&cx, right) && !right.is_subset(&cx, left);
                left.remove(@cx, a);
                empty && equal && distinct && left.is_subset(&cx, right) && !right.is_subset(&cx, left)
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_arena_maps_of_different_builders_in_one_domain(self):
        # A set made with a builder of its own and one made from the domain's seed hash a key
        # differently: `is_subset` hashes each key again for the other set, and `assign` takes the other
        # map's builder with its entries, so lookups after it find every key.
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::{ArenaMap, ArenaSet};
            use std::hash::Seed;
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let left: ArenaSet[u32, Seed, 'k] = ArenaSet::new(@cx);
                let right: ArenaSet[u32, Seed, 'k] = ArenaSet::with_builder(@cx, Seed::new(1u64, 2u64));
                var i = 0u32;
                while i < 100u32 {
                    left.insert(@cx, i);
                    right.insert(@cx, 99u32 - i);
                    i = i + 1u32;
                }
                let equal = left.is_subset(&cx, right) && right.is_subset(&cx, left);
                right.insert(@cx, 100u32);
                let wider = left.is_subset(&cx, right) && !right.is_subset(&cx, left);
                let scratch: ArenaMap[u32, u32, Seed, 'k] = ArenaMap::new(@cx);
                let given: ArenaMap[u32, u32, Seed, 'k] = ArenaMap::with_builder(@cx, Seed::new(3u64, 4u64));
                var j = 0u32;
                while j < 100u32 {
                    given.insert(@cx, j, j * 2u32);
                    j = j + 1u32;
                }
                scratch.assign(@cx, given);
                var found = true;
                j = 0u32;
                while j < 100u32 {
                    found = found && scratch.get_or(&cx, j, 0u32) == j * 2u32;
                    j = j + 1u32;
                }
                scratch.insert(@cx, 200u32, 1u32);
                equal && wider && found && scratch.len(&cx) == 101usize && scratch.contains(&cx, 200u32)
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_assigning_an_empty_arena_map_takes_its_builder(self):
        # `Picky` builds a hasher only when it allows one: a map that takes an empty map's allowing
        # builder by `assign` hashes the keys inserted later under it, and does not trap. The set's
        # `assign` goes through the map's.
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_map::{ArenaMap, ArenaSet};
            use std::hash::{BuildHash, Seed, SipHash};
            use std::process::trap;
            struct Picky { allowed: bool }
            instance BuildHash[Picky -> SipHash] {
                fn from_seed(seed: Seed) -> Picky { Picky.{ allowed: true } }
                fn start(&builder: Picky) -> SipHash {
                    if !builder.allowed {
                        trap();
                    }
                    SipHash::new(Seed::new(1u64, 2u64))
                }
            }
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let refusing: ArenaMap[u32, u32, Picky, 'k] = ArenaMap::with_builder(@cx, Picky.{ allowed: false });
                let allowing: ArenaMap[u32, u32, Picky, 'k] = ArenaMap::with_builder(@cx, Picky.{ allowed: true });
                refusing.assign(@cx, allowing);
                refusing.insert(@cx, 1u32, 10u32);
                let set: ArenaSet[u32, Picky, 'k] = ArenaSet::with_builder(@cx, Picky.{ allowed: false });
                set.assign(@cx, ArenaSet::with_builder(@cx, Picky.{ allowed: true }));
                set.insert(@cx, 2u32);
                refusing.get_or(&cx, 1u32, 0u32) == 10u32 && set.contains(&cx, 2u32)
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_arena_map_retain_callback_cannot_change_the_map(self):
        # `retain` lends its callback the context shared, so a callback holding a copy of the map's
        # handle cannot remove from it while the entries are visited.
        self.reject('''
            use std::arena::Domain!;
            use std::collections::arena_map::ArenaMap;
            forall 'k.
            fn check(@cx: Domain!['k]) {
                let map: ArenaMap[u32, u32, std::hash::Seed, 'k] = ArenaMap::new(@cx);
                map.insert(@cx, 1u32, 10u32);
                map.insert(@cx, 2u32, 20u32);
                map.retain(@cx, |&c, k: u32, v: u32| {
                    if k == 1u32 {
                        let gone = map.remove(@c, 2u32);
                    }
                    false
                });
            }
            fn main() -> i32 { 0 }''', "c is lent shared \\(&\\) and cannot be lent @")

    def test_text_is_read_as_an_array_with_no_context(self):
        # `view` lends the bytes as an array: the closure reads them with no capability, and text of
        # one domain compares and orders through the arrays.
        self.expect('''
            use std::arena::Domain!;
            use std::array::Array!;
            use std::str::Str;
            fn digits(&a: Array![u8]) -> usize {
                var n = 0usize;
                var i = 0usize;
                while i < a.&len() {
                    let b = a.&at(i);
                    if b >= b'0' && b <= b'9' {
                        n = n + 1usize;
                    }
                    i = i + 1usize;
                }
                n
            }
            forall 'k.
            fn check(&cx: Domain!['k]) -> bool {
                let s = Str::from_static(&cx, "a1b22c333");
                let t = Str::from_static(&cx, "a1b22c334");
                s.view(&cx, |&a| digits(&a)) == 6usize
                    && s.eq(&cx, s.take(9usize)) && !s.eq(&cx, t) && s.take(8usize).eq(&cx, t.take(8usize))
                    && s.cmp(&cx, t).is_lt() && t.cmp(&cx, s).is_gt() && s.take(3usize).cmp(&cx, s).is_lt()
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(&cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_a_viewed_array_cannot_leave_the_view(self):
        # The array is lent shared: the closure cannot take it apart (or keep it), so it ends with the
        # view, before the capability that read it.
        self.reject('''
            use std::arena::Domain!;
            use std::array::Array!;
            use std::str::Str;
            forall 'k.
            fn leak(&cx: Domain!['k]) -> (*u8, usize) {
                let s = Str::from_static(&cx, "abc");
                s.view(&cx, |&a| a.into_parts())
            }
            fn main() -> i32 { 0 }''', "lent shared")

    def test_arena_vec_push_str_of_its_own_bytes(self):
        # `to_str` views the vec's first segment; pushing that view back after a `truncate` copies from
        # bytes the push itself overwrites.
        self.expect('''
            use std::arena::Domain!;
            use std::collections::arena_vec::ArenaVec;
            use std::fmt::Write;
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let v: ArenaVec[u8, 'k] = ArenaVec::new(@cx);
                v.push_static(@cx, "abcd");
                let s = v.to_str(@cx);
                v.truncate(@cx, 1usize);
                v.push_str(@cx, s);
                let grown = v.to_str(@cx).is(&cx, "aabcd");
                let t = v.to_str(@cx);
                v.truncate(@cx, 0usize);
                v.push_str(@cx, t.slice(1usize, 4usize));
                grown && v.to_str(@cx).is(&cx, "abc")
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_arena_vec_segments_preserve_element_stride_and_alignment(self):
        self.expect('''
            use std::arena::{Domain!, ref_in};
            use std::collections::arena_vec::ArenaVec;
            use std::mem::alignof;
            struct Row { tag: u8, number: u64, tail: u8 }
            forall 'k.
            fn check_rows(@cx: Domain!['k], rows: ArenaVec[Row, 'k]) -> bool {
                if rows.is_empty(&cx) {
                    rows.push(@cx, Row.{ tag: 3u8, number: 0u64, tail: 7u8 });
                }
                let first = rows.get_ref(&cx, 0usize).unwrap();
                let alias = rows;
                var i = rows.len(&cx);
                while i < 65usize {
                    let pad = ref_in(@cx, 0u8);
                    alias.push(@cx, Row.{ tag: 3u8, number: i as u64, tail: 7u8 });
                    i = i + 1usize;
                }
                i = 0usize;
                while i < rows.len(&cx) {
                    match rows.get_ref(&cx, i) {
                        Some(r) => {
                            let row = r.copy(&cx);
                            if r.address() % alignof[Row]() != 0usize || row.number != i as u64
                                || row.tag != 3u8 || row.tail != 7u8 { return false; }
                        },
                        None => return false,
                    };
                    i = i + 1usize;
                }
                let same = first.address() == rows.get_ref(&cx, 0usize).unwrap().address();
                same && first.copy(&cx).number == 0u64 && rows.len(&cx) == 65usize
            }
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let first = Row.{ tag: 3u8, number: 0u64, tail: 7u8 };
                let second = Row.{ tag: 3u8, number: 1u64, tail: 7u8 };
                check_rows(@cx, ArenaVec::new(@cx))
                    && check_rows(@cx, ArenaVec::one(@cx, first))
                    && check_rows(@cx, ArenaVec::two(@cx, first, second))
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_lists_are_built_front_to_back(self):
        self.expect('''
            use std::arena::Domain!;
            use std::collections::list::List;
            use std::option::Result;
            forall 'k.
            fn check(@cx: Domain!['k]) -> bool {
                let list: List[u32, 'k] = List::empty().cons(@cx, 3u32).cons(@cx, 2u32).cons(@cx, 1u32);
                let doubled = list.map(@cx, |@c, x: u32| x * 2u32);
                let joined = list.append(@cx, doubled);
                let halted: Result[List[u32, 'k], u32] = list.try_map(@cx, |@c, x: u32| if x == 2u32 { Result::Err.(x) } else { Result::Ok.(x) });
                let failed = match halted { Result::Ok(l) => 0u32, Result::Err(e) => e };
                joined.len(&cx) == 6usize && joined.nth(&cx, 3usize).unwrap_or(0u32) == 2u32
                    && joined.last(&cx).unwrap_or(0u32) == 6u32 && list.len(&cx) == 3usize && failed == 2u32
            }
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let ok = check(@cx);
                cx.dispose();
                if ok { 0 } else { 1 }
            }''')

    def test_list_cells_are_out_of_reach(self):
        # A cell's `Ref` would let code rewrite a list others hold, and make it cyclic.
        self.reject('''
            use std::arena::Domain!;
            use std::collections::list::List;
            fn main() -> i32 {
                var exists 'k. cx = Domain!::new(std::process::hash_seed());
                let list: List[u32, 'k] = List::empty().cons(@cx, 1u32);
                let cells = match list {
                    List::Cell(r) => 1,
                    List::Empty => 0,
                };
                cx.dispose();
                cells
            }''', "the shape of alloc::collections::list::List is not exposed here")

    def test_buffers_truncate_and_clear(self):
        self.expect('''
            use std::buffer::Buffer!;
            use std::fmt::Write; use std::fmt::writers;
            fn main() -> i32 {
                var b = Buffer!::new().put("hello").truncate(2usize).put("y");
                let n = b.&len();
                var b = b.truncate(10usize);
                let m = b.&len();
                var b = b.clear();
                let z = b.&len();
                b.dispose();
                if n == 3usize && m == 3usize && z == 0usize { 0 } else { 1 }
            }''')

if __name__ == "__main__":
    unittest.main()
