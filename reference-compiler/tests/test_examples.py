"""The example programs: every package in examples/ and tests/fixtures/ builds, every program runs as
recorded, and every program in examples/bad/ is rejected for the reason it demonstrates."""

import os
import subprocess
import shutil
import sys
import tempfile
import unittest
from unittest import mock
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Optional

from kursal.cc import FLAGS, c_compiler, cc_command, linked
from kursal.cgen import emit_c
from kursal.check import check_program
from kursal.lower import lower
from kursal.resolve import resolve, runtime_of
from kursal.sexpr import KursError
from kursal.sigs import signatures

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"
# Packages that test one feature of the compiler or one past bug, rather than show the language.
FIXTURES = Path(__file__).resolve().parent / "fixtures"

SAMPLE = "one two\nthree four five\n"
JSON_IN = '{"name": "Ada", "tags": ["x", 1, -2.5e3, true, null], "nested": {"empty": [], "o": {}}}'
JSON_OUT = ('{\n  "name": "Ada",\n  "tags": [\n    "x",\n    1,\n    -2.5e3,\n    true,\n    null\n  ],\n'
            '  "nested": {\n    "empty": [],\n    "o": {}\n  }\n}\n')
BLOCKALLOC_OUT = (
    'point (30, 40), segment to (6, 8), row 108, huge 864\n'
    'too big: refused, got back extra = 7\n'
    '16-byte class full after 255 more blocks\n'
    'class 16: 256 of 256 in use, peak 256, 1 failed\n'
    'class 32: 1 of 128 in use, peak 1, 0 failed\n'
    'class 64: 1 of 64 in use, peak 1, 0 failed\n'
    'class 128: 1 of 32 in use, peak 1, 0 failed\n'
    'freed the odd values (sum 16129), reused 127 blocks\n'
    'raw block: freed\n'
    'raw block again: refused, double free\n'
    'inside a block: refused, pointer into a block\n'
    "malloc'd memory: refused, foreign pointer\n"
    'freed the rest (sum 151257), last point (30, 40)\n'
    'class 16: 0 of 256 in use, peak 256, 2 failed\n'
    'class 32: 0 of 128 in use, peak 2, 0 failed\n'
    'class 64: 0 of 64 in use, peak 1, 0 failed\n'
    'class 128: 0 of 32 in use, peak 1, 0 failed\n'
)
LISP_IN = (
    "; a list library, closures and recursion\n(define (filter p xs)\n  (if (null? xs) '()\n"
    "      (if (p (car xs)) (cons (car xs) (filter p (cdr xs))) (filter p (cdr xs)))))\n"
    "(define (foldl f acc xs) (if (null? xs) acc (foldl f (f acc (car xs)) (cdr xs))))\n"
    "(define (reverse xs) (foldl (lambda (acc x) (cons x acc)) '() xs))\n"
    "(define (range a b) (if (< a b) (cons a (range (+ a 1) b)) '()))\n"
    "(define (even? n) (if (= n 0) #t (odd? (- n 1))))\n(define (odd? n) (if (= n 0) #f (even? (- n 1))))\n"
    "(filter even? (range 0 10))\n(foldl + 0 (range 1 101))\n(reverse (range 0 5))\n"
    "(define (fact n) (if (< n 2) 1 (* n (fact (- n 1)))))\n(fact 20)\n"
    "(define (make-adder n) (lambda (x) (+ x n)))\n((make-adder 5) 10)\n(let ((a 2) (b 3)) (* a b (- 1)))\n"
    "(cons 1 2)\n'(nested (list) #t #f -7)\n(null? '(1))\n"
)
LISP_OUT = "(0 2 4 6 8)\n5050\n(4 3 2 1 0)\n2432902008176640000\n15\n-6\n(1 . 2)\n(nested (list) #t #f -7)\n#f\n"

HOST_OUT = (
    "arguments: one two (3 with the name)\ngreeting: unset\nfile: written and read back\n"
    "directory: b.txt, 22 bytes, made and removed\n"
    "run: exit 0\nrun: exit 3\nrun: signal 9\nrun: error: No such file or directory (error 2)\n"
    "run: error: Invalid argument (error 22)\nclock: monotonic, slept\n"
    "float 1: 4607182418800017408 f32 1065353216\nfloat -2.5e3: 13881088010067378176 f32 3306962944\n"
    "float 0.1: 4591870180066957722 f32 1036831949\nfloat 1e400: 9218868437227405312 f32 2139095040\n"
    "float 4.9e-324: 1 f32 0\nfloat  1: none\nfloat 1x: none\nfloat : none\n"
)

CONSTS_OUT = ("6 rows, every 20 degrees:\n0 C = 32 F\n20 C = 68 F\n40 C = 104 F\n60 C = 140 F\n80 C = 176 F\n"
              "100 C = 212 F\na u8 holds 0 to 255; an i32 has 32 bits\n")
ATOMICS_OUT = ("counter: 2000 of 2000 increments\nmessage: 42, read after the flag\nclaim: won by 1 of 2 threads\n"
               "key: checksum 1800, 16 of 16 bytes wiped before free\n")
SHOP_OUT = ("a shelf for 10\ndeliver 8: 8 in stock\nsell 3: 5 in stock\ncannot sell 7: only 5 in stock\n"
            "cannot deliver 6: room for 5\n")

FOREACH_TYPES_OUT = ("weighed: 14\nin a tuple, an enum and an array: 28\nbehind a pointer and in a package: 20\n"
                     "through a generic field: 5 6, 1 value\nnested: 40 bytes\n"
                     "through a pointer to a sum: 32 bytes\nsplit and merged: 30, then 3\n"
                     "built at its type: 10, 15 weighed 3\n")

# Each program's runs, in order and sharing one directory: (arguments, stdin, stdout, exit status), and the
# stderr expected after them, where it is checked. `{file}` in the arguments is SAMPLE written beside the
# build; `{store}` is a path there, missing at first.
RUNS: dict[str, tuple[tuple, ...]] = {
    "wordfreq": (((), "the cat and the hat\nThe cat sat.\n", "cat 2\nthe 2\nThe 1\nand 1\nhat 1\nsat 1\n", 0),),
    "calc": (((), "1 + 2 * 3\n(1 + 2) * 3\n-4 * -(2 - 5)\n10 / (5 - 5)\n2 +\n",
              "7\n9\n-12\ndivision by zero at column 4\nexpected a number or '(' at column 4\n", 2),),
    "wc": ((("{file}",), "", "2 5 24 {file}\n", 0),),
    "ring": (((), "", "", 211),),
    "loop_exits": (((), "", "1 15 10 8 3 8 5 12 7 ", 0),),
    "host": ((("one", "two"), "", HOST_OUT, 0),),
    "kvstore": (
        (("{store}", "list"), "", "", 0),
        (("{store}", "set", "name", "Ada"), "", "", 0),
        (("{store}", "set", "lang", "Kursal"), "", "", 0),
        (("{store}", "set", "name", "Grace"), "", "", 0),
        (("{store}", "get", "name"), "", "Grace\n", 0),
        (("{store}", "get", "missing"), "", "", 1),
        (("{store}", "list"), "", "lang\tKursal\nname\tGrace\n", 0),
        (("{store}", "del", "lang"), "", "", 0),
        (("{store}", "del", "lang"), "", "", 1),
        (("{store}", "list"), "", "name\tGrace\n", 0),
        (("{store}", "frobnicate"), "", "", 2),
    ),
    "json_check": (
        ((), JSON_IN, JSON_OUT, 0),
        ((), "[1, 2", "", 1),
        ((), '{"a": [1, {"b": tru}]}', "", 1),
        ((), "[01]", "", 1),
        ((), "[]", "[]\n", 0),
    ),
    "routes": (
        ((), "edge A B 7\nedge A C 2\nedge C B 3\nedge B D 1\nedge C D 9\n# comment\n\n"
             "route A D\nroute D A\nroute A A\nroute A Z\nedge D E 4\nroute C E\n",
         "A -> C -> B -> D (6)\nD -> A unreachable\nA (0)\nA -> Z unreachable\nC -> B -> D -> E (8)\n", 0),
        ((), "edge A B 7\nedge A B x\nroute A B\n", "", 1),
        ((), "route A\n", "", 1),
        ((), "walk A B\n", "", 1),
        ((), "", "", 0),
    ),
    "blockalloc": (((), "", BLOCKALLOC_OUT, 0),),
    "config": (
        ((), 'name = "demo"\n[server]\nhost = "example.org"\nport = 8080\ndebug = true\n',
         "name: demo\nserver: example.org:8080\ndebug: on\n", 0, ""),
        ((), "", "name: unnamed\nserver: localhost:80\ndebug: off\n", 0, ""),
        ((), 'name = "x"\n[server]\nport = 80 80\n', "", 1,
         "config: line 3, column 11: expected a newline or the end after a statement\n"),
        ((), '[server]\nport = "high"\n', "", 1, "config: server.port must be an integer (found string)\n"),
    ),
    "shop": (((), "", SHOP_OUT, 0),),
    "consts": (((), "", CONSTS_OUT, 0),),
    "atomics": (((), "", ATOMICS_OUT, 0),),
    "iter_for_loops": (((), "", "0 2 4 6 8 \n1\t2\t3\t\n2\t4\t6\t\n3\t6\t9\t\n"
                                "first square over 50: 64\nweighted total: 320\n", 0),),
    "iter_custom": (((), "", "0 1 1 2 3 5 8 13 21 34 55 89 \n"
                             "the even Fibonacci numbers below 4000000 sum to 4613732\n"
                             "the seventh Fibonacci number is 8\nthe second square from 3 is 16\n", 0),),
    "iter_collections": (((), "", "product of the primes: 210\n4 primes\n0: 1\n1: 8\n2: 27\n3: 64\n4: 125\n"
                                  "first cube over 20: 27\nabcdex\na square is 49: true\n", 0),),
    "lisp": (
        ((), LISP_IN, LISP_OUT, 0),
        ((), "(+ 1 2)\n(foo 3)\n", "3\n", 1),
        ((), "(define (f x) x)\n(f 1 2)\n", "", 1),
        ((), "(car 5)", "", 1),
        ((), "(+ 1 (* 2 3)", "", 1),
    ),
    # Programs whose result is their exit status, or that print without input.
    "arena_text": (((), "", "the 2\ncat 1\nand 1\nhat 1\n", 3),),
    "memory_pool": (((), "", "", 188),),
    "arena_tables": (((), "", "to 2\nbe 2\nor 1\nnot 1\nbe 2\nor 1\nnot 1\nto 7\n", 0),),
    "at_sugar": (((), "", "", 0),),
    "box_store_liveness": (((), "", "", 2),),
    "convert_trait": (((), "", "", 0),),
    "core_only": (((), "", "", 55),),
    "dlist": (((), "", "", 0),),
    "election_tally": (((), "", "Candidate 1, re-fetched after the write-ins: 3 votes\n"
                                "Candidate 3 disqualified, had 2 votes\n"
                                "Candidate 3 confirmed removed -- 0 candidates found (expected 0): 0\n"
                                "Total distinct candidates on file: 33\n", 0),),
    "foreach_map": (((), "", "", 0),),
    "foreach_types": (((), "", FOREACH_TYPES_OUT, 0),),
    "format_strings": (((), "", "", 0),),
    "format_trait": (((), "", "point: (3, 4)\ncolor: rgb(255, 128, 0)\n", 0),),
    "functions": (((), "", "", 0),),
    "generic_capabilities": (((), "", "", 20),),
    "graph": (((), "", "from node 0, around the cycle 0 -> 1 -> 2 -> 0 and on to 3: 4 nodes\nfrom node 3: 1 node\n"
                       "from node 0, once 3 -> 4 is added: 5 nodes\n", 0),),
    "greet": (((), "Ada\n", "What's your name?\nHello, Ada!\n", 0, ""),),
    "hello": (((), "", "Hello, world!\n", 0, ""),),
    "iter_basics": (((), "", "", 0),),
    "iter_combinators": (((), "", "", 0),),
    "match_labels": (((), "", "", 0),),
    "mem_counter": (((), "", "", 0),),
    "mem_shared_sum": (((), "", "", 0),),
    "mem_shared_view": (((), "", "", 0),),
    "mem_split_fields": (((), "", "", 0),),
    "modules": (((), "", "", 0),),
    "non_null": (((), "", "", 0),),
    "sayhi": (((), "", "Hello, !\n", 0),),
    "field_prefix": (((), "", "", 9),),
    "inline": (((), "", "", 0),),
    "shared_readers": (((), "", "1160\n", 0),),
    "dynamic_readers": (((), "", "9 threads, sum 4089\n", 0),),
    "core_shares": (((), "", "", 6),),
    "core_mutex": (((), "", "", 55),),
    "frame_value": (((), "", "", 31),),
    "frame_buffer": (((), "", "3: frames hold values \n", 0),),
    "field_threads": (((), "", "20 60\n", 0),),
    "condvar_handoff": (((), "", "total: 5050\n", 0),),
    "mutex_count": (((), "", "total: 40000\n", 0),),
    "atomic_count": (((), "", "total: 40000\nclaims: 1\n", 0),),
    "toy_kernel": (((), "", "switching away saves 17 registers; 1 frame in use\nafter the thread ends: 0 frames in use\n", 0),),
    "thread_sum": (((), "", 'first thread, "hello": 532\nsecond thread, "world!!": 618\ntotal: 1150\n', 0),),
    "premises": (((), "", "", 43),),
    "trait_lent_closure": (((), "", "", 55),),
    "traits": (((), "", "", 0),),
    "tuple_decl": (((), "", "", 0),),
    "zero_size": (((), "", "", 0),),
}

# examples/bad/: each program, and the diagnostic that rejects it.
REJECTED = {
    "break_outside_loop.kur": "8:32: a `break` is outside the body of any loop of its function$",
    "live_at_break.kur": "11:13: .*linear value 'b' remains live on some paths out of the loop at 8:5$",
    "branch_inconsistent.kur": "22:5: .*linear value 'h' remains live on some paths to the end of the `if` at 22:5$",
    "close_by_number.kur": "calling an unsafe function needs unsafe",
    "constructor_call.kur": "8:5: `Option::Some` is a constructor; write `Option::Some\\.\\(\\.\\.\\.\\)`$",
    "double_use_handle.kur": "value 'h' has been moved",
    "empty_array.kur": "7:17: an array has at least one element$",
    "existential_premise_in_field.kur": "unsatisfied nominal premise existential_premise_in_field::P for existential_premise_in_field::T in type existential_premise_in_field::Bad$",
    "existential_premise_in_function.kur": "9:1: type formation: unsatisfied nominal premise existential_premise_in_function::P for existential_premise_in_function::T$",
    "exposed_type_alias.kur": "6:1: a type alias is never exposed: it has no representation of its own$",
    "extern_abi.kur": '7:8: the only extern ABI is "C"$',
    "impl_through_alias_elsewhere.kur": "14:6: an inherent impl of Slice belongs in the package that declares it$",
    "foreach_holds_itself.kur": "10:8: type foreach_holds_itself::Wrap!: infinite by-value layout$",
    "foreach_of_foreach.kur": "15:13: a foreach source cannot be a foreach type$",
    "foreach_pointer_over_leaf.kur": "12:17: foreach \\*F needs a source written with pointer components$",
    "foreach_pointer_over_parameter.kur": "9:14: foreach \\*F needs a source written as a pointer \\*P, as a type parameter decides its shape$",
    "foreach_through_pointer_to_sum.kur": "12:17: a foreach source cannot be a pointer to a sum$",
    "glob_of_unknown_module.kur": "4:5: unknown or private member nowhere of std$",
    "export_glob.kur": "4:8: an export names what it publishes; `export ...::\\*` would publish nothing, so name the items$",
    "function_value_at_two_brands.kur": "22:36: brand mismatch: Tag!\\['b\\] and Tag!\\['a\\]; 'b was opened at 20:5, 'a at 19:5$",
    "free_while_reading.kur": "32:29: .*value 'tag' has been moved or is only partially available$",
    "lend_after_spawn.kur": "18:17: .*value 'tag' has been moved and cannot be lent$",
    "loop_reassigns_matched_enum.kur": "19:13: .*'o' is assigned in the loop at 19:13, so its variant is not known when the loop repeats; match it again inside the loop$",
    "foreach_literal_over_parameter.kur": "8:5: the components of foreach F of T => F are not known here: a type parameter decides its source's shape$",
    "discharge_foreign_part.kur": "22:107: brand mismatch: exists 'f\\. \\(Tag!\\['f, 'f\\], Ref\\[u32, 'f\\], Link!\\['f, 's\\]\\) and exists 'f\\. \\(Tag!\\['f, 'f\\], Ref\\[u32, 'f\\], Link!\\['f, 'r\\]\\)$",
    "share_in_own_owner.kur": "10:8: Shared!\\[Loop!\\['k, 'p\\], 'k, 'p\\] cannot be stored inside Loop!\\['k, 'p\\]; break the cycle$",
    "frame_ref_after.kur": "14:5: brand mismatch: 'static and 'k; 'k was opened at 10:5$",
    "frame_kept.kur": "11:9: .*lent value 'tag' must be restored before return$",
    "share_dropped.kur": "24:5: .*linear value 'two' is not consumed before return$",
    "write_through_share.kur": "16:5: no instance of Mutate\\[Shared!\\[UninitIn!\\['static\\], 'b, 'b\\] -> _, 'b\\]$",
    "writer_from_release.kur": "19:5: type mismatch: Tag!\\['b, 'b\\] and Option\\[\\(Tag!\\['b, 'b\\], UninitIn!\\['static\\]\\)\\]$",
    "writer_while_reading.kur": "22:49: brand mismatch: Tag!\\['r, 'b\\] and Tag!\\['r, 'r\\]; 'b was opened at 23:5$",
    "spawn_with_block_brand.kur": "17:39: a closure or foreach body cannot mention the block-local brand 'a$",
    "unjoined_thread.kur": "14:1: .*linear value 'running' is not consumed before return$",
    "forged_file.kur":"the shape of std::io::File! is not exposed here",
    "inferred_type_in_annotation.kur": "9:19: _ stands for a type argument only in an expression, where inference fills it in$",
    "implicit_package_open.kur": "pattern does not match exists '1\\. \\(Tag!\\['1\\], u32\\)",
    "implicit_package_open_assignment.kur": "type mismatch: exists '1\\. Tag!\\['1\\] and Tag!\\['a\\]",
    "implicit_package_open_plain_let.kur": "a struct pattern needs a struct, not exists '1\\. Tag!\\['1\\]",
    "leaked_handle.kur": "15:5: .*linear value 'h' is not consumed before return$",
    "uncalled_lent_taker.kur": "12:5: .*lent value 't' must be restored before return$",
    "uncalled_trait_lent_method.kur": "18:9: .*lent value 't' must be restored before return$",
    "lend_a_capture.kur": "26:14: a is captured, and a body cannot lend what it captures; lend it outside, lend the closure to the call, or give a closure a place parameter for it$",
    "lend_a_let.kur": "20:13: a is not mutable; a place lent @ must be a `var`$",
    "linear_in_arena.kur": "type argument must satisfy Copy",
    "mismatched_skolem.kur": "15:41: brand mismatch: Ref\\[u32, '2\\] and Ref\\[u32, 'k\\]; '2 was opened at 16:5$",
    "match_unknown_label.kur": "9:9: Option\\[u8\\] has no variant Nothing$",
    "non_exhaustive_match.kur": "14:5: a match must cover every enum variant; it misses Amber$",
    "overlapping_instances.kur": "overlapping instances of Describe: \\(u32\\) and \\(T\\)",
    "private_import.kur": "unknown or private member File! of fs",
    "push_after_finish.kur": "15:5: .*value 'builder' has been moved and cannot be lent$",
    "ref_after_remove.kur": "21:28: brand mismatch: 'b and 'a; 'b was opened at 19:5, 'a at 15:5$",
    "safe_instance_of_unsafe_trait.kur": "13:1: trait Sealed is unsafe: its instance is written `unsafe instance`, which "
                                          "takes on the trait's obligations$",
    "unsafe_instance_of_safe_trait.kur": "10:1: trait Dispose is safe: its instance is written `instance`, with no `unsafe`$",
    "release_linear.kur": "15:22: type argument must satisfy Copy$",
    "reopened_brand.kur": "15:5: let exists 'a reuses a brand already in scope$",
    "safe_adopt.kur": "calling an unsafe function needs unsafe",
    "shadowing_exists_binder.kur": "9:44: exists binder 'k shadows a brand in scope$",
    "try_on_own_enum.kur": "15:13: \\? needs the operand and the function result to be the same Option or Result of core::option$",
    "too_large_type.kur": "is too large: its size is not below 2\\^64 bytes in type too_large_type::Huge$",
    "premise_arity.kur": "17:16: Timed takes 2 type arguments, got 1$",
    "partial_impl_head.kur": "13:6: Pair takes 2 type arguments, got 1$",
    "method_segment_impl_args.kur": "17:13: get takes 0 type arguments$",
    "premise_arrow.kur": "18:19: premise Timed takes 1 argument after ->, got 0$",
    "trait_arrow.kur": "10:19: trait Clock takes 1 argument after ->, got 0$",
    "premise_as_namespace.kur": "21:5: Timed is a premise; it stands only where a premise is written$",
    "premise_copy_argument.kur": "19:16: premise Shared requires Copy\\[R\\]: its argument for R must be a bare, "
                                        "in-scope type parameter$",
    "premise_cycle.kur": "15:1: premise Timed refers to itself through Runtime$",
    "premise_impl.kur": "18:6: premise Timed cannot be implemented; implement each of its traits$",
    "premise_instance.kur": "18:10: premise Timed cannot be implemented; implement each of its traits$",
    "premise_undetermined_output.kur": "17:1: premise Timed does not determine its output T from its inputs$",
    "premise_unused_parameter.kur": "16:1: premise Timed does not use its parameter U$",
    "type_alias_arity.kur": "7:11: Pair takes 1 type argument, got 2$",
    "type_alias_as_namespace.kur": "11:5: Maybe::None is a variant; a type alias names only its type's methods$",
    "unsafe_method_through_alias.kur": "21:13: calling an unsafe function needs unsafe$",
    "grow_through_another_source.kur": "52:17: brand mismatch: 'static and 'q; 'q was opened at 46:5$",
    "release_into_another_source.kur": "52:16: brand mismatch: 'static and 'q; 'q was opened at 46:5$",
    "dispose_sourced_buffer.kur": "51:16: no instance of Dispose\\[BufferIn!\\['q\\] -> _\\]$",
    "raw_parts_of_sourced_block.kur": "51:15: brand mismatch: UninitIn!\\['static\\] and UninitIn!\\['q\\]; 'q was opened at 45:5$",
    "allocate_through_released_source.kur": "25:13: no instance of Allocate\\[Drained\\['q\\] -> _, _\\]$",
    "forged_permit.kur": "16:22: the shape of alloc::heap::Permit! is not exposed here$",
    "grow_vector_through_another_source.kur": "52:5: brand mismatch: 'static and 'q; 'q was opened at 46:5$",
    "read_slice_after_discharge.kur": "16:17: brand mismatch: 'b and 'a; 'b was opened at 15:5, 'a at 12:5$",
    "stable_sort_without_scratch.kur": "52:5: brand mismatch: VecIn!\\[u32, 'static\\] and VecIn!\\[u32, 'q\\]; 'q was opened at 46:5$",
    "bound_vector_in_its_element.kur": "8:8: BoundVec!\\[Node!, 'static, 'k\\] cannot be stored inside Node!; break the cycle$",
    "grow_map_through_another_source.kur": "53:15: brand mismatch: 'static and 'q; 'q was opened at 47:5$",
    "look_up_bound_map_after_discharge.kur": "18:17: type mismatch: Tag!\\['b, 'b\\] and Tag!\\['a, _\\]$",
    "bound_map_in_its_value.kur": "9:8: BoundMap!\\[u32, Node!, Seed, 'static, 'k\\] cannot be stored inside Node!; break the cycle$",
    "type_alias_cycle.kur": "7:1: type alias List refers to itself through Next$",
    "type_alias_linear_unmarked.kur": "10:6: type alias Handles stands for a linear type; name it Handles!$",
    "type_alias_marked_not_linear.kur": "7:6: type alias Count! stands for a type that is not linear; name it Count$",
    "type_alias_premises.kur": "7:1: type alias Twice takes no premises or determined parameters$",
    "type_alias_unused_parameter.kur": "7:1: type alias Tagged does not use its parameter Tag$",
    "type_mismatch.kur": "type mismatch: bool and u32",
    "unbound_result_brand.kur": "brand '1 is not in scope",
    "unknown_name_in_use_tree.kur": "4:28: unknown or private member Maybe of option$",
    "unused_unknown_import.kur": "4:5: unknown or private member Maybe of option$",
    "unmarked_in_unsafe_fn.kur": "11:13: reading through a raw pointer needs unsafe$",
    "while_consume_without_replacement.kur": "25:5: .*linear value 'h' is consumed in the loop at 25:5 and not given a new value before it repeats$",
    "write_by_number.kur": "13:5: calling an unsafe function needs unsafe$",
    "write_through_literal.kur": "9:11: Str\\['static\\] has no method get_ref$",
}


def build(package: Path, out: Path) -> tuple[str, Optional[Path], str]:
    """(name, executable or None for a library, error or "")."""
    sys.setrecursionlimit(20000)
    try:
        resolver = resolve(package)
        sigs = signatures(resolver)
        program = lower(resolver, sigs)
        entry = resolver.packages[0].entry_decl
        c = emit_c(program, check_program(program), program.entry, runtime_of(resolver.packages))
    except KursError as e:
        return package.name, None, f"{type(e).__name__}: {e}"
    c_file = out / f"{package.name}.c"
    c_file.write_text(c)
    if entry is None:
        cc = subprocess.run([c_compiler(), *FLAGS, "-c", str(c_file), "-o", str(out / f"{package.name}.o")],
                            capture_output=True, text=True)
        return package.name, None, cc.stderr[:500] if cc.returncode else ""
    executable = out / package.name
    c_sources, link_flags = linked(resolver.packages)
    cc = subprocess.run(cc_command([str(c_file), *c_sources, *map(str, package.glob("*.c"))], str(executable), *link_flags),
                        capture_output=True, text=True)
    return package.name, executable, cc.stderr[:500] if cc.returncode else ""


class ExampleTests(unittest.TestCase):
    def test_every_example_builds_and_runs_as_recorded(self):
        packages = sorted(p.parent for top in (EXAMPLES, FIXTURES) for p in top.glob("*/kur.toml")
                          if p.parent.name != "libuv_echo")
        with tempfile.TemporaryDirectory(prefix="kursal-examples-") as base:
            out = Path(base)
            with ProcessPoolExecutor(max_workers=4) as pool:
                built = list(pool.map(build, packages, [out] * len(packages)))
            programs = {name for name, executable, _ in built if executable is not None}
            self.assertEqual(programs, set(RUNS))
            sample, store = out / "sample.txt", out / "store.txt"
            sample.write_text(SAMPLE)
            for name, executable, error in built:
                with self.subTest(example=name):
                    self.assertEqual(error, "")
                    for args, stdin, stdout, status, *stderr in RUNS.get(name, ()):
                        args = [a.replace("{file}", str(sample)).replace("{store}", str(store)) for a in args]
                        assert executable is not None
                        result = subprocess.run([str(executable), *args], input=stdin, capture_output=True,
                                                text=True, timeout=60, cwd=out)
                        self.assertEqual((result.stdout, result.returncode),
                                         (stdout.replace("{file}", str(sample)), status), args)
                        if stderr:
                            self.assertEqual(result.stderr, stderr[0], args)

    def test_libuv_echo_builds(self):
        if shutil.which("pkg-config") is None or subprocess.run(["pkg-config", "--exists", "libuv"]).returncode != 0:
            self.skipTest("libuv headers and library are not installed")
        # Where libuv is not on the C compiler's default paths (Homebrew's), pkg-config says where it is.
        flags = subprocess.run(["pkg-config", "--cflags", "--libs-only-L", "libuv"], capture_output=True, text=True).stdout.split()
        paths = {"CPATH": [f[2:] for f in flags if f.startswith("-I")], "LIBRARY_PATH": [f[2:] for f in flags if f.startswith("-L")]}
        env = {name: os.pathsep.join([*found, *filter(None, [os.environ.get(name)])]) for name, found in paths.items() if found}
        with mock.patch.dict(os.environ, env), tempfile.TemporaryDirectory(prefix="kursal-libuv-echo-") as base:
            name, executable, error = build(EXAMPLES / "libuv_echo", Path(base))
            self.assertEqual(name, "libuv_echo")
            self.assertEqual(error, "")
            self.assertIsNotNone(executable)

    def test_bad_examples_are_rejected_for_their_reason(self):
        sys.setrecursionlimit(20000)
        files = sorted((EXAMPLES / "bad").glob("*.kur"))
        self.assertEqual({f.name for f in files}, set(REJECTED))
        for f in files:
            with self.subTest(example=f.name), self.assertRaisesRegex(KursError, REJECTED[f.name]):
                resolver = resolve(f)
                check_program(lower(resolver, signatures(resolver)))

    def test_lowering_forms_types_under_binders(self):
        """Lowering itself rejects a named type whose premises fail under an existential, in a signature and
        in a declaration's field: it completes the formation inference leaves under binders, and checking
        takes lowered functions as formed."""
        for name in ("existential_premise_in_function.kur", "existential_premise_in_field.kur"):
            with self.subTest(example=name), self.assertRaisesRegex(KursError, REJECTED[name]):
                resolver = resolve(EXAMPLES / "bad" / name)
                lower(resolver, signatures(resolver))


class WalkthroughTests(unittest.TestCase):
    def test_the_counter_walkthrough_runs_and_its_snapshots_are_current(self):
        counter = Path(__file__).resolve().parents[1] / "examples/counter"
        with tempfile.TemporaryDirectory(prefix="kursal-counter-") as out:
            result = subprocess.run([sys.executable, str(counter / "walkthrough.py"), out],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr[-500:])
            for snapshot in sorted((counter / "generated").iterdir()):
                with self.subTest(file=snapshot.name):
                    self.assertEqual((Path(out) / snapshot.name).read_text(), snapshot.read_text())


if __name__ == "__main__":
    unittest.main()
