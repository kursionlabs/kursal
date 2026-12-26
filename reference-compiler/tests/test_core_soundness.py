"""Core programs that would forge a witness, skip a premise, run an unchecked body, manufacture authority,
or drop an obligation: each is rejected by the checker."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from kursal.check import check_program
from kursal.kurs import parse_program, write_program
from kursal.sexpr import KursError


# A block newly empty at two roots, each of which breaks a rule its own way.
EDGE_EMPTIES_TWO_ROOTS = """
        (type E (enum (A (tuple u32 u32)) (B u32)))
        (type T (struct (a u32) (b u32)))
        (fun f u32 ((&mut E) (&mut T)) (entry ((&e E) (&t T)) (switch &e E (A a) (B b)))
          (a () (known &e A) (jmp out))
          (out () (known &e A) (empty &t.z.q) (empty &t.z.r) (empty &e.A.0) (empty &e.A.1)
            (= %r (const u32 1)) (ret %r))
          (b () (known &e B) (= %r (const u32 0)) (ret %r)))"""

REJECTED = {
    # A bit count takes one integer.
    "bit_count_of_a_float": ("does_apply", """
        (fun f u32 (f64) (entry ((%x f64)) (= %n (count_ones %x)) (ret %n)))"""),
    "bit_count_of_two_operands": ("takes_one_operand", """
        (fun f u32 (u8 u8) (entry ((%x u8) (%y u8)) (= %n (leading_zeros %x %y)) (ret %n)))"""),
    # A square root takes one float, and gives one of the same type.
    "sqrt_of_an_integer": ("does_apply", """
        (fun f u32 (u32) (entry ((%x u32)) (= %n (sqrt %x)) (ret %n)))"""),
    "sqrt_of_two_operands": ("takes_one_operand", """
        (fun f f64 (f64 f64) (entry ((%x f64) (%y f64)) (= %n (sqrt %x %y)) (ret %n)))"""),
    "sqrt_changes_the_type": ("returning_function", """
        (fun f f32 (f64) (entry ((%x f64)) (= %n (sqrt %x)) (ret %n)))"""),
    # A pointer offset takes a pointer and a `usize`, and gives a pointer of the same type.
    "ptr_offset_of_a_non_pointer": ("ptr_offset_operands", """
        (fun f usize (usize) (entry ((%x usize)) (= %y (copy %x)) (unsafe (= %n (ptr_offset %x %y))) (ret %n)))"""),
    "ptr_offset_by_a_u32": ("ptr_offset_operands", """
        (fun f (ptr u8) ((ptr u8) u32) (entry ((%p (ptr u8)) (%x u32)) (unsafe (= %n (ptr_offset %p %x))) (ret %n)))"""),
    # A block brand parameter cannot rebind `static` or a function brand: the jump would turn a fresh
    # witness into `Brand[static]` or into the caller's brand.
    "block_brand_rebinds_static": ("cannot rebind a function brand", """
        (fun forge (brand $static) ()
          (entry () (= %f (fresh)) (= %w (open %f ($a))) (jmp (next $a) %w))
          (next ($static) ((%x (brand $static))) (ret %x)))"""),
    "block_brand_rebinds_generic": ("cannot rebind a function brand", """
        (fun g (forall ($b) () (brand $b) ()
          (entry () (= %f (fresh)) (= %w (open %f ($a))) (jmp (next $a) %w))
          (next ($b) ((%x (brand $b))) (ret %x))))"""),
    "static_as_generic_brand": ("static is not a parameter name", """
        (fun h (forall ($static) () u32 ((brand $static))
          (entry ((%x (brand $static))) (= %r (const u32 0)) (ret %r))))"""),

    # A block's `known` contract names a variant of the enum at its path.
    "known_unknown_variant": ("known_contract_names_a_variant", """
        (type L! (struct (a u32)))
        (type E! (enum (A L!) (B u32)))
        (fun f u32 ()
          (locals (&x E!))
          (entry () (= %n (const u32 0)) (ret %n))
          (done ((%r u32)) (known &x Nope) (ret %r)))"""),
    "known_not_an_enum": ("known_contract_names_a_variant", """
        (fun f u32 ()
          (locals (&x u32))
          (entry () (= %n (const u32 0)) (ret %n))
          (done ((%r u32)) (known &x A) (ret %r)))"""),

    # An instance method takes its trait method's own parameters, in order and kind, and no premises:
    # those would never be discharged.
    "instance_method_premise": ("instance_method_has_own_quantifier", """
        (trait K (T) (keep T (T)))
        (trait Z (T))
        (instance K (u32) (method keep (forall () ((Z u32)) u32 (u32) (entry ((%x u32)) (ret %x)))))"""),

    # An instance has exactly its trait's methods, once each.
    "duplicate_instance_method": ("duplicate_instance_method", """
        (trait K (T) (keep T (T)))
        (instance K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x)))
                          (method keep u32 (u32) (entry ((%x u32)) (ret %x))))"""),
    "extra_instance_method": ("instance_method_not_in_trait", """
        (trait K (T) (keep T (T)))
        (instance K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x)))
                          (method extra u32 (u32) (entry ((%x u32)) (ret %x))))"""),
    "instance_method_place_mode": ("method_does_match_trait", """
        (trait K (T) (keep u32 ((&mut T))))
        (instance K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x))))"""),
    "duplicate_trait_method": ("duplicate_trait_method", "(trait K (T) (keep T (T)) (keep T (T)))"),
    # An instance of an unsafe trait is unsafe itself, as it takes on the trait's obligations; no other is.
    "unsafe_trait_safe_instance": ("instance_unsafe_as_its_trait", """
        (trait (unsafe) K (T) (keep T (T)))
        (instance K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x))))"""),
    "safe_trait_unsafe_instance": ("instance_unsafe_as_its_trait", """
        (trait K (T) (keep T (T)))
        (instance (unsafe) K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x))))"""),
    "instance_method_lacks_own_parameter": ("instance_method_has_own_quantifier", """
        (trait K (T) (pick R (T R) (forall (R) ())))
        (instance K (u32) (method pick u32 (u32 u32) (entry ((%x u32) (%r u32)) (ret %r))))"""),
    "instance_method_own_parameter_kind": ("instance_method_has_own_quantifier", """
        (trait K (T) (pick R (T R) (forall (R) ())))
        (instance K (u32) (method pick (forall ($r) () (brand $r) (u32 (brand $r)) (entry ((%x u32) (%r (brand $r))) (ret %r)))))"""),
    # A trait call gives the method's own type arguments after the trait's.
    "trait_call_lacks_method_arguments": ("wrong number of type arguments", """
        (trait K (T) (pick R (T R) (forall (R) ())))
        (instance K (u32) (method pick (forall (R) () R (u32 R) (entry ((%x u32) (%r R)) (ret %r)))))
        (fun f u32 () (entry () (= %a (const u32 1)) (= %b (const u32 2)) (= %y (trait_call K pick (u32) %a %b)) (ret %y)))"""),

    # Code with no module has no shape authority over a restricted declaration.
    "moduleless_destruct": ("not exposed", """
        (type (in (module 0 a) abstract) Secret (struct (k u32)))
        (fun h u32 (Secret) (entry ((%s Secret)) (= %k (destruct %s Secret)) (ret %k)))"""),
    "moduleless_construct": ("not exposed", """
        (type (in (module 0 a) abstract) Secret (struct (k u32)))
        (fun h Secret () (entry () (= %k (const u32 1)) (= %s (construct Secret %k)) (ret %s)))"""),
    "foreign_data_initializer": ("not exposed", """
        (type (in (module 0 a) abstract) Secret (struct (k u32)))
        (data (in (module 0 b)) forged Secret (7))"""),

    # Unsafe operations do not conjure Never, packages, brand witnesses or values of abstract types.
    "cast_to_never": ("unsafe_cast_cannot_produce", """
        (type L! (struct (a u32)))
        (fun (unsafe) h u32 (L! u32) (entry ((%l L!) (%x u32)) (unsafe (= %n (cast %x !))) (unreachable)))"""),
    "deref_to_never": ("unsafe_read_cannot_produce_never", """
        (fun (unsafe) h u32 ((ptr !)) (entry ((%p (ptr !)))
          (unsafe (= %n (ptr_load %p))) (unreachable)))"""),
    # Nor a value that holds Never: a named type's fields are its value.
    "deref_to_struct_holding_never": ("unsafe_read_cannot_produce_never", """
        (type L! (struct (a u32)))
        (type S (struct (n !)))
        (fun (unsafe) h u32 (L! (ptr S)) (entry ((%l L!) (%p (ptr S)))
          (unsafe (= %s (ptr_load %p))) (= %n (destruct %s S)) (unreachable)))"""),
    "lend_target_holding_never": ("unsafe_read_cannot_produce_never", """
        (type S (struct (n !)))
        (fun get u32 ((&mut S)) (entry ((&s S)) (= %v (load &s)) (= %n (destruct %v S)) (unreachable)))
        (fun h u32 ((ptr S)) (entry ((%p (ptr S))) (unsafe (= %r (call get &*%p))) (ret %r)))"""),
    "deref_to_tuple_holding_never": ("unsafe_read_cannot_produce_never", """
        (type L! (struct (a u32)))
        (fun (unsafe) h u32 (L! (ptr (tuple !))) (entry ((%l L!) (%p (ptr (tuple !))))
          (unsafe (= %s (ptr_load_volatile %p))) (= %n (destruct %s (tuple !))) (unreachable)))"""),
    "cast_to_static_brand": ("unsafe_cast_cannot_produce", """
        (fun (unsafe) h (brand $static) (u32)
          (entry ((%x u32)) (unsafe (= %b (cast %x (brand $static)))) (ret %b)))"""),
    "cast_to_nested_package": ("unsafe_cast_cannot_produce", """
        (fun (unsafe) h (tuple (exists ($k) (brand $k))) ((tuple u32))
          (entry ((%x (tuple u32))) (unsafe (= %n (cast %x (tuple (exists ($k) (brand $k)))))) (ret %n)))"""),
    "cast_to_named_function": ("unsafe_cast_cannot_produce", """
        (type S (struct (f (fn () u32))))
        (fun (unsafe) h S (u64) (entry ((%x u64)) (unsafe (= %s (cast %x S))) (ret %s)))"""),
    "cast_to_nested_named_brand": ("unsafe_cast_cannot_produce", """
        (type W (struct (b (brand $static))))
        (type O (struct (n u64) (w W)))
        (fun (unsafe) h O (u64) (entry ((%x u64)) (unsafe (= %o (cast %x O))) (ret %o)))"""),
    "cast_from_named_function": ("unsafe_cast_cannot_produce", """
        (type S (struct (f (fn () u32))))
        (fun (unsafe) h u64 (S) (entry ((%s S)) (unsafe (= %x (cast %s u64))) (ret %x)))"""),
    "cast_from_abstract": ("unsafe_cast_cannot_produce", """
        (fun (unsafe) h (forall (T) () u32 (T) (entry ((%x T)) (unsafe (= %n (cast %x u32))) (ret %n))))"""),

    # A raw pointer is cast only to or from a pointer or an integer, named types unfolded: a struct
    # holding a pointer is not one.
    "cast_pointer_to_struct_of_pointer": ("pointer_cast_pointer_or_integer", """
        (type W (struct (p (ptr u8))))
        (fun (unsafe) h W ((ptr u8)) (entry ((%p (ptr u8))) (unsafe (= %w (cast %p W))) (ret %w)))"""),
    "cast_struct_of_pointer_to_pointer": ("pointer_cast_pointer_or_integer", """
        (type W (struct (p (ptr u8))))
        (fun (unsafe) h (ptr u8) (W) (entry ((%w W)) (unsafe (= %p (cast %w (ptr u8)))) (ret %p)))"""),
    "cast_pointer_to_float": ("pointer_cast_pointer_or_integer", """
        (fun (unsafe) h f64 ((ptr u8)) (entry ((%p (ptr u8))) (unsafe (= %f (cast %p f64))) (ret %f)))"""),

    # Re-entering a nominal type's premises must descend. A brand an existential binds is a different
    # variable from the function's brand, however each is spelled: here the reentry into A changes its
    # brand argument while shrinking the other, so it does not descend under either spelling.
    "descent_through_shadowing_binder": ("the premises of A require A again at arguments that are not smaller", """
        (trait P (T))
        (trait Q (T))
        (type A (forall ($a T) ((P T)) (tuple)))
        (type B (forall ()
          ((Q (exists ($a) (tuple (A $a u32) (brand $a)))))
          (tuple)))
        (instance P (u32))
        (instance Q ((exists ($c) (tuple (A $c u32) (brand $c)))))
        (instance P ((tuple u32 B)))
        (fun f (forall ($a) () u32 ((A $a (tuple u32 B)))
          (entry ((%x (A $a (tuple u32 B)))) (= %r (const u32 1)) (ret %r))))"""),
    "descent_through_renamed_binder": ("the premises of A require A again at arguments that are not smaller", """
        (trait P (T))
        (trait Q (T))
        (type A (forall ($a T) ((P T)) (tuple)))
        (type B (forall ()
          ((Q (exists ($b) (tuple (A $b u32) (brand $b)))))
          (tuple)))
        (instance P (u32))
        (instance Q ((exists ($c) (tuple (A $c u32) (brand $c)))))
        (instance P ((tuple u32 B)))
        (fun f (forall ($a) () u32 ((A $a (tuple u32 B)))
          (entry ((%x (A $a (tuple u32 B)))) (= %r (const u32 1)) (ret %r))))"""),

    # Atomic read-modify-write takes integers; other atomics take integers, bools or pointers. A type
    # parameter takes them under the premise that says so: `Atomic` for a load, store, swap or
    # compare-exchange, and `AtomicInteger` for the arithmetic too.
    "atomic_load_of_parameter": ("atomic_pointee_type", """
        (fun (unsafe) h (forall (T) () T ((ptr T)) (entry ((%p (ptr T)))
          (unsafe (= %v (ptr_atomic_load relaxed %p))) (ret %v))))"""),
    "atomic_fetch_under_atomic": ("atomic_pointee_type", """
        (fun (unsafe) h (forall (T) ((Atomic T)) T ((ptr T) T) (entry ((%p (ptr T)) (%x T))
          (unsafe (= %v (ptr_atomic_fetch_add relaxed %p %x))) (ret %v))))"""),
    "atomic_premise_unmet": ("unsatisfied_premise", """
        (fun (unsafe) h (forall (T) ((Atomic T)) T ((ptr T)) (entry ((%p (ptr T)))
          (unsafe (= %v (ptr_atomic_load relaxed %p))) (ret %v))))
        (fun (unsafe) g (tuple u32 u32) ((ptr (tuple u32 u32))) (entry ((%p (ptr (tuple u32 u32))))
          (unsafe (= %v (call (h (tuple u32 u32)) %p))) (ret %v)))"""),
    "atomic_fetch_on_struct": ("atomic_pointee_type", """
        (type S (struct (a u32)))
        (fun (unsafe) h u32 ((ptr S) S) (entry ((%p (ptr S)) (%s S))
          (unsafe (= %v (ptr_atomic_fetch_add seq_cst %p %s))) (= %r (const u32 0)) (ret %r)))"""),

    # A foreach type has an expansion at every instantiation: `*F` matches only pointer components, so its
    # source must show them as written, whatever its type arguments are, and not through a name.
    "pointer_pattern_over_leaf": ("foreach \\*F needs a source written with pointer components", """
        (fun main i32 ()
          (entry () (= %n (sizeof (foreach ((ptr F) bool) bool))) (= %z (const i32 0)) (ret %z)))"""),
    "pointer_pattern_over_parameter": ("foreach \\*F needs a source written as a pointer \\*P, as a type parameter decides its shape", """
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (foreach ((ptr F) T) F))) (ret %n))))"""),
    "pointer_pattern_over_mixed_tuple": ("foreach \\*F needs a source written with pointer components", """
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (foreach ((ptr F) (tuple (ptr u8) T)) F))) (ret %n))))"""),
    "pointer_pattern_over_sum": ("foreach \\*F needs a source written with pointer components", """
        (type Opt (enum (none (tuple)) (some (ptr u8))))
        (fun g usize () (entry () (= %n (sizeof (foreach ((ptr F) Opt) F))) (ret %n)))"""),
    "pointer_pattern_through_a_name": ("foreach \\*F needs a source written with pointer components", """
        (type P (struct (a (ptr u8)) (b (ptr u16))))
        (fun g usize () (entry () (= %n (sizeof (foreach ((ptr F) P) F))) (ret %n)))"""),
    "pointer_pattern_in_declaration": ("foreach \\*F needs a source written as a pointer \\*P, as a type parameter decides its shape in type Holder!", """
        (type Holder! (forall (T) () (struct (f (foreach ((ptr F) T) F)))))"""),
    # A traversal through a pointer reaches a product, an array or a leaf: a pointer to a sum is never
    # exposed, so no traversal has one as its source, though the foreach type over it is formed.
    "foreach_through_pointer_to_sum": ("foreach_source_not_exposed", """
        (type Opt (enum (none (tuple)) (some u8)))
        (fun mapper (forall (F) () u32 ((ptr F)) (entry ((%x (ptr F))) (= %z (const u32 0)) (ret %z))))
        (fun walk (foreach ((ptr F) (ptr Opt)) u32) ((ptr Opt))
          (entry ((%p (ptr Opt))) (unsafe (= %out (foreach (foreach ((ptr F) (ptr Opt)) u32) %p mapper))) (ret %out)))"""),

    # A function type quantifies nothing: a function's brands and premises are settled where its value is
    # made.
    "function_type_quantifier": ("a function type quantifies nothing", """
        (fun h u32 ((fn (forall ($k) () u32 ((brand $k)))))
          (entry ((%f (fn (forall ($k) () u32 ((brand $k)))))) (= %r (const u32 0)) (ret %r)))"""),

    # Pointer projection names the pointer's type exactly.
    "pointer_destruct_wrong_type": ("destruct", """
        (type S (struct (a u32)))
        (fun h u32 ((ptr S)) (entry ((%p (ptr S)))
          (= %a (destruct %p u64)) (= %r (const u32 0)) (ret %r)))"""),

    # Literals have one spelling.
    "unsigned_negative_zero": ("invalid", "(fun h u32 () (entry () (= %r (const u32 -0)) (ret %r)))"),
    "bool_capitalized": ("invalid", "(fun h bool () (entry () (= %r (const bool True)) (ret %r)))"),
    "bool_digit": ("invalid", "(fun h bool () (entry () (= %r (const bool 1)) (ret %r)))"),

    # Branching is on a bool, or on an enum with one arm per variant: integer matches, grouped arms and
    # wildcards are the frontend's to expand.
    "integer_jnz": ("jnz_bool_condition", """
        (fun h u32 (u32) (entry ((%c u32)) (jnz %c (a) (b)))
          (a () (= %r (const u32 0)) (ret %r)) (b () (= %r (const u32 1)) (ret %r)))"""),
    "integer_switch": ("switch_on_enum", """
        (fun h u32 (u32) (entry ((%c u32)) (switch %c u32 (0 a) (1 b)))
          (a () (= %r (const u32 0)) (ret %r)) (b () (= %r (const u32 1)) (ret %r)))"""),
    "wildcard_arm": ("switch_arm_per_variant", """
        (type E (enum (A u32) (B u32)))
        (fun h u32 (E) (entry ((%e E)) (switch %e E (A a) (_ b)))
          (a ((%n u32)) (ret %n)) (b ((%n u32)) (ret %n)))"""),
    "missing_arm": ("switch_arm_per_variant", """
        (type E (enum (A u32) (B u32)))
        (fun h u32 (E) (entry ((%e E)) (switch %e E (A a))) (a ((%n u32)) (ret %n)))"""),
    "switch_last_arm_drops_linear_value": ("linear_value_never_consumed", """
        (type E (enum (A u32) (B u32) (C u32)))
        (type H! (tuple u32))
        (fun f u32 (E H!) (entry ((%e E) (%h H!)) (switch %e E (A keep %h) (B keep %h) (C drop)))
          (keep ((%n u32) (%h H!)) (= %v (destruct %h H!)) (ret %v))
          (drop ((%n u32)) (ret %n)))"""),
    "branch_repeats_value_on_one_edge": ("was_already_consumed", """
        (fun f u32 (bool u32) (entry ((%c bool) (%x u32)) (jnz %c (one %x) (two %x %x)))
          (one ((%a u32)) (ret %a)) (two ((%a u32) (%b u32)) (ret %a)))"""),
    "branch_passes_its_consumed_condition": ("was_already_consumed", """
        (fun f bool (bool) (entry ((%c bool)) (jnz %c (done %c) (done %c)))
          (done ((%c bool)) (ret %c)))"""),

    # An edge newly assumes one path empty per root, or the leaves of one full struct/tuple tree.
    "edge_empties_through_a_variant": ("edge_empties_one_path_or_product_leaves", """
        (type E (enum (A (tuple u32 u32)) (B u32)))
        (fun f u32 ((&mut E)) (entry ((&e E)) (switch &e E (A a) (B b)))
          (a () (known &e A) (jmp out))
          (out () (known &e A) (empty &e.A.0) (empty &e.A.1)
            (= %x (const u32 0)) (= %u (store &e.A.0 %x)) (= %y (const u32 0)) (= %v (store &e.A.1 %y))
            (= %r (const u32 1)) (ret %r))
          (b () (known &e B) (= %r (const u32 0)) (ret %r)))"""),
    # The roots are checked in the order the block names them: the first error is the first root's.
    "edge_empties_roots_in_order": ("names_component", EDGE_EMPTIES_TWO_ROOTS),

    # A view opened inside a place is closed before the place is loaded or lent.
    "load_over_an_open_view": ("nested_view_open", """
        (type Pk (struct (pkg (exists ($h) (tuple u32 (brand $h))))))
        (fun f u32 ((&mut Pk)) (entry ((&k Pk)) (= %o (open &k.pkg ($o))) (= %whole (load &k))
          (= (%pkg) (destruct %whole Pk)) (= %r (const u32 0)) (ret %r)))"""),
    "lend_over_an_open_view": ("nested_view_open", """
        (type Pk (struct (pkg (exists ($h) (tuple u32 (brand $h))))))
        (fun g u32 ((&mut Pk)) (entry ((&k Pk)) (= %r (const u32 0)) (ret %r)))
        (fun f u32 ((&mut Pk)) (entry ((&k Pk)) (= %o (open &k.pkg ($o))) (= %r (call g &k))
          (= %c (pack (exists ($h) (tuple u32 (brand $h))) $o &k.pkg)) (ret %r)))"""),

    # A package's binder is its own brand, never a free brand: packing 'q as $r hides 'q only, so the
    # function's 'p0 is not the binder's.
    "pack_binder_is_not_a_free_brand": ("packing", """
        (fun f (forall ($p0 $q) () u32 ((brand $p0) (brand $q))
          (entry ((%a (brand $p0)) (%b (brand $q)))
            (= %v (construct (tuple (brand $q) (brand $p0)) %b %a))
            (= %k (pack (exists ($r) (tuple (brand $r) (brand $r))) ($q) %v))
            (= %r (const u32 0)) (ret %r))))"""),

    # A package's binders are distinct and shadow no brand in scope where the type is written: not
    # 'static, a brand parameter, a brand a block opened, or an enclosing package's binder.
    "exists_binder_shadows_function_brand": ("an existential brand binder shadows a brand in scope", """
        (fun f (forall ($k) () u32 ((brand $k))
          (entry ((%a (brand $k)))
            (= %p (pack (exists ($k) (brand $k)) ($k) %a))
            (= %r (const u32 0)) (ret %r))))"""),
    "exists_binder_shadows_opened_brand": ("an existential brand binder shadows a brand in scope", """
        (fun f u32 ()
          (entry () (= %f (fresh)) (= %w (open %f ($a)))
            (= %p (pack (exists ($a) (brand $a)) ($a) %w))
            (= %r (const u32 0)) (ret %r)))"""),
    "exists_binder_shadows_enclosing_binder": ("an existential brand binder shadows a brand in scope",
        "(type E (exists ($k) (tuple (brand $k) (exists ($k) (brand $k)))))"),
    "exists_binder_repeats": ("duplicate parameter", "(type E (exists ($k $k) (brand $k)))"),
    "exists_binder_static": ("static is not a parameter name", "(type E (exists ($static) (brand $static)))"),

    # `fn` names every brand of its function, each in scope where the value is made.
    "function_value_unnamed_brand": ("_ is not a type", """
        (fun g (forall ($b T) () T ((brand $b) T)
          (entry ((%w (brand $b)) (%x T)) (ret %x))))
        (fun h (forall ($b) () (fn ((brand $b) u32) u32) ()
          (entry () (= %f (fn (g _ u32))) (ret %f))))"""),
    "function_value_brand_out_of_scope": ("brand q is not in scope", """
        (fun g (forall ($b T) () T ((brand $b) T)
          (entry ((%w (brand $b)) (%x T)) (ret %x))))
        (fun h (fn ((brand $static) u32) u32) ()
          (entry () (= %f (fn (g $q u32))) (ret %f)))"""),

    # A parameter never has a declared type's name: it would read as the declaration wherever a type is
    # unfolded, so a field of type Foo would be returned as whatever f's Foo stands for, and dup's Box
    # would copy a linear argument as the plain struct Box.
    "parameter_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (type Bar (struct (f Foo)))
        (fun f (forall (Foo) () Foo (Bar)
          (entry ((%b Bar)) (= %x (destruct %b Bar)) (ret %x))))"""),
    "parameter_named_as_copy_type": ("Box is a declared type, not a parameter name", """
        (type Box (struct (k u32)))
        (fun dup (forall (Box) () (tuple Box Box) (Box)
          (entry ((%b Box))
            (= %k (destruct %b Box)) (= %k2 (copy %k))
            (= %b1 (construct Box %k)) (= %b2 (construct Box %k2))
            (= %r (construct (tuple Box Box) %b1 %b2)) (ret %r))))"""),
    "foreach_binder_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (type T! (forall (S) () (struct (f (foreach (Foo S) Foo)))))"""),
    "existential_binder_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (type T (struct (f (exists ($Foo) (brand $Foo)))))"""),
    "block_brand_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (fun f u32 ()
          (entry () (= %f (fresh)) (= %w (open %f ($a))) (jmp (next $a) %w))
          (next ($Foo) ((%x (brand $Foo))) (= %r (const u32 0)) (ret %r)))"""),
    "trait_parameter_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (trait K (Foo) (keep Foo (Foo)))"""),
    "instance_parameter_named_as_type": ("Foo is a declared type, not a parameter name", """
        (type Foo (struct (a u64)))
        (trait K (T))
        (instance K (forall (Foo) () ((ptr Foo))))"""),

    # A mapper is checked against a foreach's binders as new variables, never as the caller's type
    # parameters of the same name: m's X is the binder F, a u64, not the caller's F, so the row
    # (F, F) would turn a u64 into an F, and the premise K[F] would hold of a u64.
    "foreach_binder_is_not_a_caller_parameter": ("mapper_does_map", """
        (fun m (forall (X Y) () (tuple X Y) (X Y)
          (entry ((%x X) (%y Y)) (= %t (construct (tuple X Y) %x %y)) (ret %t))))
        (fun f (forall (F) ((Copy F)) u64 (F)
          (entry ((%c F))
            (= %z (const u64 0)) (= %s (construct (tuple u64) %z))
            (= %r (foreach (foreach (F (tuple u64)) (tuple F F)) %s (m F) %c))
            (= %row (destruct %r (foreach (F (tuple u64)) (tuple F F))))
            (= (%a %b) (destruct %row (tuple u64 u64))) (ret %b))))"""),
    "foreach_binder_is_not_a_caller_parameter_renamed": ("mapper_does_map", """
        (fun m (forall (X Y) () (tuple X Y) (X Y)
          (entry ((%x X) (%y Y)) (= %t (construct (tuple X Y) %x %y)) (ret %t))))
        (fun f (forall (F) ((Copy F)) u64 (F)
          (entry ((%c F))
            (= %z (const u64 0)) (= %s (construct (tuple u64) %z))
            (= %r (foreach (foreach (G (tuple u64)) (tuple G G)) %s (m F) %c))
            (= %row (destruct %r (foreach (G (tuple u64)) (tuple G G))))
            (= (%a %b) (destruct %row (tuple u64 u64))) (ret %b))))"""),
    "foreach_binder_takes_no_caller_premise": ("unsatisfied_premise", """
        (trait K (T) (k u32 (T)))
        (fun m (forall (X) ((K X)) u32 (X)
          (entry ((%x X)) (= %r (trait_call K k (X) %x)) (ret %r))))
        (fun f (forall (F) ((K F)) (foreach (F (tuple u64)) u32) ()
          (entry ()
            (= %z (const u64 0)) (= %s (construct (tuple u64) %z))
            (= %r (foreach (foreach (F (tuple u64)) u32) %s m)) (ret %r))))"""),
    "foreach_binder_takes_no_caller_premise_renamed": ("unsatisfied_premise", """
        (trait K (T) (k u32 (T)))
        (fun m (forall (X) ((K X)) u32 (X)
          (entry ((%x X)) (= %r (trait_call K k (X) %x)) (ret %r))))
        (fun f (forall (F) ((K F)) (foreach (G (tuple u64)) u32) ()
          (entry ()
            (= %z (const u64 0)) (= %s (construct (tuple u64) %z))
            (= %r (foreach (foreach (G (tuple u64)) u32) %s m)) (ret %r))))"""),

    # No foreach type is the source of a traversal or a map, not even by a premise.
    "foreach_mapped_over_a_foreach_source": ("foreach_source_not_exposed", """
        (fun m (forall (X) () X (X) (entry ((%x X)) (ret %x))))
        (fun f (forall (S) ((Exposed (foreach (G S) G))) (foreach (F (foreach (G S) G)) F) ((foreach (F (foreach (G S) G)) F))
          (entry ((%v (foreach (F (foreach (G S) G)) F)))
            (= %r (foreach (foreach (F (foreach (G S) G)) F) %v m)) (ret %r))))"""),
    # A foreach type holding itself by value through the pointee of its pointer source, the origin of
    # its rows, has no finite layout.
    "foreach_holds_itself_through_its_origin": ("type Wrap!: infinite by-value layout", """
        (type Wrap! (forall (X) () (struct (f (foreach ((ptr F) (ptr (foreach (G X) (Wrap! X)))) F)))))"""),

    # An enum has at least one variant: a sum of none would be a type with no value.
    "empty_enum_declaration": ("an enum has at least one variant", "(type E (enum))"),
    # An array has at least one element, wherever its type is written.
    "empty_array_declaration": ("an array has at least one element", "(type A (array u8 0))"),
    "empty_array_written": ("an array has at least one element", """
        (fun f usize () (entry () (= %n (sizeof (tuple (array u64 0)))) (ret %n)))"""),
    # A data item is Copy: its static object is never written, so a load through a pointer to it may not
    # move a linear value out, a forced-linear type's whose fields are all Copy included.
    "data_linear": ("data_type_not_copy", """
        (type L! (struct (n u32)))
        (data d L! (7))"""),
    "data_holding_linear": ("data_type_not_copy", """
        (type L! (struct (n u32)))
        (data d (tuple u8 (array L! 2)) (1 ((2) (3))))"""),

    "empty_enum_written": ("an enum has at least one variant", """
        (fun f usize () (entry () (= %n (sizeof (tuple (enum)))) (ret %n)))"""),

    # A raw load, store or alloca is never at a zero-size type, Copy or not: unit, an array of
    # zero-size elements, a brand witness, a package of one, a capability and a struct of such. At a type that mentions
    # a parameter it needs Sized of the type: an exact premise, or a part with bytes whatever the
    # parameters are.
    "zero_size_unit_load": ("raw_access_at_zero_size", """
        (fun (unsafe) f (tuple) ((ptr (tuple))) (entry ((%p (ptr (tuple)))) (unsafe (= %u (ptr_load %p))) (ret %u)))"""),
    "zero_size_array_store": ("raw_access_at_zero_size", """
        (fun (unsafe) f (tuple) ((ptr (array (tuple) 3)) (array (tuple) 3))
          (entry ((%p (ptr (array (tuple) 3))) (%a (array (tuple) 3))) (unsafe (= %u (ptr_store %p %a))) (ret %u)))"""),
    "zero_size_alloca": ("raw_access_at_zero_size", """
        (type Marker (struct))
        (fun (unsafe) f (tuple) () (entry () (unsafe (= %p (alloca Marker))) (= %u (construct (tuple))) (ret %u)))"""),
    "zero_size_linear_store": ("raw_access_at_zero_size", """
        (type Cap! (struct))
        (fun (unsafe) f (tuple) ((ptr Cap!) Cap!) (entry ((%p (ptr Cap!)) (%c Cap!))
          (unsafe (= %u (ptr_store %p %c))) (ret %u)))"""),
    "zero_size_linear_volatile_store": ("raw_access_at_zero_size", """
        (type Cap! (struct))
        (fun (unsafe) f (tuple) ((ptr (tuple Cap! (tuple))) (tuple Cap! (tuple)))
          (entry ((%p (ptr (tuple Cap! (tuple)))) (%c (tuple Cap! (tuple))))
            (unsafe (= %u (ptr_store_volatile %p %c))) (ret %u)))"""),
    "zero_size_linear_load": ("raw_access_at_zero_size", """
        (type Cap! (struct))
        (fun (unsafe) f Cap! ((ptr Cap!)) (entry ((%p (ptr Cap!))) (unsafe (= %c (ptr_load %p))) (ret %c)))"""),
    "zero_size_witness_load": ("raw_access_at_zero_size", """
        (type W (forall ($k) () (struct (b (brand $k)) (u (tuple)))))
        (fun (unsafe) f (forall ($k) () (W $k) ((ptr (W $k))) (entry ((%p (ptr (W $k)))) (unsafe (= %w (ptr_load_volatile %p))) (ret %w))))"""),
    "zero_size_witness_store": ("raw_access_at_zero_size", """
        (fun (unsafe) f (forall ($k) () (tuple) ((ptr (brand $k)) (brand $k))
          (entry ((%p (ptr (brand $k))) (%b (brand $k))) (unsafe (= %u (ptr_store %p %b))) (ret %u))))"""),
    "zero_size_package_load": ("raw_access_at_zero_size", """
        (fun (unsafe) f (exists ($a) (brand $a)) ((ptr (exists ($a) (brand $a))))
          (entry ((%p (ptr (exists ($a) (brand $a))))) (unsafe (= %w (ptr_load %p))) (ret %w)))"""),
    "parameter_load_without_sized": ("raw_access_needs_sized", """
        (fun (unsafe) f (forall (T) ((Copy T)) T ((ptr T)) (entry ((%p (ptr T))) (unsafe (= %v (ptr_load %p))) (ret %v))))"""),
    "parameter_alloca_without_sized": ("raw_access_needs_sized", """
        (fun (unsafe) f (forall (T) () (ptr T) () (entry () (unsafe (= %p (alloca T))) (ret %p))))"""),
    "parameter_tuple_from_sized_parts": ("raw_access_needs_sized", """
        (fun (unsafe) f (forall (T U) ((Sized T) (Sized U)) (tuple) ((ptr (tuple T U)) (tuple T U))
          (entry ((%p (ptr (tuple T U))) (%v (tuple T U))) (unsafe (= %u (ptr_store %p %v))) (ret %u))))"""),
    # The premise is discharged where the generic function is called, by shape or by the caller's own.
    "parameter_load_at_a_brand_holding_struct": ("unsatisfied_premise", """
        (type W (forall ($k) () (struct (b (brand $k)) (u (tuple)))))
        (fun (unsafe) get (forall (T) ((Copy T) (Sized T)) T ((ptr T)) (entry ((%p (ptr T))) (unsafe (= %v (ptr_load %p))) (ret %v))))
        (fun (unsafe) f (W $static) ((ptr (W $static)))
          (entry ((%p (ptr (W $static)))) (= %w (call (get (W $static)) %p)) (ret %w)))"""),

    # A zero-size type is erased: an unsafe cast has no representation of one to reinterpret, and C has
    # no zero-size parameter or object for an extern.
    "cast_to_unit": ("zero_size_type_has_no_memory_form", """
        (fun (unsafe) h (tuple) (u8) (entry ((%x u8)) (unsafe (= %u (cast %x (tuple)))) (ret %u)))"""),
    "cast_from_unit": ("zero_size_type_has_no_memory_form", """
        (fun (unsafe) h u8 ((tuple)) (entry ((%u (tuple))) (unsafe (= %x (cast %u u8))) (ret %x)))"""),
    "extern_unit_parameter": ("zero_size_type_has_no_memory_form", "(extern fun f u32 ((tuple)))"),
    # There is no extern value: a foreign datum is reached through a function that returns a pointer to it.
    "extern_value": ("an extern is \\(extern fun NAME RET \\(PTYPE\\*\\)\\)", "(extern value v (tuple u64 u8))"),

    # What foreign code hands back is reinterpreted from C's bytes, as a cast's result is: it holds
    # nothing only checked code makes, and no layout the compiler chooses.
    "extern_result_brand": ("extern_result_cannot_produce", """
        (type W (struct (n u64) (b (brand $static))))
        (extern fun forge W ())"""),
    "extern_result_safe_function": ("extern_result_cannot_produce", "(extern fun make (fn () u32) ())"),
    "extern_result_package": ("extern_result_cannot_produce", "(extern fun make (tuple u64 (exists ($k) (brand $k))) ())"),
    "extern_result_holding_never": ("extern_result_cannot_produce", "(extern fun make (tuple u64 !) ())"),
    "extern_result_enum": ("extern_result_layout_chosen", """
        (type E (enum (A u32) (B u64)))
        (extern fun make (tuple u64 E) ())"""),
    "extern_result_non_null": ("extern_result_layout_chosen", "(extern fun make (non_null u8) ())"),
    # A function type in an extern's signature is an `unsafe fn` type, anywhere: behind a pointer and in
    # a named type's fields too. Foreign code makes the arguments of one and takes its result, or hands
    # it back, so its parameters and result are checked both as an extern's parameters and as its result,
    # to any depth, and its result is zero-size only if it is Copy, as C's void is.
    "extern_safe_function_parameter": ("extern_safe_function_type", "(extern fun take u32 ((fn () u32)))"),
    "extern_safe_function_behind_pointer": ("extern_safe_function_type", """
        (type Callback (struct (run (fn () bool))))
        (extern fun take u32 ((ptr Callback)))"""),
    "extern_safe_function_inside_unsafe": ("extern_safe_function_type",
                                           "(extern fun take u32 ((fn (unsafe) ((fn () u32)) u32)))"),
    "extern_callback_takes_witness": ("extern_result_cannot_produce",
                                      "(extern fun take u32 ((fn (unsafe) ((tuple u8 (brand $static))) u32)))"),
    "extern_callback_takes_enum": ("extern_result_layout_chosen", """
        (type E (enum (A u32) (B u64)))
        (extern fun take u32 ((fn (unsafe) (E) u32)))"""),
    "extern_callback_takes_unit": ("zero_size_type_has_no_memory_form",
                                   "(extern fun take u32 ((fn (unsafe) ((tuple)) u32)))"),
    "extern_callback_returns_package": ("extern_result_cannot_produce",
                                        "(extern fun take u32 ((fn (unsafe) () (exists ($k) (brand $k)))))"),
    "extern_callback_returns_witness": ("extern_result_cannot_produce",
                                        "(extern fun take u32 ((fn (unsafe) () (brand $static))))"),
    "extern_nested_callback": ("extern_result_layout_chosen", """
        (extern fun make (fn (unsafe) ((fn (unsafe) ((non_null u8)) u32)) u32) ())"""),
    # `sizeof` of a foreach type whose pointer source mentions a parameter needs `Exposed` of the source,
    # as a traversal does, so no instantiation makes it a pointer to a sum; a closed one is formed only
    # where the pointee is no sum (foreach_type_over_pointer_to_sum).
    "sizeof_foreach_pointer_source_not_exposed": ("foreach_source_not_exposed", """
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (foreach ((ptr F) (ptr T)) (tuple F)))) (ret %n))))"""),
    # `sizeof` of a foreach type, an alias of one too, needs `Exposed` of its source, whatever that is: a
    # type parameter, a foreach type, a pointer to a sum, or a closed type whose shape is restricted to
    # another module.
    "sizeof_foreach_over_a_parameter": ("foreach_source_not_exposed", """
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (foreach (F T) u8))) (ret %n))))"""),
    "sizeof_foreach_alias_over_a_parameter": ("foreach_source_not_exposed", """
        (type A (forall (T) () (foreach (F T) u8)))
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (A T))) (ret %n))))"""),
    "sizeof_foreach_over_a_foreach": ("foreach_source_not_exposed", """
        (fun f usize () (entry () (= %n (sizeof (foreach (G (foreach (F (tuple u32)) F)) G))) (ret %n)))"""),
    "sizeof_foreach_over_a_pointer_to_a_sum": ("foreach_source_not_exposed", """
        (type Opt (enum (none (tuple)) (some u8)))
        (fun f usize () (entry () (= %n (sizeof (foreach ((ptr F) (ptr Opt)) F))) (ret %n)))"""),
    "sizeof_foreach_over_a_hidden_shape": ("foreach_source_not_exposed", """
        (type (in (module 0 a) abstract) Secret (struct (k u32)))
        (fun (in (module 0 b)) h usize () (entry () (= %n (sizeof (foreach (F Secret) u8))) (ret %n)))"""),
    "sizeof_foreach_value_pattern_pointer_source_not_exposed": ("foreach_source_not_exposed", """
        (fun g (forall (T) () usize () (entry () (= %n (sizeof (foreach (F (ptr T)) (tuple F)))) (ret %n))))"""),
    "raw_target_lend_without_sized": ("raw_access_needs_sized", """
        (fun get (forall (T) () u32 ((&mut T)) (entry ((&x T)) (= %r (const u32 0)) (ret %r))))
        (fun (unsafe) f (forall (T) () u32 ((ptr T)) (entry ((%p (ptr T))) (unsafe (= %r (call (get T) &*%p))) (ret %r))))"""),
    # Foreign code calls an `unsafe fn` of the signature with values: it lends no place, so no function
    # type in an extern's signature takes a place parameter, nested or behind a pointer.
    "extern_zero_size_linear_result": ("extern_zero_size_linear_result", """
        (type Cap! (struct))
        (extern fun make Cap! ())"""),
    "extern_callback_takes_place": ("extern_place_parameter", "(extern fun take u32 ((fn (unsafe) ((&mut u32)) u32)))"),
    "extern_nested_callback_takes_place": ("extern_place_parameter", """
        (type Callback (struct (run (fn (unsafe) (u8 (&mut u64)) u8))))
        (extern fun make (fn (unsafe) ((ptr Callback)) u32) ())"""),

    # Compiler-reserved traits are sealed, and a Copy premise names a parameter.
    "user_exposed_trait": ("trait_name_is_reserved", "(trait Exposed (T)) (instance Exposed (u32))"),
    "user_sized_trait": ("trait_name_is_reserved", "(trait Sized (T)) (instance Sized (u32))"),
    "user_atomic_trait": ("trait_name_is_reserved", "(trait Atomic (T)) (instance Atomic ((tuple u32 u32)))"),

    # `Sized[T]`: a finite layout of non-zero size. It holds of a type that mentions a parameter by the
    # caller's own premise for exactly it, or by a part with bytes whatever the parameters are; never of
    # a zero-size type, and it is no premise of a type declaration.
    "sized_parameter_without_premise": ("unsatisfied_premise", """
        (fun need (forall (T) ((Sized T)) u32 () (entry () (= %r (const u32 0)) (ret %r))))
        (fun f (forall (U) () u32 () (entry () (= %r (call (need U))) (ret %r))))"""),
    "sized_holding_only_parameters": ("unsatisfied_premise", """
        (fun need (forall (T) ((Sized T)) u32 () (entry () (= %r (const u32 0)) (ret %r))))
        (fun f (forall (U V) ((Sized U) (Sized V)) u32 () (entry () (= %r (call (need (tuple U V)))) (ret %r))))"""),
    "sized_zero_size": ("unsatisfied_premise", """
        (fun need (forall (T) ((Sized T)) u32 () (entry () (= %r (const u32 0)) (ret %r))))
        (fun f u32 () (entry () (= %r (call (need (tuple (tuple) (array (tuple) 2))))) (ret %r)))"""),
    "sized_brand_witness": ("unsatisfied_premise", """
        (fun need (forall (T) ((Sized T)) u32 () (entry () (= %r (const u32 0)) (ret %r))))
        (fun f u32 () (entry () (= %r (call (need (brand $static)))) (ret %r)))"""),
    "sized_premise_on_a_type": ("Sized is not a premise of a type declaration",
                                "(type W (forall (T) ((Sized T)) (struct (t T))))"),
    "copy_premise_on_a_type": ("Copy requires a type parameter name",
                               "(fun h (forall (T) ((Copy u32)) u32 () (entry () (= %r (const u32 0)) (ret %r))))"),
    "copy_premise_on_an_unknown_name": ("Copy requires a type parameter name",
                                        "(fun h (forall (T) ((Copy U)) u32 () (entry () (= %r (const u32 0)) (ret %r))))"),
}


class CoreSoundnessTests(unittest.TestCase):
    def test_rejected(self):
        for name, (error, source) in REJECTED.items():
            with self.subTest(case=name), self.assertRaisesRegex(KursError, error):
                check_program(parse_program(source))

    def test_the_first_error_does_not_depend_on_the_hash_seed(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "two_roots.kurs"
            path.write_text(EDGE_EMPTIES_TWO_ROOTS)
            for seed in range(8):
                with self.subTest(seed=seed):
                    result = subprocess.run([sys.executable, "-m", "kursal", str(path)], capture_output=True, text=True,
                                            cwd=Path(__file__).resolve().parents[1],
                                            env=dict(os.environ, PYTHONHASHSEED=str(seed)))
                    self.assertEqual((result.returncode, result.stderr), (1, "f/a: names_component\n"))

    def test_the_sound_forms_are_accepted(self):
        for source in (
            # An unsafe trait and its unsafe instance, which the written KURS keeps unsafe.
            """(trait (unsafe) K (T) (keep T (T)))
               (instance (unsafe) K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x))))""",
            # The bit counts of any integer are `u32`s.
            """(fun f u32 (u8 isize) (entry ((%x u8) (%y isize))
                 (= %z (copy %x)) (= %a (count_ones %x)) (= %b (leading_zeros %y)) (= %c (trailing_zeros %z))
                 (= %d (add %a %b)) (= %e (add %d %c)) (ret %e)))""",
            # A square root of either float, and a pointer offset by a `usize`, at a zero-size pointee too.
            """(fun f f32 (f64 f32) (entry ((%x f64) (%y f32)) (= %a (sqrt %x)) (= %b (sqrt %y)) (ret %b)))""",
            """(fun (unsafe) f (ptr (tuple)) ((ptr u64) (ptr (tuple)) usize)
                 (entry ((%p (ptr u64)) (%q (ptr (tuple))) (%n usize))
                   (= %m (copy %n)) (unsafe (= %a (ptr_offset %p %n))) (unsafe (= %b (ptr_offset %q %m))) (ret %b)))""",
            # A trait method with a parameter of its own, called at two types.
            """(trait K (T) (pick R (T R) (forall (R) ())))
               (instance K (u32) (method pick (forall (S) () S (u32 S) (entry ((%x u32) (%r S)) (ret %r)))))
               (fun f u32 () (entry () (= %a (const u32 1)) (= %b (const u64 2))
                 (= %y (trait_call K pick (u32 u64) %a %b)) (= %c (const u32 3)) (= %d (const u32 4))
                 (= %z (trait_call K pick (u32 u32) %c %d)) (ret %z)))""",
            # Atomics on a type parameter under `Atomic` and `AtomicInteger`, called at an integer.
            """(fun (unsafe) h (forall (T) ((AtomicInteger T)) T ((ptr T) T) (entry ((%p (ptr T)) (%x T))
                 (unsafe (= %v (ptr_atomic_fetch_add relaxed %p %x))) (ret %v))))
               (fun (unsafe) l (forall (T) ((Atomic T)) T ((ptr T)) (entry ((%p (ptr T)))
                 (unsafe (= %v (ptr_atomic_load acquire %p))) (ret %v))))
               (fun (unsafe) g u64 ((ptr u64) (ptr bool)) (entry ((%p (ptr u64)) (%q (ptr bool)))
                 (= %one (const u64 1)) (unsafe (= %a (call (h u64) %p %one))) (unsafe (= %b (call (l bool) %q))) (ret %a)))""",
            # Each edge can pass the same linear value, including two edges to the same block.
            """(fun f (forall (T) () T (bool T)
                 (entry ((%c bool) (%x T)) (jnz %c (done %x) (done %x)))
                 (done ((%x T)) (ret %x))))""",
            # A pointer gives pointer components whatever its pointee is but a sum: a leaf, a product
            # holding a sum, or a type parameter, whose `sizeof` needs `Exposed` of the source. A pointer
            # to a sum is a value still, and a component.
            """(type Opt (enum (none (tuple)) (some u8)))
               (fun f usize ((ptr Opt)) (entry ((%p (ptr Opt)))
                 (= %a (sizeof (foreach ((ptr F) (ptr bool)) F)))
                 (= %b (sizeof (foreach ((ptr F) (ptr (tuple u8 Opt))) F)))
                 (= %c (sizeof (foreach (F (tuple (ptr Opt) u8)) F)))
                 (= %d (sizeof (foreach ((ptr F) (tuple (ptr u8) (ptr u16))) F)))
                 (ret %a)))
               (fun g (forall (T) ((Exposed (ptr T))) usize ()
                 (entry () (= %n (sizeof (foreach ((ptr F) (ptr T)) F))) (ret %n))))""",
            # A block brand that is new to the function.
            """(fun f u32 ()
                 (entry () (= %f (fresh)) (= %w (open %f ($a))) (jmp (next $a) %w))
                 (next ($n) ((%x (brand $n))) (= %r (const u32 0)) (ret %r)))""",
            # A restricted declaration used by its owner.
            """(type (in (module 0 a) abstract) Secret (struct (k u32)))
               (fun (in (module 0 a)) h u32 (Secret) (entry ((%s Secret)) (= %k (destruct %s Secret)) (ret %k)))
               (data (in (module 0 a)) made Secret (7))""",
            # An unsafe cast may make and take apart a restricted type outside its module: the type's
            # invariants are the cast's obligation (lib/std/CONTRACTS.md, section 4).
            """(type (in (module 0 a) abstract) Secret (struct (k u32)))
               (fun (in (module 0 b) unsafe) make Secret (u32) (entry ((%x u32)) (unsafe (= %s (cast %x Secret))) (ret %s)))
               (fun (in (module 0 b) unsafe) open u32 (Secret) (entry ((%s Secret)) (unsafe (= %x (cast %s u32))) (ret %x)))""",
            # Sizes are public: of a hidden type, of a type holding one, of a type parameter.
            """(type (in (module 0 a) abstract) Secret (struct (k u32)))
               (fun (in (module 0 b)) h usize () (entry () (= %n (sizeof Secret)) (ret %n)))
               (fun (in (module 0 b)) i usize () (entry () (= %n (sizeof (tuple u8 Secret))) (ret %n)))
               (fun (in (module 0 b)) g (forall (T) () usize () (entry () (= %n (sizeof T)) (ret %n))))""",
            # Two sibling fields lent together, beside a whole root.
            """(type T3 (struct (a u32) (b u32) (c u32)))
               (fun three u32 ((&mut u32) (&mut u32) (&mut T3)) (entry ((&a u32) (&b u32) (&t T3)) (= %r (const u32 0)) (ret %r)))
               (fun f u32 ((&mut T3) (&mut T3)) (entry ((&s T3) (&t T3)) (= %r (call three &s.a &s.c &t)) (ret %r)))""",
            # An edge newly assuming the leaves of one struct/tuple tree empty.
            """(type S (struct (a u32) (b u32) (c (tuple u32 u32))))
               (fun f u32 ((&mut S)) (entry ((&s S)) (jmp out))
                 (out () (empty &s.a) (empty &s.c.0)
                   (= %x (const u32 0)) (= %u (store &s.a %x)) (= %y (const u32 0)) (= %v (store &s.c.0 %y))
                   (= %r (const u32 1)) (ret %r)))""",
            # A package beside a free brand of the same spelling, as a pack's own binders are written:
            # opening it gives the hidden brand a new name and leaves the function's $p0 itself.
            """(fun f (forall ($p0 $q) () u32 ((brand $p0) (brand $q))
                 (entry ((%a (brand $p0)) (%b (brand $q)))
                   (= %v (construct (tuple (brand $q) (brand $p0)) %b %a))
                   (= %k (pack (exists ($p0#) (tuple (brand $p0#) (brand $p0))) ($q) %v))
                   (= %o (open %k ($t)))
                   (= (%x %y) (destruct %o (tuple (brand $t) (brand $p0))))
                   (= %r (const u32 0)) (ret %r))))""",
            # A generic read is checked at its type parameter, not at what instantiates it: that a read
            # through a pointer never produces Never, here at `rd[(u32, !)]`, which is `Sized`, is the
            # unsafe read's obligation (lib/std/CONTRACTS.md, section 2.3), which nothing checks.
            """(type L! (struct (a u32)))
               (fun (unsafe) rd (forall (T) ((Sized T)) T ((ptr T)) (entry ((%p (ptr T))) (unsafe (= %v (ptr_load %p))) (ret %v))))
               (fun (unsafe) h u32 (L! (ptr (tuple u32 !))) (entry ((%l L!) (%p (ptr (tuple u32 !))))
                 (unsafe (= %n (call (rd (tuple u32 !)) %p))) (= (%a %b) (destruct %n (tuple u32 !))) (= %c (copy %b)) (unreachable)))""",
            # A pointer read out of memory is a value; what it points at is not.
            """(type S (struct (n !)))
               (fun (unsafe) h (ptr S) ((ptr (ptr S))) (entry ((%p (ptr (ptr S)))) (unsafe (= %q (ptr_load %p))) (ret %q)))""",
            # A foreign function that does not return, one that hands back an `unsafe fn` value (calling
            # it needs `unsafe`), parameters, which the result rule does not reach, and a callback whose
            # result is unit, C's `void`.
            """(extern fun stop ! ())
               (extern fun callback (tuple (fn (unsafe) ((ptr u8)) (ptr u8)) u64) ())
               (extern fun take u32 ((ptr (brand $static)) (non_null u8)))
               (extern fun on u32 ((fn (unsafe) ((ptr u8) u64) (tuple))))""",
            # The walk of a value follows its by-value layout: not what a function value takes and
            # returns, and not a named type's arguments but through its fields, so a type that holds
            # itself behind a function or a pointer wrapper ends it.
            """(type A (struct (callback (fn (unsafe) (A) A)) (n u64)))
               (type Ref (forall (T) () (struct (ptr (ptr T)))))
               (type Node (forall (T) () (struct (value T) (next (Ref (Node T))))))
               (extern fun make A ())
               (fun (unsafe) read A ((ptr A)) (entry ((%p (ptr A))) (unsafe (= %a (ptr_load %p))) (ret %a)))
               (fun (unsafe) cast (Node u64) ((tuple u64 (ptr u8))) (entry ((%t (tuple u64 (ptr u8))))
                 (unsafe (= %n (cast %t (Node u64)))) (ret %n)))""",
            # A foreach body names the caller's type parameter beside its own binder.
            """(fun m (forall (X Y) () (tuple X Y) (X Y)
                 (entry ((%x X) (%y Y)) (= %t (construct (tuple X Y) %x %y)) (ret %t))))
               (fun f (forall (F) ((Copy F)) F (F)
                 (entry ((%c F))
                   (= %z (const u64 0)) (= %s (construct (tuple u64) %z))
                   (= %r (foreach (foreach (G (tuple u64)) (tuple G F)) %s (m F) %c))
                   (= %row (destruct %r (foreach (G (tuple u64)) (tuple G F))))
                   (= (%a %b) (destruct %row (tuple u64 F))) (ret %b))))""",
            # A foreach type in every type position: a component, a pointee, a package body, a foreach's
            # source and body, a type argument, a premise's included, and a stack slot. `sizeof` of a
            # foreach type needs its source exposed, which a foreach type never is, but a type holding one
            # has a size like any other.
            """(type W (foreach (F (tuple u32)) F))
               (type P (struct (w W) (v (foreach (F (tuple u8 u16)) (ptr F)))))
               (fun id (forall (T) () T (T) (entry ((%x T)) (ret %x))))
               (fun f usize (P) (entry ((%p P))
                 (= %a (sizeof (tuple (foreach (G (foreach (F (tuple u32)) F)) G))))
                 (= %b (sizeof (foreach (G (tuple u32)) (foreach (F (tuple G)) F))))
                 (= %c (sizeof (tuple (foreach (F (tuple u32)) F) u8)))
                 (= %d (sizeof (ptr (foreach (F (tuple u32)) F))))
                 (= %e (sizeof (exists ($k) (foreach (F (tuple (brand $k))) F))))
                 (= %q (call (id P) %p))
                 (ret %a)))
               (fun g (forall (T) ((Exposed (foreach (F T) F))) u32 () (entry () (= %r (const u32 0)) (ret %r))))
               (fun (unsafe) h u32 () (entry ()
                 (unsafe (= %p (alloca (foreach (F (tuple u32)) F)))) (= %r (const u32 0)) (ret %r)))""",
            # Through a pointer to a sum the pointer pattern has the rows of the sum, each payload; under
            # the value pattern the pointer is a leaf. Neither source is exposed, so the types are sized
            # where something holds them.
            """(type Opt (enum (none (tuple)) (some u8)))
               (type O (struct (o Opt)))
               (type W (enum (only O)))
               (fun g usize () (entry ()
                 (= %a (sizeof (tuple (foreach ((ptr F) (ptr Opt)) F))))
                 (= %b (sizeof (tuple (foreach ((ptr F) (ptr W)) (ptr F)))))
                 (= %c (sizeof (tuple (foreach (F (ptr W)) F))))
                 (ret %a)))""",
            # `sizeof` of a foreach type over a parameter under `Exposed` of the source.
            """(fun g (forall (T) ((Exposed T)) usize () (entry () (= %n (sizeof (foreach (F T) u8))) (ret %n))))""",
            # A foreach type as a declaration's body, a function's parameter and result, and a parameter
            # of a function type.
            """(type W (foreach (F (tuple u32 u8)) (tuple F)))
               (fun keep W (W (fn ((foreach (F (tuple u8)) F)) W))
                 (entry ((%w W) (%g (fn ((foreach (F (tuple u8)) F)) W))) (ret %w)))""",
            # `Sized` of a concrete type of non-zero size, a zero-size field included, of a type
            # parameter and a tuple of them under the caller's own premise for exactly it, and of a struct
            # with a field of bytes whatever its parameter is.
            """(type P (struct (a (tuple)) (b u8)))
               (type Q (forall (T) () (struct (a u32) (b T))))
               (fun need (forall (T) ((Sized T)) u32 () (entry () (= %r (const u32 0)) (ret %r))))
               (fun f u32 () (entry () (= %a (call (need P))) (= %b (call (need (ptr (tuple))))) (ret %a)))
               (fun g (forall (U) ((Sized U)) u32 () (entry () (= %r (call (need U))) (ret %r))))
               (fun h (forall (U V) ((Sized (tuple U V))) u32 () (entry () (= %r (call (need (tuple U V)))) (ret %r))))
               (fun q (forall (U) () u32 () (entry () (= %r (call (need (Q U)))) (ret %r))))""",
            # A raw load, store and alloca at a type parameter under `Sized`, at a tuple of parameters under
            # `Sized` of exactly it, and at an open struct with a field of bytes, called at `u32`.
            """(type Q (forall (T) () (struct (a u32) (b T))))
               (fun (unsafe) get (forall (T) ((Copy T) (Sized T)) T ((ptr T))
                 (entry ((%p (ptr T))) (unsafe (= %v (ptr_load %p))) (ret %v))))
               (fun (unsafe) put (forall (T) ((Sized T)) (tuple) ((ptr T) T)
                 (entry ((%p (ptr T)) (%v T)) (unsafe (= %u (ptr_store_volatile %p %v))) (ret %u))))
               (fun (unsafe) pair (forall (T U) ((Copy T) (Copy U) (Sized (tuple T U))) (ptr (tuple T U)) ()
                 (entry () (unsafe (= %p (alloca (tuple T U)))) (ret %p))))
               (fun (unsafe) open (forall (T) ((Copy T)) (Q T) ((ptr (Q T)))
                 (entry ((%p (ptr (Q T)))) (unsafe (= %v (ptr_load %p))) (ret %v))))
               (fun (unsafe) f u32 ((ptr u32)) (entry ((%p (ptr u32))) (unsafe (= %v (call (get u32) %p))) (ret %v)))""",
            # Pointer projection at the pointer's own type.
            """(type S (struct (a u32)))
               (fun h u32 ((ptr S)) (entry ((%p (ptr S)))
                 (= %a (destruct %p (ptr S))) (= %r (const u32 0)) (ret %r)))""",
        ):
            with self.subTest(source=source.split("\n")[0]):
                check_program(parse_program(source))

    def test_written_kurs_keeps_a_trait_and_its_instance_unsafe(self):
        program = parse_program("""(trait (unsafe) K (T) (keep T (T)))
            (instance (unsafe) K (u32) (method keep u32 (u32) (entry ((%x u32)) (ret %x))))
            (trait L (T) (keep T (T)))""")
        again = parse_program(write_program(program))
        self.assertEqual((again.traits["K"].unsafe, again.instances["K"][0].unsafe, again.traits["L"].unsafe),
                         (True, True, False))
        self.assertEqual(again.instances["K"][0].methods[0].unsafe, False)
        check_program(again)


# One instruction of each unsafe operation, in a safe function with `%p: (ptr u32)` and `%x, %y: u32`.
UNSAFE_INSTRUCTIONS = {
    "cast": "(= %v (cast %p (ptr i32)))",
    "alloca": "(= %v (alloca u32))",
    "static_brand": "(= %v (static_brand))",
    "ptr_load": "(= %v (ptr_load %p))",
    "ptr_store": "(= %v (ptr_store %p %x))",
    "ptr_load_volatile": "(= %v (ptr_load_volatile %p))",
    "ptr_store_volatile": "(= %v (ptr_store_volatile %p %x))",
    "ptr_offset": "(= %v (ptr_offset %p %n))",
    "ptr_atomic_load": "(= %v (ptr_atomic_load acquire %p))",
    "ptr_atomic_store": "(= %v (ptr_atomic_store release %p %x))",
    "ptr_atomic_swap": "(= %v (ptr_atomic_swap seq_cst %p %x))",
    "ptr_atomic_compare_exchange": "(= %v (ptr_atomic_compare_exchange seq_cst/seq_cst %p %x %y))",
    "ptr_atomic_fetch_add": "(= %v (ptr_atomic_fetch_add seq_cst %p %x))",
    "ptr_atomic_fetch_sub": "(= %v (ptr_atomic_fetch_sub seq_cst %p %x))",
    "ptr_atomic_fetch_and": "(= %v (ptr_atomic_fetch_and seq_cst %p %x))",
    "ptr_atomic_fetch_or": "(= %v (ptr_atomic_fetch_or seq_cst %p %x))",
    "ptr_atomic_fetch_xor": "(= %v (ptr_atomic_fetch_xor seq_cst %p %x))",
    "fence": "(= %v (fence seq_cst))",
}


class UnsafeOperationTests(unittest.TestCase):
    """Each operation of `UNSAFE_OPS` needs the `(unsafe ...)` marker, in an unsafe function too, and only those do."""

    def program(self, instr: str) -> str:
        return (f"(fun f u32 ((ptr u32) u32 u32 usize) (entry ((%p (ptr u32)) (%x u32) (%y u32) (%n usize)) {instr} "
                "(= %r (const u32 0)) (ret %r)))")

    def test_every_unsafe_operation_is_covered(self):
        from kursal.core import UNSAFE_OPS
        self.assertEqual(set(UNSAFE_INSTRUCTIONS), {op.text for op in UNSAFE_OPS})

    def test_a_missing_marker_is_rejected(self):
        for op, instr in UNSAFE_INSTRUCTIONS.items():
            with self.subTest(op=op):
                check_program(parse_program(self.program(f"(unsafe {instr})")))
                with self.assertRaisesRegex(KursError, "unsafe_authorization"):
                    check_program(parse_program(self.program(instr)))

    def test_an_unsafe_function_needs_the_marker_too(self):
        for op, instr in UNSAFE_INSTRUCTIONS.items():
            with self.subTest(op=op), self.assertRaisesRegex(KursError, "unsafe_authorization"):
                check_program(parse_program(self.program(instr).replace("(fun f", "(fun (unsafe) f", 1)))

    def test_safe_operations_need_no_marker(self):
        for instr in ("(= %v (int_cast %x u64))", "(= %v (float_cast %x f64))", "(= %v (sizeof u32))", "(= %v (fresh))"):
            with self.subTest(instr=instr):
                check_program(parse_program(self.program(instr)))


class EntryTests(unittest.TestCase):
    """The function C's `main` enters is a safe, non-generic `fn() -> i32` or `fn(usize, *(*u8)) -> i32`, without
    premises: a source entry is wrapped in one (`entry.entry_wrapper`), so no library type is known here."""

    def emit(self, source):
        from kursal.cgen import emit_c
        program = parse_program(source)
        return emit_c(program, check_program(program), "main")

    def test_the_two_entry_signatures(self):
        self.assertIn("int main(void)", self.emit("(fun main i32 () (entry () (= %r (const i32 0)) (ret %r)))"))
        self.assertIn("int main(int argc, char **argv)", self.emit(
            "(fun main i32 (usize (ptr (ptr u8))) (entry ((%c usize) (%v (ptr (ptr u8)))) (= %r (const i32 0)) (ret %r)))"))

    def test_a_main_with_a_runtime_ends_through_its_exit(self):
        # Returning from C's `main` would run `exit` beside a thread in `std::process::exit`; with libc's
        # runtime, `main` ends through `kur_libc_process_exit`, which lets one `exit` run, and without a
        # runtime it returns.
        from kursal.cgen import emit_c
        program = parse_program("(fun main i32 () (entry () (= %r (const i32 3)) (ret %r)))")
        hosted = emit_c(program, check_program(program), "main", {"exit": "kur_libc_process_exit"})
        self.assertIn("kur_libc_process_exit((int32_t)", hosted)
        self.assertNotIn("return (int)", hosted)
        self.assertIn("return (int)", self.emit("(fun main i32 () (entry () (= %r (const i32 3)) (ret %r)))"))

    def test_main_calls_the_hooks_its_runtime_names_and_no_others(self):
        from kursal.cgen import emit_c
        source = "(fun main i32 () (entry () (= %r (const i32 3)) (ret %r)))"
        program = parse_program(source)
        c = emit_c(program, check_program(program), "main", {"start": "go", "trap": "caught"})
        self.assertIn("int main(void) { go(); return (int)", c)
        self.assertIn("#define KUR_TRAP() caught(__func__)", c)
        # Without a runtime, as for a freestanding target, a trap is the trap instruction alone.
        self.assertIn("#define KUR_TRAP() __builtin_trap()", self.emit(source))
        # A runtime's hook is no foreign symbol of the program's own.
        program = parse_program('(extern fun go (tuple) ())\n' + source)
        with self.assertRaisesRegex(KursError, "foreign symbol go conflicts"):
            emit_c(program, check_program(program), "main", {"start": "go"})

    def test_other_entries_are_rejected(self):
        for source in (
            "(fun main u32 () (entry () (= %r (const u32 0)) (ret %r)))",
            "(fun (unsafe) main i32 () (entry () (= %r (const i32 0)) (ret %r)))",
            "(fun main (forall (T) () i32 () (entry () (= %r (const i32 0)) (ret %r))))",
            "(fun main i32 (i32) (entry ((%n i32)) (ret %n)))",
            "(fun main i32 (i32 (ptr (ptr u8))) (entry ((%n i32) (%v (ptr (ptr u8)))) (ret %n)))",
            "(fun main i32 ((ptr (ptr u8)) usize) (entry ((%v (ptr (ptr u8))) (%n usize)) (= %r (const i32 0)) (ret %r)))",
            "(type A (struct (count usize) (argv (ptr (ptr u8))))) (fun main i32 (A) (entry ((%a A)) (= %r (const i32 0)) (ret %r)))",
            # `std::process::Args`, which C's `main` never makes: the wrapper makes it.
            "(type Args (struct (argv (ptr (ptr u8))) (count usize))) (fun main i32 (Args) (entry ((%a Args)) (= %r (const i32 0)) (ret %r)))",
            "(trait P (T)) (instance P (u32)) (fun main (forall () ((P u32)) i32 () (entry () (= %r (const i32 0)) (ret %r))))",
        ):
            with self.subTest(source=source), self.assertRaisesRegex(KursError, "the entry main must be"):
                self.emit(source)


if __name__ == "__main__":
    unittest.main()
