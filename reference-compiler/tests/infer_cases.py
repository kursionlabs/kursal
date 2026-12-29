"""Cases for the self-hosted compiler's inference (tests/test_compiler.py): programs inference accepts,
and programs it rejects with a fragment of the expected message.

A case is a source, inferred as the one module of a package `p` (or, when it names `std::`, as a single
file depending on the standard library), or a dict of files, of which the package in `a/` is inferred.
Most were collected from the programs the reference compiler's own tests infer."""

from kursal.resolve import LIB


def manifest(name: str, deps: tuple[str, ...] = ()) -> str:
    """`core` is the library's; any other dependency is a sibling directory."""
    return f'[package]\nname="{name}"\nsource_root="."\n' + "".join(
        f'[dependencies.{d}]\npath="{LIB / "core" if d == "core" else "../" + d}"\n' for d in deps)


SHOW = "trait Show { fn show(x: Self) -> u32; }\ninstance Show[u32] { fn show(x: u32) -> u32 { x } }\n"
OTHER = "trait Other { fn show(x: Self) -> u32; }\ninstance Other[u32] { fn show(x: u32) -> u32 { 0u32 } }\n"
BRAND_VALUE = "forall T, 'b. fn g(w: core::cap::Brand['b], t: T) -> T { t }\n"
NEXT = ("trait Next { fn step(x: Self) -> u32; }\ninstance Next[u32] { fn step(x: u32) -> u32 { x } }\n"
        "forall I where Next[I]. exposed impl I { fn twice(self) -> u32 { 0u32 } }\n")


def methods(source: str, **modules: str) -> dict[str, str]:
    """A package `a` whose lib.kur is `source`, with more modules."""
    return {"a/kur.toml": manifest("a"), "a/lib.kur": source, **{f"a/{m}.kur": text for m, text in modules.items()}}


def chained(source: str) -> dict[str, str]:
    """`a` depends on `b`, which re-exports `c`, the module declaring the blanket impl, as `next`."""
    return {"a/kur.toml": manifest("a", ("b",)), "a/lib.kur": source,
            "b/kur.toml": manifest("b", ("c",)), "b/lib.kur": "use c::Next;\nexport Next;\nuse c as next;\nexport next;\n",
            "c/kur.toml": manifest("c"), "c/lib.kur": NEXT + "export Next;\n"}


# `b` declares the trait and calls a method that only `c`, which depends on `b`, declares.
UNSEEN_IMPL = {"a/kur.toml": manifest("a", ("b", "c")), "a/lib.kur": "",
               "b/kur.toml": manifest("b"),
               "b/lib.kur": "trait Next { fn step(x: Self) -> u32; }\nexport Next;\n"
                            "instance Next[u32] { fn step(x: u32) -> u32 { x } }\nfn f(x: u32) -> u32 { x.twice() }\n",
               "c/kur.toml": manifest("c", ("b",)),
               "c/lib.kur": "use b::Next;\nforall I where Next[I]. exposed impl I { fn twice(self) -> u32 { 0u32 } }\n"}


# Method lookup sees the traits visible in the calling module, and the blanket impls of the modules it
# imports or globs.
VISIBILITY = (
    methods("use package::m::Show;\nfn f(x: u32) -> u32 { x.show() }\n", m=SHOW),
    methods("use package::m::*;\nfn f(x: u32) -> u32 { x.show() }\n", m=SHOW),
    methods("use package::m::Show;\nfn f(x: u32) -> u32 { x.show() }\n", m=SHOW, n=OTHER),
    methods("fn f(x: u32) -> u32 { package::m::Show::show(x) }\n", m=SHOW),
    methods("use package::m;\nfn f(x: u32) -> u32 { x.twice() }\n", m=NEXT),
    methods("use package::m::*;\nfn f(x: u32) -> u32 { x.twice() }\n", m=NEXT),
    chained("use b::next;\nfn f(x: u32) -> u32 { x.twice() }\n"),
    # The traits bounding a blanket impl need not be visible where its module is imported.
    methods("use package::shapes::Square;\nuse package::shapes;\nfn f(s: Square) -> u32 { s.area() }\n",
            shapes=("exposed struct Square { side: u32 }\ntrait Sided { fn side(self: Self) -> u32; }\n"
                      "instance Sided[Square] { fn side(self: Square) -> u32 { self.side } }\n"
                      "forall S where Sided[S].\nexposed impl S { fn area(self) -> u32 { let n = Sided[S]::side(self); n * n } }\n")),
    # A type parameter's methods are its bounds' first, as `T::show(x)` finds them: another visible trait
    # with the name does not make the call ambiguous, and the bound's trait needs no import.
    methods("use package::m::Show;\nuse package::n::Other;\nforall T where Show[T]. fn f(x: T) -> u32 { x.show() }\n",
            m=SHOW, n=OTHER),
    methods("forall T where package::m::Show[T]. fn f(x: T) -> u32 { x.show() }\n", m=SHOW),
)

VISIBILITY_ERRORS = (
    (methods("use package::m;\nfn f(x: u32) -> u32 { x.show() }\n", m=SHOW), "u32 has no method show"),
    (methods("use package::m::Show;\nuse package::n::Other;\nfn f(x: u32) -> u32 { x.show() }\n", m=SHOW, n=OTHER),
     "u32 has several methods named show"),
    (methods("fn f(x: u32) -> u32 { x.twice() }\n", m=NEXT), "u32 has no method twice"),
    # Importing the bounding trait alone, directly or through a re-export, does not bring the methods.
    (methods("use package::m::Next;\nfn f(x: u32) -> u32 { x.twice() }\n", m=NEXT),
     "u32 has no method twice; it is a method of a blanket impl in a::m: import that module"),
    (chained("use b::Next;\nfn f(x: u32) -> u32 { x.twice() }\n"),
     "u32 has no method twice; it is a method of a blanket impl in c: import that module"),
    (UNSEEN_IMPL, "u32 has no method twice"),
)

# What a case that writes an f-string through a domain's context imports: its first three lines.
CONTEXT = "use std::arena::Domain!;\nuse std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nuse std::str::Str;\n"

INFERENCES = (
    # A closure's environment is the tuple of its captures in the order they first occur in its body.
    'fn ap(f: closure[(u8, u32)](u32) -> u32) -> u32 { f(1u32) }\nfn g() -> u32 { let a = 1u8; let b = 2u32; ap(|x| (a as u32) + b + x) }\n',
    # A blanket impl's methods are found where its module is imported, under any name, or globbed.
    'use std::fmt::Write;\nuse std::fmt::writers;\nuse std::buffer::Buffer!;\nfn f() -> Buffer! { Buffer!::new().put("x") }\n',
    'use std::fmt::writers::*;\nuse std::buffer::Buffer!;\nfn f() -> Buffer! { Buffer!::new().put("x") }\n',
    # A visible trait is a method candidate only where it may hold of the receiver, by heads alone: an
    # instance for its head, or a premise, whose argument's head is still open where the call is.
    "trait A { fn zz(x: Self) -> u32; }\ntrait B { fn zz(x: Self) -> u32; }\nstruct Pt { n: u32 }\nstruct Qt { n: u32 }\ninstance A[Pt] { fn zz(x: Pt) -> u32 { 1u32 } }\ninstance B[Qt] { fn zz(x: Qt) -> u32 { 2u32 } }\nfn f(p: Pt) -> u32 { p.zz() }\nfn g(q: Qt) -> u32 { q.zz() }\n",
    "trait A { fn zz(x: Self) -> u32; }\ntrait B { fn zz(x: Self) -> u32; }\nstruct Pt { n: u32 }\nstruct Qt { n: u32 }\ninstance A[Pt] { fn zz(x: Pt) -> u32 { 1u32 } }\ninstance B[Qt] { fn zz(x: Qt) -> u32 { 2u32 } }\nforall T. struct W { v: T }\nforall T where A[W[T]]. fn f(w: W[T]) -> u32 { w.zz() }\n",
    # Premises are one list once named ones are expanded and an impl's are joined to its methods': one
    # written twice counts once, so a call through it is not ambiguous.
    "forall Self -> R. trait A { fn zz(x: Self) -> R; }\nforall T, U where A[T -> U], A[T -> U]. fn f(x: T) -> U { x.zz() }\nforall T, U where A[T -> U], A[T -> U]. fn g(x: T) -> U { A[T -> U]::zz(x) }\n",
    "forall Self -> R. trait A { fn zz(x: Self) -> R; }\nforall T -> U. premise P = A[T -> U];\nforall T, U where P[T -> U], A[T -> U]. fn f(x: T) -> U { x.zz() }\n",
    # A constant's unsuffixed literal takes the other operand's type, on either side.
    "const C: bool = 1 < 2u8;\nconst D: bool = 1u8 < 2;\nconst E: bool = -1 < 2i8;\nconst F: u32 = 1 + 2;\n",
    # Divergence is a constraint on types, not on what is written: a value of type `!` fits any type,
    # though its type is known only later. A closure's body, a statement, an operand and an argument
    # whose method is found once a later argument fixes the receiver's type; a join of two that diverge;
    # a value fit to `!`, whose type becomes `!` before anything else is settled.
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn run(&f: closure(W) -> u32) -> u32 { 0u32 }\nfn g() -> u32 { run(&|w| w.die()) }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn run(&f: closure(!) -> u32) -> u32 { 0u32 }\nfn g() -> u32 { run(&|x| x) }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn f(w: W) -> u32 { w.die(); let _: W = w; }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn f(w: W) -> u32 { make() + w.die() }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn use_w(n: u32, w: W) -> u32 { n }\nfn f() -> u32 { let w = make(); use_w(w.die(), w) }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn f(w: W, c: bool) -> u32 { let r = if c { w.die() } else { die(w) }; r }\n"),
    ("struct W { n: u32 }\nfn die(w: W) -> ! { die(w) }\nimpl W { fn die(self) -> ! { die(self) } }\nforall T. fn make() -> T { make[T]() }\nforall T. fn id(x: T) -> T { x }\nfn f() -> u32 { let x = make(); let y = id(x); let _: ! = y; let _: u32 = x; 0u32 }\n"),
    # A bare label, a case's payload tuple, a `let exists` and a `foreach` wait for the type of what they
    # take apart.
    ("forall T. exposed enum Opt { Some(T), None }\n"
     "fn f() -> u32 { let x = Opt::None; let y = match x { Some(a, b) => a, None => 0u32 }; let _: Opt[(u32, u32)] = x; y }\n"),
    ("forall T. fn make() -> T { make[T]() }\n"
     "fn f() -> u32 { let p = make(); let exists 'a. w = p; let q: exists 'b. core::cap::Brand['b] = p; 0u32 }\n"),
    ("forall T. fn make() -> T { make[T]() }\n"
     "fn f() -> u32 { let p = make(); let w = foreach t of p { (t, 1u8) }; let q: (u32, u32) = p; 0u32 }\n"),
    # A module's own Option and Str change nothing that `?` and a string literal mean.
    ("forall T. enum Option { Some(T), None }\nforall 'k. struct Str { n: u32 }\n"
     'fn f(x: core::option::Option[u32]) -> core::option::Option[u32] { let s = "hi"; let y = x?; core::option::Option::Some.(y) }\n'),
    # An argument that diverges fits any parameter, as a `let`'s value does.
    'fn g(x: u32) -> u32 { x }\nfn f() -> u32 { g(return 1u32) }\nfn h() -> u32 { let x: u32 = return 2u32; x }\n',
    'fn f(x: i8) -> u32 { match x { -128i8..=-1i8 => 0u32, 0i8 => 1u32, _ => 2u32 } }\n',
    # An output follows from an instance's premises (the liberal coverage condition).
    "forall T -> O. trait Conv { fn conv(x: T) -> O; }\nforall T, O where Conv[T -> O]. instance Conv[(T,) -> O] { fn conv(x: (T,)) -> O { let (y,) = x; Conv[T -> O]::conv(y) } }\n"
    "instance Conv[u32 -> u8] { fn conv(x: u32) -> u8 { 8u8 } }\nfn f() -> u8 { Conv[(u32,) -> _]::conv((1u32,)) }\n",
    # A named premise stands for its premises, a nested one's too: a call through one of its traits, an
    # output determined through it, Copy from it, and a blanket impl bounded by one, called where its traits
    # are visible.
    "forall Self -> T. trait Clock { fn now(self: Self) -> T; }\nforall Self. trait Measure { fn ticks(self: Self) -> u32; }\n"
    "forall R -> T. premise Timed = Clock[R -> T], Measure[T];\nforall R -> T. premise Runtime = Timed[R -> T], Copy[R];\n"
    "instance Clock[u32 -> u8] { fn now(self: u32) -> u8 { 1u8 } }\ninstance Measure[u8] { fn ticks(self: u8) -> u32 { 2u32 } }\n"
    "forall R, T where Runtime[R -> T]. fn serve(r: R) -> u32 { r.now().ticks() + r.now().ticks() }\n"
    "forall R, T where Timed[R -> T]. impl R { fn total(self) -> u32 { self.now().ticks() } }\n"
    "fn g() -> u32 { serve(3u32) + 4u32.total() }\n",
    # Shared lends: any binding is lent `&`, a Copy place may be lent twice, and a match may lend `&`.
    "exposed struct C { n: u32 }\nimpl C { fn get(&self) -> u32 { self.n } }\n"
    "fn peek(&c: C) -> u32 { c.n }\nfn twice(&a: u32, &b: u32) -> u32 { a + b }\n"
    "exposed enum E { A(u32), B }\n"
    "fn f(c: C, e: E) -> u32 {\n"
    "    let d = C.{ n: 2u32 }; let k = 3u32;\n"
    "    let m = match &e { E::A(n) => n, E::B => 0u32 };\n"
    "    peek(&c) + peek(&d) + twice(&k, &k) + twice(&c.n, &d.n) + d.&get() + m\n}\n",
    # `out.writef_with(&cx, f"...")` reads each `{text}` through the context lent from a `var`'s place.
    CONTEXT + "forall 'k. fn f(@cx: Domain!['k], s: Str['k], n: u32) -> Buffer! { Buffer!::new().writef_with(&cx, f\"{s}: {n}\") }\n"
    "fn g() -> u32 { var exists 'k. cx = Domain!::new(std::process::hash_seed()); let s = Str::from_static(&cx, \"x\");\n"
    "    let b = Buffer!::new().writef_with(&cx, f\"[{s}]\").writef_with(&cx, f\"{s}{s}\"); b.dispose(); cx.dispose(); 0u32 }\n"
    "forall 'k. fn h(@p: (u32, Domain!['k]), n: u32, s: Str['k]) -> Buffer! { Buffer!::new().writef_with(&p.1, f\"{n} {s} {\"static\"}\") }\n",
    # A type alias stands for its body in a body's annotations, casts and type arguments too.
    "forall T. type Pair = (T, T);\nforall T. fn id(x: T) -> T { x }\n"
    "fn g(p: Pair[u32]) -> u64 { let q: Pair[u32] = p; let r = q.0 as u64; let n = core::mem::sizeof[Pair[u8]]();\n"
    "    let t = id[Pair[u8]]((1u8, 2u8)); let c = |x: Pair[u8]| -> Pair[u8] { x }; r + (n as u64) + (c(t).0 as u64) }\n",
    'use std::iter::{Iterate, range};\nuse std::option::{Option, Result};\nuse std::atomic::Ordering;\nuse std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nfn total(n: u32) -> u32 { var sum = 0u32; var it = range(0usize, 4usize); for i in @it { sum = sum + (i as u32); } sum }\nfn first(o: Option[u32]) -> Option[u32] { let v = o?; Option::Some.(v + 1) }\nfn both(r: Result[u32, bool]) -> Result[(u32, u32), bool] { let v = r?; Result::Ok.((v, v)) }\nfn text(n: u32) -> Buffer! { Buffer!::new().writef(f"n = {n}") }\nfn written(n: u32) -> Buffer! { Buffer!::new().put("n = ").writef(f"{n}") }\nfn atomics(p: *u32) -> u32 { std::atomic::fence(Ordering::SeqCst); let old = unsafe p.fetch_add(1u32, Ordering::Relaxed); let (v, ok) = unsafe p.compare_exchange(old, 2u32, Ordering::SeqCst, Ordering::Relaxed); unsafe p.store(v); std::ptr::store_volatile(p, 3u32); std::ptr::load_volatile(p) }\nfn tag(o: Option[u32]) -> u32 { var x = o; let t = std::mem::enum_variant(@x); let (y, u) = std::mem::enum_variant(x); t + u }\nfn mint() -> exists \'r. std::cap::Brand[\'r] { let exists \'a. w = std::cap::fresh(); pack \'a. w }\nfn use_mint() -> u32 { let exists \'b. w = mint(); let s = std::cap::static_brand(); var q: exists \'c. std::cap::Brand[\'c] = pack \'b. w; 0u32 }\n',
    'fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nexposed struct P { x: u32, y: u32, z: u8 }\nforall T. exposed struct Box { value: T }\nforall T. impl Box[T] { forall U. fn map(self, u: U) -> (T, U) { (self.value, u) } }\ntrait Size { fn size(x: Self) -> usize; }\ninstance Size[u32] { fn size(x: u32) -> usize { 4usize } }\nforall T where Size[T]. fn size_of(x: T) -> usize { T::size(x) }\nforall T. fn id(x: T) -> T { x }\nfn f(p: P, q: *u32) -> u32 {\n  const K: u32 = 3u32 * 2u32;\n  var { x, ..rest } = p; let r = P.{ x: x + K, ..rest };\n  let a: [u32; 4] = [x, ..]; let [a0, a1, a2, a3] = a;\n  let n = core::mem::sizeof[P]() + size_of(a0); let c = (n as u32) + (r.z as u32);\n  let slot = core::mem::alloca[u32](); unsafe *slot = c; let back = unsafe *slot;\n  let bias = 2u32; let h = id; let i = id[u32](apply(|y: u32| y + bias + back, 1u32));\n  let b = Box[u32]::map[bool](Box.{ value: i }, true);\n  let items = foreach item of (1u32, 2u32) { (item, bias) };\n  let m = match a0 { 0 => 1u32, 1..=3 => 2u32, _ => 3u32 };\n  var v = p; v.x = m; v.y = b.0; v.x + h(v.y)\n}\n',
    "forall T. exposed enum Opt { Some(T), None }\nfn f(n: u32) -> u32 { let o: Opt[u32] = Opt::None; var k = n; while k > 0u32 { k = k - 1u32; if k == 3u32 { return k; } } var q = Opt::Some.(k); let w = match @q { Opt::Some(v) => v, Opt::None => 0u32 }; let pk: exists 'x. Opt[u32] = pack 'static. q; w }\n",
    *VISIBILITY,
    "forall T. fn pass(x: exists 'a. (core::cap::Brand['a], T)) -> T {\n                let exists 'a. (witness, value) = x;\n                value\n            }\n            fn main() -> i32 {\n                let exists 'a. witness = core::cap::fresh();\n                pass(pack 'a. (witness, 7i32))\n            }",
    'exposed struct Token! { n: i32 }\n            forall T. fn pass(x: T, flag: bool) -> T {\n                let pair = (x, if flag { 1u32 } else { 2u32 });\n                let (value, count) = pair;\n                if count == 1u32 { value } else { value }\n            }\n            fn main() -> i32 {\n                let { n } = pass(Token!.{ n: 7i32 }, true);\n                n\n            }',
    'forall T. fn bad(x: T) -> () { var x = x; match @x { _ => () } } fn main() -> i32 { 7i32 }',
    # A receiver taken by value is lent once it is a var, as any parameter is.
    'exposed struct C { n: u32 }\nimpl C {\n    fn bump(@self) -> u32 { self.n = self.n + 1u32; self.n }\n'
    '    fn twice(self) -> u32 { var self = self; let a = self.@bump(); self.@bump() + a }\n}\n',
    'forall T where Copy[T]. fn bad(x: T) -> () { var x = x; match @x { _ => () } } fn main() -> i32 { 7i32 }',
    'fn bad(x: bool) -> f32 { unsafe ((x as u32) as f32) } fn main() -> i32 { 0i32 }',
    "fn bad(x: u32) -> exists 'a. core::cap::Brand['a] { unsafe (x as exists 'a. core::cap::Brand['a]) } fn main() -> i32 { 0i32 }",
    'fn main() -> i32 {\n            let x = ((return 7i32)) as *u32;\n            0i32\n        }',
    'fn bad(x: bool) -> u32 { x as u32 } fn main() -> i32 { 0i32 }',
    'fn bad(x: u32) -> *u32 { x as *u32 } fn main() -> i32 { 0i32 }',
    'fn bad(x: (u32,)) -> u32 { x as u32 } fn main() -> i32 { 0i32 }',
    'fn main() -> i32 {\n            let x = -1i8;\n            if (x as u32) == 4294967295u32 && (255u32 as i8) == -1i8 { 7i32 } else { 0i32 }\n        }',
    'fn main() -> i32 { let x = unsafe ((unsafe (0usize as *u32)) as f32); 0i32 }',
    'forall T, U. unsafe fn convert(x: T) -> U { unsafe (x as U) }\n                fn main() -> i32 { (unsafe convert[(u32, u32), (i32, i32)]((7u32, 9u32))).0 }\n            ',
    "fn main() -> i32 {\n                let f = || {\n                    let exists 'a. witness = core::cap::fresh();\n                    let size = core::mem::sizeof[(u32, core::cap::Brand['a])]();\n                    if size == core::mem::sizeof[(u32, core::cap::Brand['a])]() { 7i32 } else { 1i32 }\n                };\n                f()\n            }",
    'fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nfn main() -> i32 {\n            var n = 3u32;\n            (apply(|x: u32| n + x, { n = 10; 2 }) as i32)\n        }',
    "fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nforall 'a. fn use_brand(w: core::cap::Brand['a]) -> u32 {\n            apply(|n: u32| { let witness = w; n + 1u32 }, 4)\n        }\n        fn main() -> i32 {\n            let exists 'a. witness = core::cap::fresh();\n            (use_brand(witness) as i32)\n        }",
    'fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nexposed struct Token! { n: u32 }\n        fn main() -> i32 {\n            let token = Token!.{ n: 7u32 };\n        (apply(|x: u32| { let { n } = token; n + x }, 2) as i32) }',
    'fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nfn main() -> i32 {\n            let n = 3u32;\n            (apply(|x: u32| {\n                let inner = apply(|y: u32| n + x + y, 2);\n                let n = 100u32;\n                inner + n\n            }, 4) as i32)\n        }',
    "fn main() -> i32 {\n                let exists 'a. witness = core::cap::fresh();\n                let f = || core::mem::sizeof[(u32, core::cap::Brand['a])]();\n                (f() as i32)\n            }",
    'const A: u8 = (-1i32 as u8);\n            const B: i8 = (255u32 as i8);\n            const C: u64 = (-1i8 as u64);\n            fn main() -> i32 {\n                let a = -1i32; let b = 255u32; let c = -1i8;\n                if (a as u8) == A && (b as i8) == B && (c as u64) == C { 7i32 } else { 1i32 }\n            }',
    'const X: bool = (1u8 << 9) == 2u8;\n            const Y: bool = (-8i16 >> 1) == -4i16;\n            const Z: bool = (1u8 << 9) == (2u8 << 0);\n            fn main() -> i32 { if X && Y && Z { 7i32 } else { 1i32 } }\n            ',
    'use std::str::Str;\n            const GREETING: Str[\'static] = "hello";\n            fn main() -> i32 {\n                const LOCAL: Str[\'static] = "hi";\n                (GREETING.len() + LOCAL.len()) as i32\n            }',
    "forall T, 'k. exposed struct Tagged { witness: core::cap::Brand['k], value: T }\n                    fn main() -> i32 {\n                        let exists 'a. witness = core::cap::fresh();\n                        let tagged = Tagged[u32, 'a].{ witness, value: 7u32 };\n                        tagged.value as i32\n                    }",
    'forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 {\n                    let s = S.{ first: 3u32, second: 4u32 };\n                    let (a, b) = Pair.(s.first, s.second);\n                    match E::Item.(a, b) {\n                        E::Item(x, y) => (x + y) as i32, E::Empty => 0i32\n                    }\n                }',
    'forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 {\n                    let s = S[u32, u32].{ first: 3u32, second: 4u32 };\n                    let (a, b) = Pair[u32, u32].(s.first, s.second);\n                    match E[u32, u32]::Item.(a, b) {\n                        E::Item(x, y) => (x + y) as i32, E::Empty => 0i32\n                    }\n                }',
    'forall T -> U where Copy[U]. trait Get { fn get(x: T) -> U; }\n            instance Get[u32 -> i32] { fn get(x: u32) -> i32 { x as i32 } }\n            fn main() -> i32 { Get::get(7u32) }',
    'forall T where Copy[T]. trait Ready { fn read(x: T) -> i32; }\n                    instance Ready[i32] { fn read(x: i32) -> i32 { x } }\n                    forall T. exposed struct Box { value: T }\n                    forall T. impl Box[T] {\n                        forall U where Ready[T], Copy[T], Copy[U].\n                        fn read(self: Box[T], unused: U) -> i32 { Ready[T]::read(self.value) }\n                    }\n                    fn main() -> i32 { Box::read(Box.{ value: 7i32 }, ()) }',
    'exposed enum E! { A, B(u32) }\n            fn main() -> i32 {\n                let f = |x| core::mem::enum_variant(x);\n                var (value, tag) = f(E!::B.(6u32));\n                match value { E!::A => 0i32, E!::B(n) => (n + tag) as i32 }\n            }',
    'exposed enum E { A, B(u32) }\n            fn main() -> i32 {\n                var (value, tag) = core::mem::enum_variant(E::B.(6u32));\n                match value { E::A => 0i32, E::B(n) => (n + tag) as i32 }\n            }',
    'exposed enum E! { A }\n                fn main() -> i32 { core::mem::enum_variant(E!::A); 7i32 }',
    'exposed enum E! { A }\n                fn main() -> i32 {\n                    var value = E!::A;\n                    let moved = value;\n                    let tag = core::mem::enum_variant(@value);\n                    match moved { E!::A => tag as i32 }\n                }',
    "fn main() -> i32 {\n            var package = core::cap::fresh();\n            var n = 0u32;\n            while n < 3 {\n                let exists 'a. witness = package;\n                package = pack 'a. witness;\n                n = n + 1;\n            }\n            (n as i32)\n        }",
    "fn main() -> i32 {\n            let exists 'a. outer = core::cap::fresh();\n            let p: exists 'x. core::cap::Brand['x] = {\n                let exists 'c. inner = core::cap::fresh();\n                pack 'c. inner\n            };\n            let exists 'b. reopened = p;\n            let p: exists 'x. core::cap::Brand['x] = pack 'a. outer;\n            7i32\n        }",
    "\n        forall 'a. fn same(x: core::cap::Brand['a], y: core::cap::Brand['a]) -> u32 { 7u32 }\n        fn main() -> i32 {\n            let exists 'a. outer = core::cap::fresh();\n            let exists 'b. inner = core::cap::fresh();\n            ((same(outer, outer) + same(inner, inner)) as i32)\n        }",
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nforall T where Exposed[T]. fn need(x: T) -> T { x }\nforall T where Exposed[T]. fn forward(x: T) -> T { need[T](x) }',
    'fn main() -> i32 {\n            let bias = 2u32;\n            let mapped = foreach item of (3u32, 4u32) { (item, bias) };\n            let (a, b) = mapped;\n            let (x, y) = a;\n            let (z, w) = b;\n            (x + y + z + w) as i32\n        }',
    'fn main() -> i32 {\n            let mapped = foreach item of (3u32, 4u32) { (item, 1u32) };\n            let (a, b) = mapped;\n            let (x, y) = a;\n            let (z, w) = b;\n            (x + y + z + w) as i32\n        }',
    "forall 'a. exposed struct Tagged { witness: core::cap::Brand['a], value: i32 }\n            forall 'a. impl Tagged['a] { fn get(self: Tagged['a]) -> i32 { self.value } }\n            fn main() -> i32 {\n                let exists 'a. witness = core::cap::fresh();\n                let f = Tagged['a]::get;\n                f(Tagged.{ witness, value: 7i32 })\n            }",
    'forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nfn main() -> i32 { let f = Box[i32]::get; f(Box.{ value: 7i32 }) }',
    'forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nuse package::id as identity;\n            fn main() -> i32 {\n                let f = package::id[i32];\n                identity[i32](f(7i32))\n            }',
    'forall T. fn bad(x: T, y: T, flag: bool) -> T { if flag { x } else { y } } fn main() -> i32 { 7i32 }',
    'forall T. fn bad(x: T, y: T) -> T { var value = x; value = y; value } fn main() -> i32 { 7i32 }',
    'forall T. fn bad(x: T) -> () { let y = x; () } fn main() -> i32 { 7i32 }',
    'fn run(f: closure() -> ()) { f() }\nforall T. fn bad(x: T) -> () { run(|| { let y = x; () }) } fn main() -> i32 { 7i32 }',
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nfn f() -> u32 {\n  let a = 3u32; let b = 7u32;\n  let outer = apply(|x: u32| { let a = 10u32;\n    let inner = apply(|y: u32| b * 100 + a * 10 + x + y, 2); inner + b\n  }, a);\n  let mapped = foreach item of (1u32, 2u32) { (item, b, a, b) }; outer\n}\n',
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f() -> u32 { let x = id[u32](7); x }\n',
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nexposed tuple Pair(u32, bool);\nfn f(o: Opt[u32]) -> Pair { var p = o; let n = match @p { Opt::Some(v) => v, Opt::None => 0u32 }; Pair.(n, true) }\n',
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(c: Cur) -> u32 { var d = c; let a = d.@bump(1u32); let b = d.get(); a + b }\n',
    "\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nforall 'k. struct Tag! { b: core::cap::Brand['k] }\nfn mint() -> exists 'r. Tag!['r] { let exists 'a. w = core::cap::fresh(); pack 'a. Tag!.{ b: w } }\nfn f() -> u32 { var exists 'x. t = mint(); let { b } = t; 0u32 }\n",
    '\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(o: core::option::Option[(u32, bool)]) -> core::option::Option[u32] { let (n, b) = o?; core::option::Option::Some.(n) }\nfn g(r: core::option::Result[u32, u32]) -> core::option::Result[bool, u32] { let n = r?; core::option::Result::Ok.(n == 0) }\n',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { let { n } = t; n }\nfn f(t: Token!, c: bool) -> u32 {\n            if c { let n = take(t); } else { }; 0u32\n        } fn main() -> i32 { 0i32 }',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { let { n } = t; n }\nfn peek(@t: Token!) -> u32 { t.n }\n            fn main() -> i32 {\n                var t = Token!.{ n: 7u32 }; let n = take(t); (peek(@t) as i32)\n            }',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { let { n } = t; n }\nfn identity(t: Token!) -> Token! { t }\n            fn main() -> i32 { (take(identity(Token!.{ n: 7u32 })) as i32) }',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { let { n } = t; n }\nfn main() -> i32 {\n            var t = Token!.{ n: 7u32 }; t = Token!.{ n: 9u32 }; (take(t) as i32)\n        }',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { let { n } = t; n }\nfn f(t: Token!, c: bool) -> u32 {\n            while c { let n = take(t); }; 0u32\n        } fn main() -> i32 { 0i32 }',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn pair(a: Token!, b: Token!) -> u32 { take(a) + take(b) }\n            fn main() -> i32 { let t = Token!.{ n: 7u32 }; (pair(t, t) as i32) }\n            ',
    'exposed struct Token! { n: u32 }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn unused(t: Token!) -> u32 { 0u32 } fn main() -> i32 { 0i32 }',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn main() -> i32 {\n    var t = make(7u32);\n    t = make(\n        9u32\n    );\n    (take(t) as i32)\n}',
    'fn main() -> i32 { 7u32; (1u32, 2u32); 3i32 }',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn main() -> i32 { Token!.{ n: 7u32 }; 0i32 }',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn main() -> i32 { if true { make(7u32) } else { make(9u32) }; 0i32 }',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn combine(t: Token!, n: u32) -> u32 { take(t) + n }\n            fn f(c: bool) -> u32 { combine(make(7u32), if c { 2u32 } else { 3u32 }) }\n            fn main() -> i32 { ((f(true) + f(false)) as i32) }\n            ',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn pair() -> (Token!, u32) { (make(7u32), 3u32) }\n            fn main() -> i32 { (take(pair().0) as i32) }',
    'exposed struct Token! { n: u32 }\nfn make(n: u32) -> Token! { Token!.{ n } }\nfn take(t: Token!) -> u32 { var { n } = t; n }\nfn main() -> i32 {\n    let t = make(7u32);\n    0i32\n}',
    "forall 'a. exposed struct Tagged { witness: core::cap::Brand['a], n: u32 }\n            fn bump(@n: u32) -> () { n = n + 1u32; }\n            fn main() -> i32 {\n                var exists 'a. w = core::cap::fresh();\n                var tagged = Tagged.{ witness: w, n: 6u32 };\n                bump(@tagged.n);\n                tagged.n as i32\n            }",
    "forall 'a. fn touch(@x: core::cap::Brand['a]) -> u32 { 7u32 }\n            fn main() -> i32 { var exists 'a. w = core::cap::fresh(); touch(@w) as i32 }",
    "exposed struct H! { value: u32 }\n            forall 'a. exposed struct Tagged! { witness: core::cap::Brand['a], h: H! }\n            fn main() -> i32 {\n                var exists 'a. w = core::cap::fresh();\n                var tagged = Tagged!.{ witness: w, h: H!.{ value: 7u32 } };\n                let moved = tagged.h;\n                if true { let snapshot = tagged.witness; } else { () };\n                tagged.h = moved;\n                let { witness, h } = tagged;\n                let { value } = h;\n                value as i32\n            }",
    "forall 'a. trait Touch { fn touch(@x: core::cap::Brand['a]) -> u32; }\n            forall 'a. instance Touch['a] {\n                fn touch(@x: core::cap::Brand['a]) -> u32 { 7u32 }\n            }\n            fn main() -> i32 {\n                var exists 'a. w = core::cap::fresh();\n                Touch['a]::touch(@w) as i32\n            }",
    '\nexposed enum E { Pair(u32, u32), Single(u32), Unit }\nfn whole(e: E) -> u32 {\n    match e {\n        E::Pair(pair) => { let (a, b) = pair; a * 10 + b },\n        E::Single(x) => x,\n        E::Unit => 0,\n    }\n}\nfn change(@e: E) -> u32 {\n    match @e {\n        E::Pair(pair) => { let (a, b) = pair; pair = (a + 1, b + 2); a + b },\n        E::Single(x) => { x = x + 3; x },\n        E::Unit => 0,\n    }\n}\nfn split(@e: E) -> u32 {\n    match @e { E::Pair(a, _) => { a = a + 4; a }, E::Single(_) => 0, E::Unit => 0 }\n}\nfn first(e: E) -> u32 {\n    match e { E::Pair(a, _) => a, E::Single(_) => 0, E::Unit => 0 }\n}\nfn main() -> i32 {\n    var e = E::Pair.(2, 3);\n    let a = whole(e);\n    let b = change(@e);\n    let c = split(@e);\n    let d = whole(e);\n    let f = first(e);\n    var single = E::Single.(1);\n    var unit = E::Unit;\n    ((a + b + c + d + f + change(@single) + change(@unit) + whole(unit)) as i32)\n}\n',
    '\nfn bump(@x: u32) -> u32 { x = x + 1; x }\nfn combine(a: u32, b: u32) -> u32 { a * 10 + b }\nfn select(n: u32) -> fn(u32, u32) -> u32 {\n    if n == 1 { combine } else { combine }\n}\nfn main() -> i32 {\n    var n = 1u32;\n    let bumped = bump(@n);\n    let after = n;\n    let a = combine(10, if true { 3 } else { 4 });\n    let f = select(1);\n    let b = f(4, if true { 5 } else { 6 });\n    let c = combine(bump(@n), if true { n } else { 0 });\n    ((after * 10 + bumped + a + b + c) as i32)\n}\n',
    '\nfn collatz(n: u32) -> u32 {\n    var x = n;\n    var steps = 0u32;\n    while x != 1 {\n        if x % 2 == 0 { x = x / 2; } else { x = 3 * x + 1; }\n        steps = steps + 1;\n    }\n    steps\n}\nfn find(limit: u32) -> u32 {\n    var i = 2u32;\n    while i < limit {\n        if i * i > limit { return i; }\n        i = i + 1;\n    }\n    0\n}\nfn nested(n: u32) -> u32 {\n    var total = 0u32;\n    var i = 0u32;\n    while i < n {\n        var j = 0u32;\n        while j < i {\n            total = total + i * j;\n            j = j + 1;\n        }\n        i = i + 1;\n    }\n    total\n}\nfn main() -> i32 { (((collatz(27) % 100 + find(200) + nested(9)) % 251) as i32) }\n',
    '\nexposed struct Token! { count: u32, id: u32, tag: u32 }\nfn bump(t: Token!) -> Token! {\n    let { count, ..rest } = t;\n    Token!.{ count: count + 1, ..rest }\n}\nfn swap(p: (u32, u32)) -> (u32, u32) { var (a, b) = p; (b, a) }\nforall T. fn first(p: (T, u32)) -> T { var (a, b) = p; a }\nexposed struct Pt { x: u32, y: u32 }\nexposed struct Line { a: Pt, b: Pt }\nfn main() -> i32 {\n    let t = bump(bump(Token!.{ count: 1, id: 5, tag: 7 }));\n    let { count, id, tag } = t;\n    let (x, y) = swap((count, id));\n    let pair = ((1u32, 2u32), (3u32, 4u32));\n    let (l1, r1) = pair;\n    var (a, b) = l1;\n    let (c, d) = r1;\n    let l = Line.{ a: Pt.{ x: 1, y: 2 }, b: Pt.{ x: 30, y: 40 } };\n    let arr = [a, b, c, d];\n    var [p, q, r, s] = arr;\n    let w = l.b.y + l.a.x + first((9u32, 1u32));\n    ((x * 10 + y + tag + a + b + c + d + w + p + q + r + s) as i32)\n}\n',
    '\nforall Self. trait Scale { fn scale(self: Self, f: u32) -> Self; }\nexposed struct Cube { side: u32 }\ninstance Scale[Cube] {\n    fn scale(self: Cube, f: u32) -> Cube { let { side: s } = self; Cube.{ side: s * f } }\n}\ninstance Scale[u32] { fn scale(self: u32, f: u32) -> u32 { self * f } }\nforall T where Scale[T]. fn twice(x: T, f: u32) -> T { let once = x.scale(f); once.scale(f) }\nimpl Cube { fn volume(self) -> u32 { self.side * self.side * self.side } }\nforall A, B. trait Pairing { fn pair(a: A, b: B) -> u32; }\ninstance Pairing[u32, bool] { fn pair(a: u32, b: bool) -> u32 { if b { a } else { 0 } } }\nfn main() -> i32 {\n    var c = twice(Cube.{ side: 2 }, 3);\n    let v = c.volume();\n    let n = twice(5u32, 2);\n    var p = Pairing[u32, bool]::pair(7, true);\n    (((v + n + p) % 251) as i32)\n}\n',
    '\nexposed struct Box! { v: u32, n: u32 }\nexposed struct Pool! { free: u32, used: u32 }\nimpl Pool! {\n    fn take(@self) -> u32 {\n        let { free, used } = self;\n        self = Pool!.{ free: free - 1, used: used + 1 };\n        free\n    }\n    fn size(@self) -> u32 {\n        let { free, used } = self;\n        self = Pool!.{ free, used };\n        free + used\n    }\n}\nfn open(@b: Box!) -> u32 { let { v, n } = b; b = Box!.{ v: v + 1, n }; v + n }\nfn main() -> i32 {\n    var p = Pool!.{ free: 10, used: 0 };\n    var b = Box!.{ v: 4, n: 5 };\n    var i = 0u32;\n    var sum = 0u32;\n    while i < 4 {\n        sum = sum + p.@take() + open(@b);\n        i = i + 1;\n    }\n    let size = p.@size();\n    let { free, used } = p;\n    let { v, n } = b;\n    (((sum + size + free + used + v + n) % 251) as i32)\n}\n',
    '\nfn add3(a: u32, b: u32, c: u32) -> u32 { a * 100 + b * 10 + c }\nfn pick(x: u32) -> u32 { if x > 3 { 1 } else { 2 } }\nfn main() -> i32 {\n    let x = 5u32;\n    let y = 2u32;\n    let a = add3(pick(x), match y { 0 => 7, 1..=3 => 4, _ => 9 }, if x > 1 && y > 1 { 3 } else { 8 });\n    let t = (if x > 9 { 1u32 } else { 2u32 }, match y { 2 => 5u32, _ => 6u32 }, x);\n    let (p, q, r) = t;\n    (((a + p + q + r) % 251u32) as i32)\n}\n',
    '\nexposed struct Cur { n: u32 }\nexposed struct Tok! { id: u32 }\nforall Env where Copy[Env].\nfn twice(f: closure[Env](u32) -> u32, x: u32) -> u32 { f(f(x)) }\nforall Env.\nfn with_cur(@c: Cur, f: closure[Env](@_: Cur) -> u32) -> u32 { f(@c) }\nforall Env.\nfn once(f: closure[Env](u32) -> u32, x: u32) -> u32 { f(x) }\nfn adder(base: u32) -> u32 {\n    once(|x: u32| x + base, 5u32)\n}\nfn main() -> i32 {\n    let k = 10u32;\n    let a = twice(|x| x * 2 + k, 3);\n    var c = Cur.{ n: 7 };\n    let b = with_cur(@c, |@cur| -> u32 { cur.n = cur.n + 1; cur.n * 2 });\n    let t = Tok!.{ id: 4 };\n    let d = once(|x: u32| -> u32 { let { id } = t; id + x }, 3);\n    let { n } = c;\n    (((a + b + d + adder(1) + n) % 251) as i32)\n}\n',
    '\nforall T. exposed struct W { v: T }\nforall T. fn wrap(x: T) -> W[T] { W.{ v: x } }\nexposed struct S { a: u32, b: u32 }\nfn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n    let parts = foreach f of s { wrap(f) };\n    let { a: x, b: y } = parts;\n    let { v: p } = x;\n    let { v: q } = y;\n    ((p * 10 + q) as i32)\n}\n',
    '\nfn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nfn main() -> i32 {\n    let a = 3u32;\n    let b = 7u32;\n    let outer = apply(|x: u32| {\n        let a = 10u32;\n        let inner = apply(|y: u32| b * 100 + a * 10 + x + y, 2);\n        inner + b\n    }, a);\n    let mapped = foreach item of (1u32, 2u32) { (item, b, a, b) };\n    let (left, right) = mapped;\n    let (p, q, r, s) = left;\n    (((outer + p + q + r + s) % 251u32) as i32)\n}\n',
    '\nextern "C" fn malloc(size: u64) -> *u8;\nextern "C" fn free(p: *u8) -> ();\nexposed struct Pair { a: u32, b: u32 }\nfn main() -> i32 {\n    let raw = unsafe malloc(8u64);\n    let p = unsafe (raw as *Pair);\n    unsafe *p = Pair.{ a: 20, b: 22 };\n    let v = unsafe *p;\n    let { a, b } = v;\n    let w = unsafe free(raw);\n    ((a + b) as i32)\n}\n',
    '\nforall Self. trait Step { fn step(@x: Self) -> u32; }\ninstance Step[u32] { fn step(@x: u32) -> u32 { x + 1 } }\nfn main() -> i32 { 0 }\n',
    'exposed enum E { A, B }\nfn main() -> i32 { match E::A { E::A => 1i32 } }',
    'exposed enum E { A, B }\nfn main() -> i32 { match E::A { E::A | E::A => 1i32, E::B => 3i32 } }',
    'fn main() -> i32 { match 0u8 { 0 => 1i32 } }',
    'fn main() -> i32 { match 0u8 { 256 => 1i32, _ => 2i32 } }',
    'fn classify(n: i8) -> i32 {\n                match n { -4..=-1 => 2i32, 0 | 1 => 3i32, _ => 5i32 }\n            }\n            fn main() -> i32 { classify(-2i8) + classify(1i8) + classify(9i8) }\n            ',
    'exposed struct Token! { n: u32 }\n            exposed enum E! { A(Token!), B }\n            fn main() -> i32 {\n                var e = E!::A.(Token!.{ n: 7u32 });\n                let n = match @e { _ => 3u32 };\n                let m = match e { E!::A(t) => { let { n } = t; n }, E!::B => 0u32 };\n                ((n + m) as i32)\n            }',
    'exposed struct Token! { n: u32 }\n                    exposed struct Pair! { n: u32, token: Token! }\n                    fn main() -> i32 { let (x, _) = (1u32, Token!.{ n: 7u32 }); 0i32 }',
    'exposed struct Token! { n: u32 }\n                    exposed enum E! { A(Token!), B }\n                    fn main() -> i32 { match E!::A.(Token!.{ n: 7u32 }) { E!::A => 0i32, E!::B => 1i32 } }',
    'exposed struct Token! { n: u32 }\n                    exposed enum E! { A(Token!), B }\n                    fn main() -> i32 { match E!::A.(Token!.{ n: 7u32 }) { _ => 0i32 } }',
    'exposed struct Token! { n: u32 }\n            exposed enum E! { A(Token!), B(Token!) }\n            fn take(e: E!) -> u32 {\n                match e {\n                    E!::A(t) => { var { n } = t; n },\n                    E!::B(t) => { var { n } = t; n + 1 }\n                }\n            }\n            fn main() -> i32 {\n                ((take(E!::A.(Token!.{ n: 7u32 })) + take(E!::B.(Token!.{ n: 9u32 }))) as i32)\n            }',
    'exposed struct Token! { n: u32 }\n            exposed enum E! { A(Token!, u32), B }\n            fn main() -> i32 {\n                match E!::A.(Token!.{ n: 7u32 }, 9u32) {\n                    E!::A(t, _) => { var { n } = t; (n as i32) },\n                    E!::B => 0i32\n                }\n            }',
    '\n            forall T. trait P {}\n            instance P[u32] {}\n            forall T where P[T]. exposed struct Box { value: T }\n            forall T where P[T]. fn id(x: Box[T]) -> Box[T] { x }\n            fn main() -> i32 { var x = id(Box.{ value: 7u32 }); x.value as i32 }\n        ',
    "\nforall 'a. exposed struct Token! { witness: core::cap::Brand['a] }\nfn branch(c: bool) -> u32 {\n    if c {\n        let exists 'a. witness = core::cap::fresh();\n        let token = Token!['a].{ witness: witness };\n        1u32\n    } else { 2u32 }\n}\n",
    '\nexposed struct Token! { n: u32 }\nfn bump(@t: Token!) -> u32 { t.n = t.n + 1u32; t.n }\nfn consume(t: Token!, n: u32) -> u32 { var { n: old } = t; old + n }\nfn use_token(t: Token!) -> u32 { var t = t; var n = bump(@t); consume(t, n) }',
    '\nfn bump(@x: u32) -> u32 { x = x + 1u32; x }\nfn combine(a: u32, b: u32) -> u32 { a + b }\nfn main() -> u32 { var n = 1u32; combine(bump(@n), n) }',
    '\nfn bump(@x: u32) -> u32 { x = x + 1u32; x }\nfn combine(a: u32, b: u32) -> u32 { a + b }\nexposed struct Pair { a: u32, b: u32 }\nfn bad(@p: Pair) -> u32 { combine(p.a, bump(@p.a)) }',
    'fn f() -> bool { ((return true)) == ((return false)) }\n            fn main() -> i32 { if f() { 7i32 } else { 1i32 } }',
    'fn same(a: *u32, b: *u32) -> bool { a == b }\n            fn main() -> i32 { 7i32 }',
    'const WRAP: u8 = 250 + 10;\n            const NEG: i8 = -128; const AGAIN: i8 = -NEG;\n            fn main() -> i32 {\n                let x = 250u8; let y = x + 10;\n                if WRAP == 4 && y == 4 && AGAIN == -128 { 7i32 } else { 1i32 }\n            }',
    'fn f() -> u8 {\n    256\n}\nfn main() -> i32 { 0i32 }',
    'fn f() -> f32 { 1000000000000000000000000000000000000000.0 } fn main() -> i32 { 0i32 }',
    'fn f() -> f64 { 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000.0 } fn main() -> i32 { 0i32 }',
    'fn f() -> i8 { -129 } fn main() -> i32 { 0i32 }',
    'fn f() -> u8 { -1 } fn main() -> i32 { 0i32 }',
    'forall T -> U. trait Convert { fn convert(x: T) -> U; }\n            instance Convert[u32 -> i32] { fn convert(x: u32) -> i32 { x as i32 } }\n            forall T, U where Convert[T -> U]. fn run(x: T) -> U { T::convert(x) }\n            fn main() -> i32 {\n                let a = Convert[u32]::convert(3u32);\n                let b = run(4u32);\n                a + b\n            }',
    'forall A, B. trait Pairing { fn sum(a: A, b: B) -> u32; }\n    instance Pairing[u32, u32] { fn sum(a: u32, b: u32) -> u32 { a + b } }\nfn main() -> i32 { Pairing[u32, _]::sum(3u32, 4u32) as i32 }',
    'forall A, B. trait Pairing { fn sum(a: A, b: B) -> u32; }\n    instance Pairing[u32, u32] { fn sum(a: u32, b: u32) -> u32 { a + b } }\nfn main() -> i32 { Pairing[_, u32]::sum(3u32, 4u32) as i32 }',
    "forall 'a. trait Read { fn read(x: core::cap::Brand['a]) -> i32; }\n            forall 'a. instance Read['a] { fn read(x: core::cap::Brand['a]) -> i32 { 7i32 } }\n            fn main() -> i32 {\n                let exists 'a. witness = core::cap::fresh();\n                Read['a]::read(witness)\n            }",
    "forall 'a. trait Read { fn read(x: core::cap::Brand['a]) -> i32; }\n            forall 'a. instance Read['a] { fn read(x: core::cap::Brand['a]) -> i32 { 7i32 } }\n            fn main() -> i32 {\n                let exists 'a. witness = core::cap::fresh();\n                Read[_]::read(witness)\n            }",
    'forall T where Copy[T]. fn twice(x: T) -> (T, T) { (x, x) }\n            fn main() -> i32 { let f = |x| twice(x); let (a, b) = f(3i32); a + b + 1i32 }',
    # A map's items are the components of the value it maps, at its own binder.
    '\nforall T. exposed struct W { v: T }\nforall T. fn wrap(x: T) -> W[T] { W.{ v: x } }\nexposed struct S { a: u32, b: u32 }\n'
    'fn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n    let t = foreach a: A of s { wrap(a) };\n'
    '    let u = foreach b of t { var c = b; c };\n    let v = foreach b: B of u { let d = b; d };\n    0i32\n}\n',
    # Sibling `foreach`es may write the same binder, and a type written in a body names its own.
    'exposed struct S { a: u32, b: u32 }\nfn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n'
    '    let t = foreach a: A of s { var c: A = a; c };\n    let u = foreach b: A of s { let d: A = b; d };\n'
    '    let { a: x, b: y } = u;\n    (x + y) as i32\n}\n',
    # A function value quantifies nothing: its brand is inferred from its call, here h's 'b.
    BRAND_VALUE + "forall 'b. fn h(w: core::cap::Brand['b]) -> fn(core::cap::Brand['b], u32) -> u32 {\n"
    "    let f = g;\n    let n = f(w, 1u32);\n    f\n}\n",
    # A function value keeps its parameters' modes: one lent shared (`&`) is called with `&x`.
    "fn rd(&t: u32) -> u32 { t }\nfn main() -> i32 {\n    let x = 5u32;\n    let f = rd;\n    f(&x) as i32\n}\n",
    # A map's binder may be named as the binder of the value it maps, which binds nothing in its body.
    "exposed struct S { a: u32, b: u32 }\nfn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n"
    "    let t = foreach a: A of s { (a, 1u8) };\n    let u = foreach b: A of t { var (c, n) = b; let d: A = c; d };\n"
    "    let { a: x, b: y } = u;\n    (x + y) as i32\n}\n",
    # `Sized` of a concrete type of non-zero size, of a parameter and of a tuple of parameters under the
    # caller's own premise for exactly it, and of a type with a part of bytes whatever the parameter is.
    "forall T where Sized[T]. fn need(x: T) -> T { x }\nstruct P { a: (), b: u8 }\n"
    "fn concrete(p: P, q: *()) -> *() { let r = need(p); need(q) }\n"
    "forall U where Sized[U]. fn forward(x: U) -> U { need[U](x) }\n"
    "forall U, V where Sized[(U, V)]. fn pair(x: (U, V)) -> (U, V) { need(x) }\n"
    "forall U. fn leaf(x: (U, u8)) -> (U, u8) { need(x) }\n",
    # A literal is text, `Str['static]`; a byte slice is seen as text of its domain by `as_str`; a
    # `Str['static]` in an f-string is written as the literal text around it is.
    "use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nuse std::slice::Slice;\nuse std::str::Str;\n"
    "forall 'k. fn view(bytes: Slice[u8, 'k]) -> Str['k] { bytes.as_str() }\n"
    "fn literal() -> Str['static] { let s: Str['static] = \"lit\"; s }\n"
    "fn hello(name: Str['static]) -> Buffer! { var lent = name; Buffer!::new().writef(f\"hello, {name}{&lent}{\"!\"}\") }\n",
    # An f-string argument is a closure lent to the call, which writes it into the writer it chooses, under
    # a context it lends; a `{msg}` part that names such a closure calls it, so a message is passed on.
    CONTEXT + "fn tagged(&msg: closure(&_: (), Buffer!) -> Buffer!) -> Buffer! { msg(&(), Buffer!::new()) }\n"
    "fn warned(&msg: closure(&_: (), Buffer!) -> Buffer!) -> Buffer! { tagged(f\"warning: {msg}\") }\n"
    "fn f(n: u32) -> Buffer! { warned(f\"disk {n}% full\") }\n"
    "forall 'k. fn read(&cx: Domain!['k], &msg: closure(&_: Domain!['k], Buffer!) -> Buffer!) -> Buffer! {\n"
    "    Buffer!::new().writef_with(&cx, f\"<{msg}>\")\n}\n"
    "forall 'k. fn g(&cx: Domain!['k], s: Str['k]) -> Buffer! { read(&cx, f\"{s}\") }\n",
    # A var binds what a let binds, and each name it binds is a var.
    "exposed struct C { n: u32 }\nimpl C { fn tick(@self) -> u32 { self.n } }\n"
    "fn f(p: (C, u32)) -> u32 { var (c, k) = p; k = c.@tick(); var [x, y] = [1u32, 2u32]; y = x; k + y }\n",
    # A closure lent to a call: what it captures is lent with it; the callee calls it any number of times.
    'exposed struct Tok! { n: u32 }\nfn each(n: u32, @f: closure(u32) -> ()) { var i = 0u32; while i < n { f(i); i = i + 1u32; } }\nfn look(&f: closure(u32) -> u32) -> u32 { f(1u32) + f(2u32) }\nfn forward(n: u32, @f: closure(u32) -> ()) { each(n, @f); }\nfn wrap(@t: Tok!) { each(2u32, @|i| { t.n = t.n + i; }); }\nfn peek(&t: Tok!) -> u32 { look(&|i| t.n * i) }\nfn f() -> u32 { var s = 0u32; let k = 3u32; var t = Tok!.{ n: 1u32 };\n  forward(3u32, @|i| { s = s + i * k; each(1u32, @|j| { t.n = t.n + j; }); });\n  wrap(@t); let p = peek(&t); let { n } = t; s + n + p }\n',
    # A method named through a type alias: the alias's body, at its arguments or at fresh ones, is the impl
    # target, so `Count::make` makes a `Wrap[u32]` with no annotation, and each use infers on its own.
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\n"
     "fn f() -> u32 {\n    let a = Count::make(3u32);\n    let g: fn(u32) -> Count = Count::make;\n"
     "    let (x, y) = Twins::make((1u8, 2u8)).get();\n    let (p, q) = Twins[bool]::make((true, false)).get();\n"
     "    let (s, v) = Count::pair[u8](g(4u32), 5u8);\n    let w = unsafe Count::raw(6u32);\n    let z = Twins[_]::make((7u8, 8u8));\n"
     "    a.get() + v + w.get() + (s as u32) + (x as u32) + (y as u32)\n}\n"),
    # Through chained, swapped and imported aliases, and a module path to one.
    ("forall A, B, C. struct Tri { a: A, b: B, c: C }\n"
     "forall A, B, C. impl Tri[A, B, C] { fn make(a: A, b: B, c: C) -> Tri[A, B, C] { Tri.{ a, b, c } } }\n"
     "forall X, Y. type Swapped = Tri[Y, X, u8];\nforall P. type Inner = Swapped[P, u16];\nuse package::Inner as Renamed;\n"
     "fn f() -> Tri[u16, u32, u8] { let t = package::Inner::make(1u16, 2u64, 3u8); Renamed[u32]::make(1u16, 2u32, 3u8) }\n"),
    # An alias that fixes a brand passes it to the method's impl.
    ("use std::slice::Slice;\nforall 'k. type Bytes = Slice[u8, 'k];\ntype StaticBytes = Slice[u8, 'static];\n"
     "fn f(p: *u8) -> StaticBytes {\n    let b = unsafe Bytes::from_raw_parts(p, 0usize, std::cap::static_brand());\n"
     "    unsafe StaticBytes::from_raw_parts(p, 0usize, std::cap::static_brand())\n}\n"),
    # Safe atomics, and atomics on a type parameter under its premise.
    'use std::arena::Domain!;\nuse std::atomic::{AtomicRef, RELAXED, RELEASE, ACQUIRE};\nuse std::hash::Seed;\nforall T where AtomicInteger[T].\nunsafe fn bump(p: *T, by: T) -> T { unsafe p.fetch_add(by, std::atomic::Ordering::Relaxed) }\nfn main() -> i32 { var exists \'k. cx = Domain!::new(Seed::new(1u64, 2u64)); let n = AtomicRef::new(@cx, 5u32); n.store(&cx, 7u32, RELEASE); let (seen, ok) = n.compare_exchange(&cx, 7u32, 9u32, ACQUIRE, RELAXED); let v = n.fetch_add(&cx, 1u32, RELAXED); Dispose::dispose(cx); v as i32 }\n',
    # A trailing comma closes every comma-separated list.
    "forall T, U,. fn first(a: T, b: U) -> T { a }\nforall T where Copy[T], Sized[T],. fn dup(a: T) -> (T, T) { (a, a) }\n"
    "forall T. premise Plain = Copy[T], Sized[T],;\n#[inline(never,)] fn h() {}\n"
    "fn e() { let exists 'a,. w = core::cap::fresh(); }\n",
    # `_` binds nothing wherever a name binds a value: parameters, closure parameters, loop binders.
    "fn f(_: u32, _: u8) -> u32 { 1u32 }\nfn g() -> u32 { let h = |_: u32, _| 2u32; f(1u32, 2u8) + h(3u32, 4u8) }\n"
    "fn lent(&_: u32, @_: u32) {}\n"
    "fn tick(@it: core::iter::Range) -> u32 { var n = 0u32; for _ in @it { n = n + 1u32; } n }\n",
    # Parentheses group a pattern as they group an expression; `&e` lends a temporary for any `e` that is not a
    # place, a call's result included.
    "fn f() -> u32 { let (x) = 1u32; let ((a, b)) = (2u32, 3u32); let { n: (m) } = S.{ n: 4u32 }; x + a + b + m }\n"
    "exposed struct S { n: u32 }\n",
    "fn h() -> u32 { 1u32 }\nfn g(&x: u32) -> u32 { x }\nexposed struct C { n: u32 }\n"
    "impl C { fn get(self) -> u32 { self.n } fn bump(@self) -> u32 { self.n = self.n + 1u32; self.n } }\n"
    "fn mk() -> C { C.{ n: 1u32 } }\n"
    "fn f() -> u32 { var c = mk(); g(&h()) + g(&(mk()).get()) + g(&mk().get()) + g(&c.@bump()) + g(&c.get()) }\n",
    # An assignment whose value diverges diverges, as a `let` does, and a block diverges after a statement
    # that diverges, whatever its tail.
    "fn f() -> u32 { var x = 1u32; x = return 2u32; }\n"
    "fn g(b: bool) -> u32 { var x = 0u32; if b { x = return 1u32; } else { x = 2u32; } x }\n"
    "exposed struct S { n: u32 }\nfn h(s: S) -> u32 { var t = s; t.n = return 3u32; }\n"
    "fn k() -> u32 { return 2u32; () }\n",
    # An expression path takes no type arguments or all of them, `_` where inference fills one in: a
    # constructor, a trait's inputs (optionally `->` all its outputs), and a function, whose closure
    # parameters' environments are never written.
    "forall T, U. exposed struct S { first: T, second: U }\nforall T, U. exposed tuple Pair(T, U);\n"
    "forall T, U. exposed enum E { Item(T, U), Empty }\n"
    "fn f() -> u32 { let s = S[_, u32].{ first: 3u32, second: 4u32 }; let (a, b) = Pair[u32, _].(s.first, s.second); "
    "match E[_, _]::Item.(a, b) { E::Item(x, y) => x + y, E::Empty => 0u32 } }\n",
    "forall Self, A -> B. trait Conv { fn conv(a: A) -> B; }\ninstance Conv[u8, u8 -> u32] { fn conv(a: u8) -> u32 { a as u32 } }\n"
    "fn f() -> u32 { Conv[u8, _]::conv(1u8) + Conv[u8, _ -> u32]::conv(2u8) }\n",
    "forall A. fn g(k: closure(A) -> u32, a: A) -> u32 { k(a) }\n"
    "fn f() -> u32 { g[u32](|x: u32| x, 1u32) + g[_](|x: u32| x + 1u32, 2u32) + g(|x: u32| x, 3u32) }\n",
    # `_` on an impl's type in a method path, and `_` alone, of either kind, stands for an inferred argument.
    "forall T, U. exposed struct Duo { a: T, b: U }\nforall T, U. impl Duo[T, U] { fn new(a: T, b: U) -> Duo[T, U] { Duo.{ a, b } } }\n"
    "fn f() -> u32 { let d = Duo[_, u32]::new(1u8, 2u32); d.b }\n",
    "forall 'k. exposed struct Tag {}\nforall 'b. fn f() -> Tag['b] { Tag[_].{} }\n",
    # `_` for ownership's and obligation's type argument is as if none were written.
    "exposed struct Own { o: core::marker::Ownership[u32], b: core::marker::Obligation[u32] }\n"
    "fn f() -> Own { Own.{ o: core::marker::ownership[_](), b: core::marker::obligation[_]() } }\n",
)

INFER_ERRORS = (
    # Importing a member of the module that declares a blanket impl does not bring its methods.
    ('use std::fmt::Write;\nuse std::buffer::Buffer!;\nfn f() -> Buffer! { Buffer!::new().put("x") }\n',
     "3:21: BufferIn!['static] has no method put; it is a method of a blanket impl in core::fmt: import that module"),
    # No trait with a `zz` may hold of `u32`.
    ("trait A { fn zz(x: Self) -> u32; }\ntrait B { fn zz(x: Self) -> u32; }\nstruct Pt { n: u32 }\nstruct Qt { n: u32 }\ninstance A[Pt] { fn zz(x: Pt) -> u32 { 1u32 } }\ninstance B[Qt] { fn zz(x: Qt) -> u32 { 2u32 } }\nfn f(x: u32) -> u32 { x.zz() }\n", "7:23: u32 has no method zz"),
    # The scrutinee's type, known only after the match, still decides its labels and payloads; and a
    # package's, after the `let exists`, how many brands it has.
    ("forall T. exposed enum Opt { Some(T), None }\n"
     "fn f() -> u32 { let x = Opt::None; let y = match x { Some(a, b, c) => a, None => 0u32 }; let _: Opt[(u32, u32)] = x; y }\n",
     "2:44: variant Some does not carry 3 values"),
    ("forall T. exposed enum Opt { Some(T), None }\n"
     "fn f() -> u32 { let x = Opt::None; let y = match x { Nope(a) => a, None => 0u32 }; let _: Opt[u32] = x; y }\n",
     "2:54: Opt[_] has no variant Nope"),
    ("forall T. fn make() -> T { make[T]() }\n"
     "fn f() -> u32 { let p = make(); let exists 'x, 'y. w = p; let q: exists 'b. core::cap::Brand['b] = p; 0u32 }\n",
     "2:33: let exists opens 2 brands of exists 'b. Brand['b]"),
    # `while` is `()`, whatever its condition; a statement diverges only where its value is `!`, so a
    # tuple of a value that diverges does not; the tail after a statement that diverges is checked.
    ("fn f() -> u32 { while true { } }\n", "1:15: type mismatch: () and u32"),
    ("fn f() -> u32 { let t = (1u32, return 3u32); }\n", "1:15: type mismatch: () and u32"),
    ("fn f() -> u32 { return 1u32; let y: u32 = true; y }\n", "1:43: type mismatch: bool and u32"),
    # The block is `!`, so its tail after the `return` takes no expected type: `0` is no u32 here.
    ("fn f() -> u32 { return 1u32; 0 }\n", "1:30: an integer literal's type is not determined; write a suffix"),
    # A constructor takes no prefix of its type arguments, and a function's count leaves out the
    # environments of its closure parameters.
    ("forall T, U. exposed struct S { first: T, second: U }\nfn f() -> u32 { let s = S[u32].{ first: 3u32, second: 4u32 }; s.first }\n",
     "2:25: p::S takes 2 type arguments, got 1"),
    ("forall T, U. exposed enum E { Item(T, U), Empty }\nfn f() -> u32 { let e = E[u32]::Empty; 0u32 }\n",
     "2:25: p::E takes 2 type arguments, got 1"),
    ("forall A. fn g(k: closure(A) -> u32, a: A) -> u32 { k(a) }\nfn f() -> u32 { g[u32, u32](|x: u32| x, 1u32) }\n",
     "2:17: g takes 1 type argument"),
    # A written argument on an impl's type is the impl's; `'_` is a brand like any other, never inferred.
    ("forall T, U. exposed struct Duo { a: T, b: U }\nforall T, U. impl Duo[T, U] { fn new(a: T, b: U) -> Duo[T, U] { Duo.{ a, b } } }\n"
     "fn f() -> u32 { let d = Duo[u16, u32]::new(1u8, 2u32); d.b }\n", "3:25: type mismatch: u8 and u16"),
    ("forall 'k. exposed struct Tag {}\nforall '_, 'b. fn f() -> Tag['b] { Tag['_].{} }\n",
     "2:34: brand mismatch: Tag['_] and Tag['b]"),
    # A string literal and a for loop need core's Str, Iterate and Option, by their paths in core: a
    # package's own `str` module, or a dependency aliased `std`, supplies nothing.
    ('fn f() -> u32 { let s = "hi"; 0u32 }\n', "1:25: a string literal needs package core in the build"),
    ('fn f(it: u32) { var i = it; for x in @i { } }\n', "a for loop needs package core in the build"),
    ({"a/kur.toml": manifest("a"), "a/lib.kur": 'fn f() -> u32 { let s = "hi"; 0u32 }\n',
      "a/str.kur": "forall 'k. exposed struct Str { n: usize }\n"}, "a string literal needs package core in the build"),
    ({"a/kur.toml": '[package]\nname="a"\nsource_root="."\n[dependencies.std]\npath="../mystd"\n',
      "a/lib.kur": 'fn f() -> u32 { let s = "hi"; 0u32 }\n',
      "mystd/kur.toml": manifest("mystd"), "mystd/lib.kur": "export package::str;\n",
      "mystd/str.kur": "forall 'k. exposed struct Str { n: usize }\n"}, "a string literal needs package core in the build"),
    # An f-string lends a place, `{&x}`, and formats a value, `{e}`: no temporary is lent in one.
    ('use std::io::stdout;\nuse std::fmt::Write; use std::fmt::writers;\nfn g() -> u32 { 3u32 }\n'
     'fn main() -> i32 {\n    let out = stdout().writef(f"{&(g())}");\n    out.dispose().ignore();\n    0i32\n}\n',
     "5:34: {&x} in an f-string lends a place; write {e} to format a value"),
    # A for loop lends an iterator in a place, as any lend outside a call argument does.
    ("use std::iter::range;\nfn main() -> i32 {\n    var t = 0usize;\n    for x in @range(0usize, 3usize) { t = t + x; }\n"
     "    t as i32\n}\n",
     "4:5: a for loop lends its iterator from a place: bind it, then `for x in @it`"),
    # A place lent `&` is only read: not assigned, not lent `&mut`, and its match binders are not changed.
    ("exposed struct C { n: u32 }\nfn f(&c: C) -> u32 { c.n = 1u32; c.n }\n", "2:22: c is lent shared (&) and cannot be assigned; take it `@c` to change it"),
    ("exposed struct C { n: u32 }\nfn g(@c: C) -> u32 { c.n }\nfn f(&c: C) -> u32 { g(@c) }\n",
     "3:25: c is lent shared (&) and cannot be lent @; take it `@c` to change it"),
    ("exposed struct C { n: u32 }\nfn g(&c: C) -> u32 { c.n }\nfn f(c: C) -> u32 { var d = c; g(@d) }\n",
     "an & parameter takes `&place`"),
    ("exposed struct C { n: u32 }\nfn g(@c: C) -> u32 { c.n }\nfn f(c: C) -> u32 { var d = c; g(&d) }\n",
     "an @ parameter takes `@place`"),
    ("exposed enum E { A(u32), B }\nfn f(e: E) -> u32 { match &e { E::A(n) => { n = 2u32; n }, E::B => 0u32 } }\n",
     "n is not mutable"),
    ("use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nfn f(x: u32) -> u32 { let b = Buffer!::new().writef(f\"{@x}\"); b.dispose(); 0u32 }\n",
     "an f-string lends what it formats shared: {&x}"),
    # An f-string is lent to a call, as a closure, and a writer writes it; a part that names a lent closure is
    # called `f(&cx, out)`.
    ("fn f(n: u32) -> u32 { let b = f\"{n}\"; 0u32 }\n",
     "1:31: an f-string is a closure lent to a call: pass it as an argument, out.writef(f\"...\")"),
    ("use std::buffer::Buffer!;\nfn keep(b: Buffer!) -> Buffer! { b }\nfn f(n: u32) -> Buffer! { keep(f\"{n}\") }\n",
     "3:27: an f-string is a closure lent to the call, and this parameter takes none: write it into a value, Buffer!::new().writef(f\"...\")"),
    ("use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nfn g(&m: closure(u32) -> u32) -> Buffer! { Buffer!::new().writef(f\"{m}\") }\n",
     "{m} in an f-string is called m(&cx, out): it takes the context lent & and the writer, and returns the writer"),
    (CONTEXT + "forall 'k. fn f(@cx: Domain!['k], s: Str['k]) -> Buffer! {\n"
     "    f\"{s}\".write(&cx, Buffer!::new())\n}\n",
     "an f-string is written by its writer: out.writef(f\"...\"), or out.writef_with(&cx, f\"...\") with a context its parts read through"),
    # `out.writef_with(&cx, f"...")` lends its context shared, to each `{x}`'s `Format`.
    (CONTEXT + "forall 'k. fn f(@cx: Domain!['k], s: Str['k]) -> Buffer! {\n"
     "    Buffer!::new().writef_with(@cx, f\"{s}\")\n}\n",
     "an & parameter takes `&place`"),
    # A label's scrutinee whose type nothing determines is reported at the match; one whose type is solved
    # is named solved.
    ('forall T. fn g() -> T { g() }\nfn f() -> u32 {\n    match g() {\n        Some(x) => 0u32,\n        _ => 1u32,\n    }\n}\n',
     '3:5: a type here is not known yet'),
    ('use std::option::Option;\nfn f() -> u32 {\n    let o = Option::None;\n    let u: Option[u8] = o;\n'
     '    match o {\n        Nothing => 0u32,\n        _ => 1u32,\n    }\n}\n', '6:9: Option[u8] has no variant Nothing'),
    ('fn f() -> u32 { let g = |x| x.0; 0u32 }\n', 'a type here is not known yet'),
    ('use std::option::Option;\nfn f(o: std::buffer::Buffer!) -> u32 { let { len } = o; 0u32 }\n', 'is not exposed here'),
    ('exposed struct P { x: u32 }\nfn f(p: P) -> u32 { let { y } = p; y }\n', 'no field y'),
    ('exposed struct P { x: u32, y: u32 }\nfn f(p: P) -> u32 { var { x, ..rest } = p; let r = rest; x }\n', 'is a ..rest bundle'),
    ('exposed struct P { x: u32 }\nfn f() -> u32 { let q = P; 0u32 }\n', 'is not a value'),
    ('use core::num;\nfn f() -> u64 { f64[u8]::to_bits(1.0) }\n', 'need a named impl target'),
    ('exposed enum E { A(u32), B }\nfn f() -> E { E::A }\n', 'carries a payload'),
    ('exposed enum E { A(u32), B }\nfn f() -> E { E::A.(1u32, 2u32) }\n', 'takes one payload'),
    ('fn f() -> u32 { let a: u32 = [1u32, ..]; a }\n', 'needs its length from the expected type'),
    ('exposed struct P { x: u32, y: u32 }\nfn f(p: P) -> P { let q = p; P.{ x: 1u32, ..q } }\n', 'is not a ..rest bundle'),
    ('exposed struct P { x: u32, y: u32 }\nexposed struct Q { x: u32, z: u32 }\nfn f(p: P) -> Q { var { x, ..rest } = p; Q.{ x, ..rest } }\n', 'has no field z'),
    ('use std::iter::range;\nfn f() -> u32 { for i in range(0u32, 3u32) { } 0u32 }\n', 'a for loop lends its iterator'),
    ('fn f(b: bool) -> u32 { match b { 1 => 0u32, _ => 1u32 } }\n', 'value patterns need an integer'),
    # A suffix types a pattern's literal as an expression's: it is of the scrutinee's type, and fits it.
    ('fn f(x: i32) -> u32 { match x { 9u8 => 0u32, _ => 1u32 } }\n', 'type mismatch: u8 and i32'),
    ('fn f(x: i32) -> u32 { match x { 999u8 => 0u32, _ => 1u32 } }\n', 'literal 999 does not fit u8'),
    ('fn f(x: u8) -> u32 { match x { 1u8..=999u8 => 0u32, _ => 1u32 } }\n', 'literal 999 does not fit u8'),
    ('fn f(x: u8) -> u32 { match x { -1u8 => 0u32, _ => 1u32 } }\n', 'literal -1 does not fit u8'),
    ('exposed enum E { A(u32), B(u32) }\nfn f(e: E) -> u32 { match e { E::A(x) | E::B(x) => x } }\n', 'a grouped arm binds no payload'),
    ('exposed enum E { A(u32), B }\nfn f(e: E) -> u32 { match e { E::A(x, y) => x, _ => 0u32 } }\n', 'does not carry 2 values'),
    ("fn f() -> u32 { var x: u32 = pack 'static. 1u32; x }\n", 'pack does not match'),
    ('fn f(x: u32) -> u32 { let y = @x; 0u32 }\n', '@ lends a place only'),
    # A lend is a way to pass a place: in parentheses it is no receiver, for a local or a raw pointer's target.
    ('exposed struct C { n: u32 }\nimpl C { fn get(@self) -> u32 { self.n } }\nfn f(p: *C) -> u32 { (unsafe @*p).get() }\n',
     "3:23: a lend in parentheses is no receiver: a local's or a field's is lent on the dot, `x.&m()`, and a raw pointer's target "
     "as an argument, `T::m(unsafe &*p)`"),
    ('exposed struct C { n: u32 }\nimpl C { fn get(@self) -> u32 { self.n } }\nfn f(c: C) -> u32 { var d = c; (@d).get() }\n',
     "3:33: a lend in parentheses is no receiver"),
    # A temporary is lent shared, as a call argument, by any expression that is not a place, and holds a
    # Copy value.
    ('fn g(&x: u32) -> u32 { x }\nfn f() -> u32 { g(@(1u32 + 2u32)) }\n', '2:19: a temporary is lent shared only: &e'),
    ('exposed struct T! { n: u32 }\nfn g(&x: T!) -> u32 { x.n }\nfn f() -> u32 { g(&(T!.{ n: 1u32 })) }\n',
     'a temporary lent shared must be Copy; bind the value and lend the place'),
    ('fn f() -> u32 { let y = &(1u32 + 2u32); 0u32 }\n', 'a temporary `&e` is lent only as a call argument'),
    # A closure's place parameter lent `&` is read only, as a function's is.
    ('fn f() -> u32 { let g = |&x: u32| -> u32 { x = 1u32; x }; let y = 2u32; g(&y) }\n',
     "1:44: x is lent shared (&) and cannot be assigned"),
    # A lend outside a call names the forms it may take, in its own mode.
    ('fn f(x: u32) -> u32 { let y = &x; y }\n',
     "1:31: & lends a place only as a call argument `f(&x)` or a match scrutinee `match &x`; a receiver is lent on "
     "the dot, `x.&m()`"),
    ('fn f(x: u32) -> u32 { var z = x; let y = @z; y }\n',
     "1:42: @ lends a place only as a call argument `f(@x)` or a match scrutinee `match @x`; a receiver is lent on "
     "the dot, `x.@m()`"),
    # A lend in front of a method call lends its result, which `@` cannot: the receiver is lent on the dot.
    ("exposed struct C { n: u32 }\nimpl C { fn tick(@self) -> u32 { self.n } }\n"
     "fn f() -> u32 { var a = C.{ n: 0u32 }; g(@a.tick()) }\nfn g(@x: u32) -> u32 { x }\n", "3:42: a temporary is lent shared only: &e"),
    ("exposed struct C { n: u32 }\nimpl C { fn tick(@self) -> u32 { self.n } }\n"
     "fn f() -> u32 { var a = C.{ n: 0u32 }; a.tick() }\n", "3:40: tick takes its receiver by @"),
    ("exposed struct C { n: u32 }\nimpl C { fn get(self) -> u32 { self.n } }\n"
     "fn f() -> u32 { var a = C.{ n: 0u32 }; a.@get() }\n", "get takes its receiver by value"),
    # No struct is a closure, whatever its fields; a closure is called, passed or constrained, never taken apart.
    ('exposed struct K { env: (), code: u32 }\nfn f(k: K) -> u32 { k(1u32) }\n', 'K is not callable'),
    ('exposed struct K { env: u32, code: fn(u32, u32) -> u32 }\nfn f(k: K) -> u32 { k(1u32) }\n', '2:21: K is not callable'),
    ('forall E. fn f(g: closure[E](u32) -> u32) -> u32 { let e = g.env; 0u32 }\n', '1:60: closure[E](u32) -> u32 has no component env'),
    ('forall E. fn f(g: closure[E](u32) -> u32) -> u32 { let { env, code } = g; 0u32 }\n',
     '1:52: a struct pattern needs a struct, not closure[E](u32) -> u32'),
    # A closure's environment is the tuple of its captures in the order they first occur in its body.
    ('fn ap(f: closure[(u8, u32)](u32) -> u32) -> u32 { f(1u32) }\n'
     'fn g() -> u32 { let a = 1u8; let b = 2u32; ap(|x| b + (a as u32) + x) }\n',
     'type mismatch: closure[(u32, u8)](_) -> u32 and closure[(u8, u32)](u32) -> u32'),
    ('fn g(x: u32) -> u32 { x }\nfn f() -> u32 { g(1u32, 2u32) }\n', 'expected 1 argument, got 2'),
    ('trait Show { fn show(x: Self) -> u32; }\nforall T. fn f(x: T) -> u32 { T::show(x) }\n', 'needs exactly one bound'),
    ('fn f() -> u32 { core::ptr::NonNull(); 0u32 }\n', 'unknown builtin NonNull'),
    ('fn f() -> u32 { core::atomic::fence(); 0u32 }\n', 'fence takes one ordering argument'),
    ('fn f() -> u32 { let b = core::cap::static_brand(1u32); 0u32 }\n', 'takes 0 value arguments'),
    ('fn f() -> u32 { let p = core::mem[u32]::alloca[u32](); 0u32 }\n', 'type arguments belong on alloca, not a namespace'),
    ('fn f() -> u32 { let p = core::mem::alloca(); 0u32 }\n', 'alloca takes 1 type argument'),
    # Through a type alias, the alias's arguments are fixed: they agree with the call's, and the alias takes
    # its own number of them; a method of an impl of the bare name has no target for the alias to fix.
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Count::make(true); 0u32 }\n", "type mismatch: bool and u32"),
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Twins::make((1u8, true)); 0u32 }\n", "type mismatch: (u8, bool) and (u8, u8)"),
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Count[u32]::make(1u32); 0u32 }\n", "Count takes 0 type arguments, got 1"),
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Twins[u8, u8]::make((1u8, 2u8)); 0u32 }\n", "Twins takes 1 type argument, got 2"),
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Count::bare(1u32); 0u32 }\n",
     "Wrap::bare is declared in an impl of the bare name Wrap, which gives its type no arguments, so type alias Count cannot name it"),
    ("forall T. struct Wrap { value: T }\nforall T. impl Wrap[T] {\n    fn make(value: T) -> Wrap[T] { Wrap.{ value } }\n    fn get(self) -> T { self.value }\n    unsafe fn raw(value: T) -> Wrap[T] { Wrap.{ value } }\n    forall U. fn pair(self, u: U) -> (U, T) { (u, self.value) }\n}\nimpl Wrap { forall T. fn bare(value: T) -> Wrap[T] { Wrap.{ value } } }\ntype Count = Wrap[u32];\nforall X. type Twins = Wrap[(X, X)];\nfn f() -> u32 { let a = Twins::make; 0u32 }\n", "cannot infer the type argument T of make"),
    ("use std::slice::Slice;\ntype StaticBytes = Slice[u8, 'static];\n"
     "fn f(p: *u8) -> u32 { let exists 'f. b = std::cap::fresh(); let s = unsafe StaticBytes::from_raw_parts(p, 0usize, b); 0u32 }\n",
     "brand mismatch: Brand['f] and Brand['static]"),
    # A method's path carries its own type arguments only; its impl's go on the type, `Box[i32]::get`.
    ('forall T. exposed struct Box { value: T }\nforall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\n'
     'fn f() -> i32 { let g = Box::get[i32]; g(Box.{ value: 7i32 }) }\n', 'get takes 0 type arguments'),
    ('forall T. exposed struct Box { value: T }\nforall T. impl Box[T] { forall U. fn put(self: Box[T], u: U) -> U { u } }\n'
     'fn f() -> u8 { Box[i32]::put[i32, u8](Box.{ value: 1i32 }, 2u8) }\n', 'put takes 1 type argument'),
    ('use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nfn f(x: *u8) -> Buffer! { Buffer!::new().writef(f"x = {x}") }\n', "no instance of Format[*u8, BufferIn!['static], ()]"),
    # Branded text is read through its domain's context; `.writef(f"...")` lends `()`, which reads only 'static.
    ("use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nuse std::str::Str;\nforall 'k. fn f(s: Str['k]) -> Buffer! { Buffer!::new().writef(f\"{s}\") }\n",
     "brand mismatch: 'static and 'k"),
    ('use std::buffer::Buffer!;\nuse std::fmt::Write; use std::fmt::writers;\nforall T. fn f(x: T) -> Buffer! { Buffer!::new().writef(f"{x}") }\n', "no instance of Format[T, BufferIn!['static], ()]"),
    # A literal is read-only text, not a byte slice: nothing writes through a `Str`, which hands out no `Ref`,
    # is no `Slice`, and is built only by its own module.
    ("use std::slice::Slice;\nfn f() -> Slice[u8, 'static] { \"x\" }\n", "2:30: type mismatch: Str['static] and Slice[u8, 'static]"),
    ("use std::str::Str;\nforall 'k. fn f(s: Str['k]) -> u8 { match s.get_ref(0usize) { Some(r) => 0u8, None => 1u8 } }\n",
     "2:43: Str['k] has no method get_ref"),
    ("use std::str::Str;\nuse std::slice::Slice;\nforall 'k. fn f(s: Str['k]) -> Slice[u8, 'k] { s }\n",
     "3:46: type mismatch: Str['k] and Slice[u8, 'k]"),
    ("use std::str::Str;\nfn f() -> Str['static] { Str.{ ptr: unsafe (0usize as *u8), len: 0usize, marker: std::cap::static_brand() } }\n",
     "2:26: the shape of core::str::Str is not exposed here"),
    ('exposed struct C { n: u32 }\nimpl C { fn get(self) -> u32 { 0u32 } }\nfn f(c: C) -> u32 { var d = c; d.@get() }\n', 'takes its receiver by value'),
    ('trait A { fn go(x: Self) -> u32; }\ntrait B { fn go(x: Self) -> u32; }\ninstance A[u8] { fn go(x: u8) -> u32 { 1u32 } }\n'
     'instance B[u8] { fn go(x: u8) -> u32 { 2u32 } }\nfn f(x: u8) -> u32 { x.go() }\n', 'has several methods named go'),
    ('trait A { fn go(x: Self) -> u32; }\ntrait B { fn go(x: Self) -> u32; }\nforall T where A[T], B[T]. fn f(x: T) -> u32 { x.go() }\n',
     'T has several methods named go'),
    ('fn f(p: *u32) -> u32 { unsafe p.store() }\n', 'store takes 1 argument'),
    ('fn f(p: u32) -> u32 { core::ptr::load_volatile(p) }\n', 'needs a pointer'),
    ('exposed struct P { x: u32 }\nimpl P { fn make() -> P { P.{ x: 1u32 } } }\nfn f(p: P) -> P { p.make() }\n', 'make takes no receiver'),
    ("fn f() -> u32 { let x: core::cap::Brand['q] = core::cap::static_brand(); 0u32 }\n", "brand 'q is not in scope"),
    # An exists type written in a body binds no brand in scope there: a parameter's or an opening's.
    ("forall 'k. fn f(w: core::cap::Brand['k]) -> u32 {\n    let p: exists 'k. core::cap::Brand['k] = pack 'k. w;\n    0u32\n}\n",
     "exists binder 'k shadows a brand in scope"),
    # A pack's type comes from where it is used: nothing defaults it to its payload's.
    ("fn f() -> u32 {\n    let exists 'a. w = core::cap::fresh();\n    let p = pack 'a. w;\n    0u32\n}\n",
     "3:13: the type this pack is used at is not known; annotate it"),
    ("fn f() -> u32 {\n    let exists 'a. w = core::cap::fresh();\n    let p: exists 'a. core::cap::Brand['a] = pack 'a. w;\n    0u32\n}\n",
     "exists binder 'a shadows a brand in scope"),
    ('forall T. trait Show { fn show(x: T) -> u32; }\nforall T where Show[(T, T)]. instance Show[T] { fn show(x: T) -> u32 { 0u32 } }\n', 'recursive instance premise Show -> Show:'),
    ('trait Show { fn show(x: Self) -> u32; }\ninstance Show[u32] { fn show(x: u32) -> u32 { 0u32 } }\ninstance Show[u32] { fn show(x: u32) -> u32 { 1u32 } }\n', 'overlapping instances of Show: (u32) and (u32)'),
    ('\nforall Self -> Item. trait P {}\nforall Item. instance P[u32 -> Item] {}\n',
     '3:14: instance of P: output parameter Item does not follow from its inputs or premises'),
    # A trait's outputs follow from its inputs: instances overlap on their inputs alone, an output must follow
    # from the inputs or the premises, and an instance sits with its trait or the type of its first argument.
    ('forall T -> O. trait Conv { fn conv(x: T) -> O; }\ninstance Conv[u32 -> u8] { fn conv(x: u32) -> u8 { 8u8 } }\n'
     'instance Conv[u32 -> u64] { fn conv(x: u32) -> u64 { 64u64 } }\n',
     '3:1: overlapping instances of Conv: (u32, u64) and (u32, u8)'),
    # A safe atomic takes only the orderings its raw operation takes, and arithmetic only on an integer.
    ('use std::arena::Domain!;\nuse std::atomic::{AtomicRef, RELAXED, RELEASE, ACQUIRE};\nuse std::hash::Seed;\nfn main() -> i32 { var exists \'k. cx = Domain!::new(Seed::new(1u64, 2u64)); let n = AtomicRef::new(@cx, 5u32); let v = n.load(&cx, RELEASE); Dispose::dispose(cx); v as i32 }\n',
     '4:120: no instance of LoadOrder[u32, Release]'),
    ('use std::arena::Domain!;\nuse std::atomic::{AtomicRef, RELAXED, RELEASE, ACQUIRE};\nuse std::hash::Seed;\nfn main() -> i32 { var exists \'k. cx = Domain!::new(Seed::new(1u64, 2u64)); let f = AtomicRef::new(@cx, false); let v = f.fetch_add(&cx, true, RELAXED); Dispose::dispose(cx); 0i32 }\n',
     'no instance of AtomicInteger[bool]: an integer is needed'),
    # A type that breaks its declaration's premises is reported where it is written: a struct's field, a
    # function's parameter.
    ('forall T. trait P {} forall T where P[T]. exposed struct Box { value: T } struct Outer { ptr: *Box[u32] } fn main() -> i32 { 7i32 }',
     '1:96: Box[u32] needs P[u32]'),
    ('forall T -> O. trait Cv { fn cv(x: T) -> O; }\ninstance Cv[u32 -> u64] { fn cv(x: u32) -> u64 { x as u64 } }\n'
     'forall T, O where Cv[T -> O]. struct S { x: T, o: O }\nfn f(s: S[u32, u8]) -> u32 { 0u32 }\n',
     '4:9: S[u32, u8] needs Cv[u32 -> u8]'),
    # An overlap with an instance of a dependency is reported at the instance that added it.
    ('struct P { n: u32 }\ninstance std::dispose::Dispose[P -> u8] { fn dispose(p: P) -> u8 { 1u8 } }\n',
     '2:1: overlapping instances of Dispose: (P, u8) and (T, ())'),
    ('forall T -> O. trait Conv { fn conv(x: T) -> O; }\nforall O. instance Conv[u32 -> O] { fn conv(x: u32) -> O { std::process::trap() } }\n',
     '2:11: instance of Conv: output parameter O does not follow from its inputs or premises'),
    ("forall 'k, 'p, 'a, 'b. instance std::dispose::Discharge[std::cap::Split!['k, 'p, 'a, 'b] -> u32, std::cap::Tag!['k, 'p]] {\n"
     "    fn discharge(r: std::cap::Split!['k, 'p, 'a, 'b], owed: u32) -> std::cap::Tag!['k, 'p] { std::process::trap() }\n}\n",
     '1:24: an instance of Discharge belongs in the package that declares Discharge or Split!'),
    ('trait Show { fn show(x: Self) -> u32; }\nfn f() -> u32 { let s = Show; 0u32 }\n', 'is not a value'),
    ("fn f() -> u32 { let g = |x| { let exists 'a. y = x; 0u32 }; 0u32 }\n", 'a type here is not known yet'),
    ('exposed struct P { x: u32 }\nfn f() -> u32 { let p = P.{ x: 1u32, y: 2u32 }; 0u32 }\n', 'is unknown or given twice'),
    ('fn f(o: (u32, u32)) -> u32 { o.2 }\n', 'has no component 2'),
    *VISIBILITY_ERRORS,
    ("forall T. fn bad(x: T) -> () { let exists 'a. y = x; () } fn main() -> i32 { 7i32 }", 'let exists opens'),
    ('forall T. fn bad(x: T) -> () { let y = x.field; () } fn main() -> i32 { 7i32 }', 'T has no'),
    ('forall T. fn bad(x: T) -> () { let y = x.0; () } fn main() -> i32 { 7i32 }', 'T has no'),
    ('forall T. fn bad(x: T) -> () { let (a, b) = x; () } fn main() -> i32 { 7i32 }', 'pattern does not'),
    ('forall T. fn bad(x: T) -> () { let { field } = x; () } fn main() -> i32 { 7i32 }', 'a struct pattern'),
    ('forall T. fn bad(x: T) -> T { -x } fn main() -> i32 { 7i32 }', 'operator - is'),
    ('forall T. fn bad(x: T) -> T { !x } fn main() -> i32 { 7i32 }', 'operator ! is'),
    ('exposed struct Callable { env: u32, code: fn() -> u32 }\nfn code() -> u32 { 4u32 }\n                    fn main() -> i32 {\n                        let code_value = code;\n                        let f = Callable.{ env: 4u32, code: code_value };\n                        (f() as i32)\n                    }', 'Callable is not callable'),
    ('exposed struct Callable { code: fn(u32) -> u32 }\n                    fn code(env: u32) -> u32 { env }\n                    fn main() -> i32 {\n                        let f = Callable.{ code: code };\n                        (f() as i32)\n                    }', 'Callable is not callable'),
    ('exposed struct Callable { env: bool, code: fn(u32) -> u32 }\n                    fn code(env: u32) -> u32 { env }\n                    fn main() -> i32 {\n                        let f = Callable.{ env: true, code: code };\n                        (f() as i32)\n                    }', 'Callable is not callable'),
    ('fn main() -> i32 { const T: u32 = 5u8; 0i32 }', '1:35: const T has type u8, but its declared type is u32'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = E[u32, u32]::Empty[bool]; 7i32 }', 'type arguments belong'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = S[u32, u32, bool].{ first: 3u32, second: 4u32 }; 7i32 }', 'type arguments, got'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = Pair[u32, u32, bool].(3u32, 4u32); 7i32 }', 'type arguments, got'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = E[u32, u32, bool]::Item.(3u32, 4u32); 7i32 }', 'type arguments, got'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = package[bool]::Plain.{ n: 7u32 }; 7i32 }', 'type arguments belong'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { let x = package[bool]::Single.(7u32); 7i32 }', 'type arguments belong'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { var x = package[bool]::Flag::On; 7i32 }', 'type arguments belong'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nexport package::Flag::On; fn main() -> i32 { var x = package[bool]::On; 7i32 }', 'type arguments belong'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { var x = Plain[u32].{ n: 7u32 }; 7i32 }', 'type arguments, got'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { var x = Single[u32].(7u32); 7i32 }', 'type arguments, got'),
    ('forall T, U. exposed struct S { first: T, second: U }\n    forall T, U. exposed tuple Pair(T, U);\n    forall T, U. exposed enum E { Item(T, U), Empty }\n    exposed struct Plain { n: u32 }\n    exposed tuple Single(u32);\n    exposed enum Flag { On }\nfn main() -> i32 { var x = Flag[u32]::On; 7i32 }', 'type arguments, got'),
    ('exposed struct Token! {}\n                forall T. exposed struct Box { value: T }\n                forall T. impl Box[T] {\n                    forall U where Copy[T], Copy[U]. fn drop(self: Box[T], unused: U) -> () { () }\n                }\n                fn main() -> i32 { Box::drop(Box.{ value: Token!.{} }, ()); 7i32 }', 'type argument must'),
    ('forall T. fn bad(x: T) -> () { var x = x; let result = core::mem::enum_variant(@x); () } fn main() -> i32 { 0i32 }', 'enum_variant requires an'),
    ('exposed enum E { A } fn main() -> i32 { let tag = core::mem::enum_variant(@E::A); 0i32 }', 'enum_variant(&place) requires a'),
    ("\n            fn bad(p: exists 'x, 'y. (core::cap::Brand['x], core::cap::Brand['y])) -> u32 {\n                let exists 'a, 'a. (x, y) = p;\n                0u32\n            }\n            fn main() -> i32 { 0i32 }\n            ", 'an existential opening'),
    ("fn main() -> i32 {\n                let p = pack 'missing. 7u32;\n                0i32\n            }", 'pack brand missing'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nforall T where Exposed[T]. fn need(x: T) -> T { x }\nforall T. fn bad(x: T) -> T { need[T](x) }', 'the shape of T is not visible here: write `where Exposed[T]`, or expose its declaration to this module'),
    ('forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nfn main() -> i32 { Box[i32, bool]::get(Box.{ value: 7i32 }) }', 'the impl type'),
    ('forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nfn main() -> i32 { id[i32, bool](7i32) }', 'id takes 1'),
    ('forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nfn main() -> i32 { package[bool]::id(7i32) }', 'function type arguments'),
    ('forall T. fn id(x: T) -> T { x }\n    forall T. exposed struct Box { value: T }\n    forall T. impl Box[T] { fn get(self: Box[T]) -> T { self.value } }\nexport package::Box::get; fn main() -> i32 { package[i32]::get(Box.{ value: 7i32 }) }', 'method type arguments'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(n: u32) -> u32 { let m = n; m = 1u32; m }\n', 'm is not'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(c: Cur) -> u32 { var d = c; let n = d.bump(1u32); n }\n', 'bump takes its'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn g(@c: Cur) -> u32 { 0u32 }\nfn f(c: Cur) -> u32 { g(c) }\n', 'an @ parameter'),
    ("\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f() -> u32 { let exists 'a. x = 5u32; 0u32 }\n", 'let exists opens'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nexposed struct Other { x: u32 }\nfn f(o: Other) -> u32 { var p = o; let n = p.@step(); 0u32 }\n', 'Other has no method step'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(n: u32) -> u32 { n(1u32) }\n', 'u32 is not'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f() -> Cur { Cur.{ } }\n', "missing field pos"),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f() -> Cur { Cur.{ pos: 1u32, pos: 2u32 } }\n', 'field pos is'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(o: Opt[u32]) -> Res[u32, u32] { let v = o?; Res::Ok.(v) }\n', '? needs the'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f() -> u32 { let x = 5; 0u32 }\n', "an integer literal's"),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(c: Cur) -> u32 { c.nothing() }\n', 'has no method'),
    ('\nforall T. exposed enum Opt { Some(T), None }\nforall T, E. exposed enum Res { Ok(T), Err(E) }\nexposed struct Cur { pos: u32 }\nimpl Cur {\n    fn bump(@self, by: u32) -> u32 { by }\n    fn get(self) -> u32 { 0u32 }\n}\nforall Self -> Item. trait Next { fn step(@it: Self) -> Opt[Item]; }\ninstance Next[Cur -> u32] { fn step(@it: Cur) -> Opt[u32] { Opt::None } }\nforall T. fn id(x: T) -> T { x }\nfn f(c: Cur) -> u32 { c.nothing }\n', 'has no component'),
    ('forall T. fn bad(x: T, y: T) -> T { x + y } fn main() -> i32 { 0i32 }', 'operator + is'),
    ('fn bad(a: bool, b: bool) -> bool { a + b } fn main() -> i32 { 0i32 }', 'operator + is'),
    ('fn bad(a: bool, b: bool) -> bool { a - b } fn main() -> i32 { 0i32 }', 'operator - is'),
    ('fn bad(a: bool, b: bool) -> bool { a * b } fn main() -> i32 { 0i32 }', 'operator * is'),
    ('fn bad(a: bool, b: bool) -> bool { a / b } fn main() -> i32 { 0i32 }', 'operator / is'),
    ('fn bad(a: bool, b: bool) -> bool { a % b } fn main() -> i32 { 0i32 }', 'operator % is'),
    ('fn bad(a: bool, b: bool) -> bool { a & b } fn main() -> i32 { 0i32 }', 'operator & is'),
    ('fn bad(a: bool, b: bool) -> bool { a | b } fn main() -> i32 { 0i32 }', 'operator | is'),
    ('fn bad(a: bool, b: bool) -> bool { a ^ b } fn main() -> i32 { 0i32 }', 'operator ^ is'),
    ('fn bad(a: bool, b: bool) -> bool { a << b } fn main() -> i32 { 0i32 }', 'operator << is'),
    ('fn bad(a: bool, b: bool) -> bool { a >> b } fn main() -> i32 { 0i32 }', 'operator >> is'),
    ('fn bad(a: bool, b: bool) -> bool { a < b } fn main() -> i32 { 0i32 }', 'operator < is'),
    ('fn bad(a: bool, b: bool) -> bool { a <= b } fn main() -> i32 { 0i32 }', 'operator <= is'),
    ('fn bad(a: bool, b: bool) -> bool { a > b } fn main() -> i32 { 0i32 }', 'operator > is'),
    ('fn bad(a: bool, b: bool) -> bool { a >= b } fn main() -> i32 { 0i32 }', 'operator >= is'),
    ('fn bad(a: f32, b: f32) -> f32 { a % b } fn main() -> i32 { 0i32 }', 'operator % is'),
    ('fn bad(a: f32, b: f32) -> f32 { a & b } fn main() -> i32 { 0i32 }', 'operator & is'),
    ('fn bad(a: f32, b: f32) -> f32 { a | b } fn main() -> i32 { 0i32 }', 'operator | is'),
    ('fn bad(a: f32, b: f32) -> f32 { a ^ b } fn main() -> i32 { 0i32 }', 'operator ^ is'),
    ('fn bad(a: f32, b: f32) -> f32 { a << b } fn main() -> i32 { 0i32 }', 'operator << is'),
    ('fn bad(a: f32, b: f32) -> f32 { a >> b } fn main() -> i32 { 0i32 }', 'operator >> is'),
    ('fn bad(x: f32) -> f32 { !x } fn main() -> i32 { 0i32 }', 'operator ! is'),
    ('fn bad(x: (u32, u32)) -> (u32, u32) { -x } fn main() -> i32 { 0i32 }', 'operator - is'),
    ('fn bad(x: (u32, u32)) -> (u32, u32) { !x } fn main() -> i32 { 0i32 }', 'operator ! is'),
    ('fn bad(a: *u32, b: *u32) -> bool { a < b }\n                fn main() -> i32 { 0i32 }', 'operator < is'),
    ('fn bad(x: (u32, u32), y: (u32, u32)) -> bool { x == y } fn main() -> i32 { 0i32 }', 'operator == is'),
    ("forall 'a. fn bad(x: core::cap::Brand['a], y: core::cap::Brand['a]) -> bool { x == y } fn main() -> i32 { 0i32 }", 'operator == is'),
    ('fn main() -> i32 { let x = 1.5; 0i32 }', "a float literal's"),
    ('forall A, B. trait Pairing { fn sum(a: A, b: B) -> u32; }\n    instance Pairing[u32, u32] { fn sum(a: u32, b: u32) -> u32 { a + b } }\nforall T where Pairing[T, T]. fn add(a: T, b: T) -> u32 { T[u32]::sum(a, b) } fn main() -> i32 { add(3u32, 4u32) as i32 }', 'an associated parameter'),
    ('forall A, B. trait Pairing { fn sum(a: A, b: B) -> u32; }\n    instance Pairing[u32, u32] { fn sum(a: u32, b: u32) -> u32 { a + b } }\nuse package::Pairing::sum; fn main() -> i32 { (sum[bool](3u32, 4u32)) as i32 }', 'type arguments belong'),
    ('forall A, B. trait Pairing { fn sum(a: A, b: B) -> u32; }\n    instance Pairing[u32, u32] { fn sum(a: u32, b: u32) -> u32 { a + b } }\nexport package::Pairing::sum; fn main() -> i32 { (package[bool]::sum(3u32, 4u32)) as i32 }', 'type arguments belong'),
    ('const N: i32 = 7i32; fn main() -> i32 { N[bool] }', 'constant paths take'),
    # Types and brands as a message about source writes them: a brand as written, where two brands that
    # differ read the same each with where it was opened, and no name the compiler made.
    ("forall 'k. fn same(x: core::cap::Brand['k], y: core::cap::Brand['k]) -> u32 { 0u32 }\n"
     "fn f() -> u32 {\n    let exists 'a. x = core::cap::fresh();\n    let exists 'b. y = core::cap::fresh();\n    same(x, y)\n}\n",
     "5:5: brand mismatch: Brand['b] and Brand['a]; 'b was opened at 4:5, 'a at 3:5"),
    # An opening names a brand no brand in scope has: not a parameter's, not 'static, not an earlier opening's.
    ("forall 'k. fn same(x: core::cap::Brand['k], y: core::cap::Brand['k]) -> u32 { 0u32 }\n"
     "fn f() -> u32 {\n    let exists 'k. x = core::cap::fresh();\n    let exists 'k. y = core::cap::fresh();\n    same(x, y)\n}\n",
     "4:5: let exists 'k reuses a brand already in scope"),
    ("forall 'k, 'q. fn other(x: core::cap::Brand['k], y: core::cap::Brand['q]) -> core::cap::Brand['k] {\n    y\n}\n",
     "1:99: brand mismatch: Brand['q] and Brand['k]"),
    ("forall 'k. fn keep(x: core::cap::Brand['k]) -> core::cap::Brand['k] {\n    let exists 'k. y = core::cap::fresh();\n    y\n}\n",
     "2:5: let exists 'k reuses a brand already in scope"),
    ("fn f() -> u32 {\n    let exists 'static. y = core::cap::fresh();\n    0u32\n}\n",
     "2:5: let exists 'static reuses a brand already in scope"),
    # A foreach body runs once for each component, so what it captures is Copy.
    ("struct H! { n: u32 }\nfn take(h: H!) -> u32 { let { n } = h; n }\nfn f(h: H!) -> u32 {\n"
     "    let parts = foreach x of (1u32, 2u32) { let n = take(h); x };\n    let (a, b) = parts;\n    a + b\n}\n",
     "4:58: h is captured by a foreach body, which runs once for each component: a capture must be Copy"),
    ("forall T. fn f(t: T) -> u32 {\n    let parts = foreach x of (1u32, 2u32) { let u = t; x };\n    0u32\n}\n",
     "2:53: t is captured by a foreach body, which runs once for each component: a capture must be Copy"),
    # The message names the form written.
    ("fn f() -> u32 {\n    var exists 'a. x = core::cap::fresh();\n    var exists 'a. y = core::cap::fresh();\n    0u32\n}\n",
     "3:5: var exists 'a reuses a brand already in scope"),
    ("fn f() -> u32 {\n    let exists 'k. x = core::cap::fresh();\n    let y = {\n        let exists 'k. z = core::cap::fresh();\n        0u32\n    };\n    y\n}\n",
     "4:9: let exists 'k reuses a brand already in scope"),
    ("forall T, 'k. exposed struct Ref { ptr: *T, marker: core::cap::Brand['k] }\n"
     "fn f(p: *u32) -> u32 {\n    let exists 'a. a = core::cap::fresh();\n    let exists 'b. b = core::cap::fresh();\n"
     "    let r = Ref.{ ptr: p, marker: a };\n    let s: Ref[u32, 'b] = r;\n    0u32\n}\n",
     "6:27: brand mismatch: Ref[u32, 'a] and Ref[u32, 'b]; 'a was opened at 3:5, 'b at 4:5"),
    ("fn f() -> u32 {\n    let x = {\n        let exists 'a. w = core::cap::fresh();\n        w\n    };\n    0u32\n}\n",
     "2:13: brand 'a escapes its lexical scope"),
    # A function value quantifies nothing: its brands are fixed where it is named, so it is called at one
    # brand only, and a brand no use determines is an error.
    (BRAND_VALUE + "forall 'b, 'q. fn h(w: core::cap::Brand['b], v: core::cap::Brand['q]) -> u32 {\n"
     "    let f = g;\n    let m = f(w, 1u32);\n    f(v, 2u32)\n}\n",
     "5:5: brand mismatch: Brand['q] and Brand['b]"),
    ("forall 'b. fn g(w: core::cap::Brand['b]) -> u32 { 0u32 }\nfn h() -> u32 {\n    let f = g;\n    0u32\n}\n",
     "3:13: cannot infer the type argument 'b of g"),
    ("forall T. fn apply(x: T, f: closure(T) -> u32) -> u32 {\n    let n: u32 = f;\n    n\n}\n",
     "2:18: type mismatch: closure[Env](T) -> u32 and u32"),
    ("fn f() -> u32 {\n    let items = foreach item of (1u32, 2u32) { (item, 1u32) };\n    items + 1u32\n}\n",
     "3:5: type mismatch: u32 and foreach _ of (u32, u32) => (_, u32)"),
    ("exposed struct Token! { n: u32 }\nfn peek(@t: Token!) -> u32 { t.n }\n"
     "fn f() -> u32 {\n    let g: fn(Token!) -> u32 = peek;\n    0u32\n}\n",
     "4:32: type mismatch: fn(@_: Token!) -> u32 and fn(Token!) -> u32"),
    ("fn rd(&t: u32) -> u32 { t }\nexposed struct H { f: fn(@_: u32) -> u32 }\n"
     "fn main() -> i32 {\n    let h = H.{ f: rd };\n    0i32\n}\n",
     "4:20: type mismatch: fn(&_: u32) -> u32 and fn(@_: u32) -> u32"),
    # A nominal type reads as its last path segment, or as its full path where another reads the same.
    ("exposed struct Error! { n: u32 }\nfn f(e: std::io::Error!) -> Error! { e }\n",
     "2:36: type mismatch: std::io::Error! and "),
    ("fn g(v: (u32, *u8)) -> [u32; 3] { v }\n",
     "1:33: type mismatch: (u32, *u8) and [u32; 3]"),
    ("forall Self. trait P { fn p(x: Self) -> u32; }\nforall 'k. instance P[u32] { fn p(x: u32) -> u32 { x } }\n",
     "2:12: instance of P: parameter 'k needs a binder-free head occurrence"),
    # A trait's name reads as a type's does: in full where a type in the message reads the same.
    (methods("use package::m::Show;\nfn f(x: package::n::Show) -> u32 { Show::show(x) }\n", m=SHOW,
             n="exposed struct Show { v: u32 }\n"),
     "no instance of a::m::Show[a::n::Show]"),
    # The type of a `foreach` item reaches a local bound outside the body.
    ("exposed struct S { a: u32, b: u32 }\nforall T. fn id(x: T) -> T { x }\nfn main() -> i32 {\n"
     "    let s = S.{ a: 7u32, b: 9u32 };\n    let h = id;\n    let parts = foreach f: F of s { h(f) };\n    0i32\n}\n",
     "6:17: the type of foreach item f escapes its lexical scope"),
    ("exposed struct S { a: u32, b: u32 }\nfn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n"
     "    var keep = s.a;\n    let g = |x| x;\n    let parts = foreach f of s { g(f) };\n    0i32\n}\n",
     "6:17: the type of foreach item f escapes its lexical scope"),
    ("fn main() -> i32 {\n    const K: u32 = 1u8;\n    0i32\n}\n", "2:20: const K has type u8, but its declared type is u32"),
    # A type argument nothing in the body determines.
    ("forall T. fn id(x: T) -> T { x }\nfn main() -> i32 {\n    let h = id;\n    0i32\n}\n",
     "3:13: cannot infer the type argument T of id"),
    ("forall T. enum Opt { Some(T), None }\nfn main() -> i32 {\n    let x = Opt::None;\n    0i32\n}\n",
     "3:13: cannot infer the type argument T of Opt"),
    ("forall T. fn mk() -> u32 { 0u32 }\nfn main() -> i32 {\n    mk() as i32\n}\n",
     "3:5: cannot infer the type argument T of mk"),
    ("exposed struct B { x: u32 }\nimpl B { forall T. fn m(self) -> u32 { self.x } }\n"
     "fn main() -> i32 {\n    var b = B.{ x: 1u32 };\n    b.m() as i32\n}\n",
     "5:5: cannot infer the type argument T of m"),
    ("forall 'a. fn f(x: u32) -> u32 { x }\nfn main() -> i32 {\n    let g = f;\n    g(1u32) as i32\n}\n",
     "3:13: cannot infer the type argument 'a of f"),
    # Missing fields, listed in alphabetical order.
    ("exposed struct P { b: u32, a: u32 }\nfn f() -> P { P.{ } }\n", "2:15: missing fields a and b"),
    ("exposed struct P { c: u32, b: u32, d: u32, a: u32 }\nfn f() -> P { P.{ b: 1u32 } }\n", "2:15: missing fields a, c and d"),
    # A type no source writes, which nothing in the body determines.
    ("fn main() -> i32 {\n    let f = |x| 0i32;\n    0i32\n}\n", "2:13: cannot infer the type of closure parameter x"),
    ("forall T. fn id(x: T) -> T { x }\nfn main() -> i32 {\n    let f = |a: u32, @b| id(b);\n    0i32\n}\n",
     "3:13: cannot infer the type of closure parameter b"),
    ("fn main() -> i32 {\n    let f = || std::process::exit(1i32);\n    0i32\n}\n", "2:13: cannot infer the return type of the closure"),
    # An array has at least one element: no literal is empty.
    ("fn main() -> i32 {\n    let a = ([], 1u32);\n    0i32\n}\n", "2:14: an array has at least one element"),
    ("forall T. exposed struct B { v: T }\nfn main() -> i32 {\n    let b = B.{ v: [] };\n    0i32\n}\n",
     "3:20: an array has at least one element"),
    ("fn main() -> i32 {\n    let a: [u8; 1] = [];\n    0i32\n}\n", "2:22: an array has at least one element"),
    # The type of one `foreach` item reaches the body of a sibling that writes the same binder.
    ("exposed struct S { a: u32, b: u32 }\nexposed struct P { c: u8, d: u8 }\nforall T. fn same(x: T, y: T) -> (T, T) { (x, y) }\n"
     "fn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n    let p = P.{ c: 1u8, d: 2u8 };\n"
     "    let first = foreach f: F of s { (f, core::option::Option::None) };\n"
     "    let second = foreach g: F of p {\n        var { a: x, b: y } = first;\n        let (k, o) = x;\n"
     "        (same(o, core::option::Option::Some.(g)), y)\n    };\n    0i32\n}\n",
     "8:18: the type of foreach item g escapes its lexical scope"),
    # A binder never shadows a type parameter or an enclosing binder.
    ("exposed struct S { a: u32, b: u32 }\nforall F. fn f(x: F, s: S) -> F {\n    let t = foreach f: F of s { f };\n    x\n}\n",
     "3:13: foreach binder F shadows another type named F"),
    ("exposed struct S { a: u32, b: u32 }\nfn main() -> i32 {\n    let s = S.{ a: 7u32, b: 9u32 };\n"
     "    let t = foreach f: F of s {\n        let u = foreach g: F of s { g };\n        f\n    };\n    0i32\n}\n",
     "5:17: foreach binder F shadows another type named F"),
    # `Sized` holds of a type with parameters only by the caller's own premise for exactly it or a part of
    # bytes whatever the parameters are, so not of a tuple of `Sized` parameters, and never of a
    # zero-size type.
    ("forall T where Sized[T]. fn need(x: T) -> T { x }\nforall U. fn bad(x: U) -> U { need[U](x) }\n",
     "Sized requires an exact premise"),
    ("forall T where Sized[T]. fn need(x: T) -> T { x }\n"
     "forall U, V where Sized[U], Sized[V]. fn bad(x: (U, V)) -> (U, V) { need(x) }\n", "Sized requires an exact premise"),
    ("forall T where Sized[T]. fn need(x: T) -> T { x }\nfn bad(x: ((), [(); 2])) -> ((), [(); 2]) { need(x) }\n",
     "Sized requires an exact premise"),
    # A zero-size value has no heap block, so no region to split.
    ("use std::owned::Box!;\nfn main() -> i32 {\n    let exists 'r. (tag, region, alloc) = Box!::new(((), ())).bind();\n"
     "    let (fields, parts) = region.split();\n    0i32\n}\n", "Sized requires an exact premise"),
    # Only a `var` is lent `@` or assigned, and a closure holds a copy of what it captures.
    ("exposed struct C { n: u32 }\nimpl C { fn tick(@self) -> u32 { self.n } }\n"
     "fn f() -> u32 { let a = C.{ n: 0u32 }; a.@tick() }\n", "3:40: a is not mutable; a place lent @ must be a `var`"),
    ("exposed struct C { n: u32 }\nfn g(@c: C) -> u32 { c.n }\nfn f(c: C) -> u32 { g(@c) }\n",
     "3:24: c is not mutable; a place lent @ must be a `var`"),
    ("fn f() -> u32 { var a = 1u32; let g = || { a = 2u32; a }; g() }\n", "1:44: a is captured, and a body cannot assign what it captures; assign it outside, lend the closure to the call, or give a closure a place parameter for it"),
    ("exposed struct C { n: u32 }\nimpl C { fn tick(@self) -> u32 { self.n } }\n"
     "fn f() -> u32 { var a = C.{ n: 0u32 }; let g = || a.@tick(); g() }\n", "3:51: a is captured, and a body cannot lend what it captures; lend it outside, lend the closure to the call, or give a closure a place parameter for it"),
    # An `if` without `else` has type ().
    ("fn f(c: bool) -> u32 { if c { 1u32 } }\n", "1:24: an `if` without `else` has type (), but its block has type u32"),
    # A closure type reads as source writes it.
    ("fn apply(f: closure(u32) -> u32) -> u32 { f(1u32) }\nfn d(x: u32) -> u32 { x }\nfn g() -> u32 { apply(d) }\n",
     "type mismatch: fn(u32) -> u32 and closure(u32) -> u32"),
    # A method no visible trait provides names the traits that would.
    ({"a/kur.toml": manifest("a"), "a/lib.kur": "use package::shapes::Square;\nuse package::shapes;\nfn f(s: Square) -> u32 { s.area() }\n",
      "a/shapes.kur": "exposed struct Square { side: u32 }\ntrait Area { fn area(self: Self) -> u32; }\n"
                      "instance Area[Square] { fn area(self: Square) -> u32 { self.side } }\n"},
     "3:26: Square has no method area; the trait Area provides it, import it"),
    # A blanket impl's method names the module to import.
    ({"a/kur.toml": manifest("a"), "a/lib.kur": "use package::shapes::Square;\nfn f(s: Square) -> u32 { s.area() }\n",
      "a/shapes.kur": "exposed struct Square { side: u32 }\ntrait Sided { fn side(self: Self) -> u32; }\n"
                      "instance Sided[Square] { fn side(self: Square) -> u32 { self.side } }\n"
                      "forall S where Sided[S].\nexposed impl S { fn area(self) -> u32 { let n = Sided[S]::side(self); n * n } }\n"},
     "2:26: Square has no method area; it is a method of a blanket impl in a::shapes: import that module"),
    # A closure that captures is passed where it is written; a closure lent & only reads what it captures, and
    # one lent &mut lends a linear capture &mut.
    ('fn f() -> u32 { let n = 3u32; let g = |x: u32| x + n; 0u32 }\n', '1:39: a closure that captures is written where it is passed, as a call argument; it cannot be bound, stored or returned'),
    ('exposed struct Tok! { n: u32 }\nfn each(n: u32, @f: closure(u32) -> ()) { var i = 0u32; while i < n { f(i); i = i + 1u32; } }\nfn look(&f: closure(u32) -> u32) -> u32 { f(1u32) + f(2u32) }\nfn f() -> u32 { var m = 0u32; look(&|i| { m = i; i }) }\n', '4:43: m is captured by a closure lent shared (&), which cannot assign it; lend the closure @'),
    ('exposed struct Tok! { n: u32 }\nfn each(n: u32, @f: closure(u32) -> ()) { var i = 0u32; while i < n { f(i); i = i + 1u32; } }\nfn look(&f: closure(u32) -> u32) -> u32 { f(1u32) + f(2u32) }\nfn f() -> u32 { let t = Tok!.{ n: 0u32 }; each(1u32, @|i| { let k = t.n; }); let { n } = t; n }\n', '4:69: t is captured by a closure lent @, which lends it @; a place lent @ must be a `var`'),
    ('exposed struct Tok! { n: u32 }\nfn each(n: u32, @f: closure(u32) -> ()) { var i = 0u32; while i < n { f(i); i = i + 1u32; } }\nfn look(&f: closure(u32) -> u32) -> u32 { f(1u32) + f(2u32) }\nfn f(&t: Tok!) { each(1u32, @|i| { let k = t.n; }); }\n', '4:44: t is lent shared (&) and cannot be captured by a closure lent @'),
    # A lent closure parameter is only called, or lent on to a call or to a closure lent to one.
    ('fn g(@f: closure(u32) -> u32) -> u32 { let t = f; 0u32 }\n', '1:48: f is a closure lent to this function: it is only called, or lent on to a call'),
    ('fn g(@f: closure(u32) -> u32) -> u32 { let c = f.code; 0u32 }\n', '1:48: f is a closure lent to this function: it is only called, or lent on to a call'),
    ('fn g(@f: closure(u32) -> u32) -> u32 { f = f; 0u32 }\n', 'f is a closure lent to this function'),
    ('fn apply(f: closure(u32) -> u32, x: u32) -> u32 { f(x) }\nfn g(&f: closure(u32) -> u32) -> u32 { apply(|x| f(x), 1u32) }\n', '2:50: f is a closure lent to this function, and only a closure lent to a call can capture it'),
    ('forall T. fn keep(&x: T) -> u32 { 0u32 }\nfn g(&f: closure(u32) -> u32) -> u32 { keep(&f) }\n', '2:40: a lent closure is lent only to a parameter that takes one'),
    ('fn look(&f: closure(u32) -> u32) -> u32 { f(1u32) }\nfn g() -> u32 { let h = look; 0u32 }\n', '2:25: look takes a lent closure, so it is called, not taken as a value'),
)
