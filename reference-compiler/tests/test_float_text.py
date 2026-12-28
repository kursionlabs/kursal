"""Floats at run time: `as` between numbers, `core::num`'s float functions, and `core::fmt`'s shortest
round-trip formatting, checked against Python's `repr` (itself the shortest round trip), and
`core::parse`'s float instances, read back from what is formatted and checked against exact rounding."""

import random
import struct
import unittest
from decimal import Decimal
from fractions import Fraction

from tests import test_std_runtime


def layout(digits: str, point: int) -> str:
    """The positive decimal 0.DIGITS * 10^point as `core::fmt` lays it out (ECMAScript's
    `Number::toString`, with a bare exponent)."""
    n = len(digits)
    if n <= point <= 21:
        return digits + "0" * (point - n)
    if 0 < point <= 21:
        return digits[:point] + "." + digits[point:]
    if -6 < point <= 0:
        return "0." + "0" * -point + digits
    return digits[0] + ("." + digits[1:] if n > 1 else "") + "e" + str(point - 1)


def decompose(value: Decimal) -> tuple[str, int]:
    """The significant digits of a positive decimal, and where its point goes."""
    _, ds, exp = value.normalize().as_tuple()
    assert isinstance(exp, int)
    digits = "".join(map(str, ds))
    return digits, exp + len(digits)


def special(text: str, negative: bool) -> str:
    return ("-" if negative else "") + text


def expected_f64(bits: int) -> str:
    x = struct.unpack("<d", struct.pack("<Q", bits))[0]
    negative = bits >> 63 == 1
    if x != x:
        return "NaN"
    if abs(x) == float("inf"):
        return special("inf", negative)
    if x == 0:
        return special("0", negative)
    return special(layout(*decompose(Decimal(repr(abs(x))))), negative)


def f32_value(bits: int) -> float:
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def nearest_f32(q: Fraction) -> int:
    """The bits of the `f32` nearest the positive rational `q`, ties to even; 0x7f800000 past the
    largest."""
    lo, hi = 0, 0x7F800000
    while hi - lo > 1:                     # the largest f32 not above q
        mid = (lo + hi) // 2
        if Fraction(f32_value(mid)) <= q:
            lo = mid
        else:
            hi = mid
    below, above = Fraction(f32_value(lo)), (Fraction(f32_value(hi)) if hi < 0x7F800000 else None)
    if above is None:
        top = Fraction(f32_value(0x7F7FFFFF))
        # Half an ulp past the largest (2^128 - 2^103) rounds to infinity, as IEEE 754 says.
        return lo if q - top < (Fraction(2) ** 103) else 0x7F800000
    if q - below != above - q:
        return lo if q - below < above - q else hi
    return lo if lo % 2 == 0 else hi


def expected_f32(bits: int) -> str:
    """The shortest decimal that rounds to the `f32` of `bits`, and of those the nearest."""
    x = f32_value(bits)
    negative = bits >> 31 == 1
    if x != x:
        return "NaN"
    if abs(x) == float("inf"):
        return special("inf", negative)
    if x == 0:
        return special("0", negative)
    magnitude = bits & 0x7FFFFFFF
    v = Fraction(abs(x))
    for precision in range(1, 10):
        _, ds, exp = Decimal(f"{abs(x):.{precision - 1}e}").as_tuple()
        assert isinstance(exp, int)
        m = int("".join(map(str, ds)))
        fits = [(abs(Fraction(c) * Fraction(10) ** exp - v), c % 2, c) for c in (m - 1, m, m + 1)
                if c > 0 and nearest_f32(Fraction(c) * Fraction(10) ** exp) == magnitude]
        if fits:
            c = min(fits)[2]
            return special(layout(*decompose(Decimal(c).scaleb(exp))), negative)
    raise AssertionError(hex(bits))


# A program that prints `d BITS TEXT` for many doubles and `f BITS TEXT` for many floats, TEXT being
# `{x}`, and reads every TEXT back through `parse_all` as the same type, counting those that do not give the
# same bits.
FORMAT_PROGRAM = '''
use std::buffer::Buffer!;
use std::fmt::Write; use std::fmt::writers;
use std::io::stdout;
use std::option::Result;
use std::parse::{ParseError, parse_all};

// TEXT read back as an `f64`: 0 when it gives `bits` again (some NaN for a NaN), else 1.
fn misread(text: Buffer!, bits: u64) -> u32 {
    var exists 'b. (tag, bytes, open) = text.bind();
    let parsed: Result[f64, ParseError] = parse_all(&tag, bytes.as_str());
    open.discharge(tag).dispose();
    let same = match parsed {
        Ok(x) => x.to_bits() == bits || x.is_nan() && f64::from_bits(bits).is_nan(),
        Err(_e) => false,
    };
    if same { 0u32 } else { 1u32 }
}

// TEXT read back as an `f32`, as `misread`.
fn misread_single(text: Buffer!, bits: u32) -> u32 {
    var exists 'b. (tag, bytes, open) = text.bind();
    let parsed: Result[f32, ParseError] = parse_all(&tag, bytes.as_str());
    open.discharge(tag).dispose();
    let same = match parsed {
        Ok(y) => y.to_bits() == bits || y.is_nan() && f32::from_bits(bits).is_nan(),
        Err(_e) => false,
    };
    if same { 0u32 } else { 1u32 }
}

fn double(out: Buffer!, bits: u64) -> (Buffer!, u32) {
    let x = f64::from_bits(bits);
    (out.put(Buffer!::new().writef(f"d {bits} {x}\\n")), misread(Buffer!::new().writef(f"{x}"), bits))
}

fn single(out: Buffer!, bits: u32) -> (Buffer!, u32) {
    let x = f32::from_bits(bits);
    (out.put(Buffer!::new().writef(f"f {bits} {x}\\n")), misread_single(Buffer!::new().writef(f"{x}"), bits))
}

fn parsed(text: Buffer!) -> f64 {
    var exists 'b. (tag, bytes, open) = text.bind();
    let x: Result[f64, ParseError] = parse_all(&tag, bytes.as_str());
    open.discharge(tag).dispose();
    match x {
        Ok(x) => x,
        Err(_e) => 0.0,
    }
}

fn main() -> i32 {
    var out = Buffer!::new();
    var bad = 0u32;
    // Every binade's smallest, next, middle and largest, both signs.
    var e = 0u64;
    while e < 2048u64 {
        let fractions = (0u64, 1u64, 2251799813685248u64, 4503599627370495u64);
        let (o1, b1) = double(out, (e << 52u64) | fractions.0);
        let (o2, b2) = double(o1, (e << 52u64) | fractions.1);
        let (o3, b3) = double(o2, (e << 52u64) | fractions.2);
        let (o4, b4) = double(o3, (e << 52u64) | fractions.3 | 9223372036854775808u64);
        out = o4;
        bad = bad + b1 + b2 + b3 + b4;
        e = e + 1u64;
    }
    var e32 = 0u32;
    while e32 < 256u32 {
        let (o1, b1) = single(out, (e32 << 23u32));
        let (o2, b2) = single(o1, (e32 << 23u32) | 1u32);
        let (o3, b3) = single(o2, (e32 << 23u32) | 4194304u32);
        let (o4, b4) = single(o3, (e32 << 23u32) | 8388607u32 | 2147483648u32);
        out = o4;
        bad = bad + b1 + b2 + b3 + b4;
        e32 = e32 + 1u32;
    }
    // Powers of ten and their neighbours, and the halves between them.
    var k = -330i32;
    while k <= 310i32 {
        let ten = parsed(Buffer!::new().writef(f"1e{k}"));
        let five = parsed(Buffer!::new().writef(f"5e{k}"));
        let bits = ten.to_bits();
        let (o1, b1) = double(out, bits);
        let (o2, b2) = double(o1, bits + 1u64);
        let (o3, b3) = double(o2, bits - 1u64);
        let (o4, b4) = double(o3, five.to_bits());
        let single_bits = ten.to_f32().to_bits();
        let (o5, b5) = single(o4, single_bits);
        let (o6, b6) = single(o5, single_bits + 1u32);
        let (o7, b7) = single(o6, single_bits - 1u32);
        out = o7;
        bad = bad + b1 + b2 + b3 + b4 + b5 + b6 + b7;
        k = k + 1i32;
    }
    // Small integers, and around 2^53 and 2^24.
    var n = 0u64;
    while n < 1100u64 {
        let (o1, b1) = double(out, (n as f64).to_bits());
        let (o2, b2) = double(o1, ((9007199254740992u64 + n) as f64).to_bits());
        let (o3, b3) = single(o2, (n as f32).to_bits());
        let (o4, b4) = single(o3, ((16777216u64 + n) as f32).to_bits());
        out = o4;
        bad = bad + b1 + b2 + b3 + b4;
        n = n + 1u64;
    }
    // Bit patterns from xorshift64.
    var state = 88172645463325252u64;
    var i = 0u32;
    while i < 30000u32 {
        state = state ^ (state << 13u64);
        state = state ^ (state >> 7u64);
        state = state ^ (state << 17u64);
        let (o1, b1) = double(out, state);
        let (o2, b2) = single(o1, (state >> 32u64) as u32);
        out = o2;
        bad = bad + b1 + b2;
        i = i + 1u32;
    }
    stdout().put(out.put(Buffer!::new().writef(f"misread {bad}\\n"))).dispose().ignore();
    0i32
}
'''


# A program that reads lines `d TEXT` and `f TEXT` and prints, for each, the bits of the `f64` or `f32`
# that `parse_all` reads from TEXT, or 2^64 - 1 for an error.
PARSE_PROGRAM = '''
use std::buffer::Buffer!;
use std::cap::Read;
use std::cursor::Cursor;
use std::fmt::Write; use std::fmt::writers;
use std::io::{stdin, stdout};
use std::option::{Option, Result};
use std::parse::{ParseError, parse_all};
use std::process::trap;
use std::str::Str;

forall C, 'k where Read[C -> 'k].
fn bits(&cx: C, line: Str['k]) -> u64 {
    let text = line.skip(2usize);
    if line.byte_or_zero(&cx, 0usize) == b'd' {
        let r: Result[f64, ParseError] = parse_all(&cx, text);
        match r { Ok(x) => x.to_bits(), Err(_e) => 18446744073709551615u64 }
    } else {
        let r: Result[f32, ParseError] = parse_all(&cx, text);
        match r { Ok(x) => x.to_bits() as u64, Err(_e) => 18446744073709551615u64 }
    }
}

fn main() -> i32 {
    let input = match stdin().read_to_end() { Result::Ok(t) => t, Result::Err(_e) => trap() };
    var exists 'b. (tag, bytes, open) = input.bind();
    var lines = Cursor::new(bytes.as_str());
    var out = Buffer!::new();
    var reading = true;
    while reading {
        let unit = match lines.@line(&tag) {
            None => {
                reading = false;
            },
            Some(line) => {
                out = out.put(bits(&tag, line)).put("\\n");
            },
        };
    }
    open.discharge(tag).dispose();
    stdout().put(out).dispose().ignore();
    0i32
}
'''


def exact_decimal(q: Fraction) -> str:
    """The positive dyadic rational `q` as a decimal, every digit of it."""
    num, den = q.numerator, q.denominator
    shift = den.bit_length() - 1
    assert den == 1 << shift
    digits = str(num * 5 ** shift)
    if shift == 0:
        return digits
    digits = digits.rjust(shift + 1, "0")
    return digits[:-shift] + "." + digits[-shift:]


def f64_value(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def hard_decimals(rng: random.Random) -> list[str]:
    """Decimals that are hard to round: exactly halfway between two floats of a width and just either side,
    long ones, and the edges of the subnormals and of the largest float."""
    texts = []

    def around(mid: Fraction) -> None:
        text = exact_decimal(mid)
        point = text if "." in text else text + "."
        texts.append(text)
        texts.append(point + "0000000000000000000000001")     # just above
        if text[-1] != "0":                                    # just below: the last digit lowered, nines after
            texts.append(point[:-1] + str(int(text[-1]) - 1) + "999999999" if "." in text
                         else text[:-1] + str(int(text[-1]) - 1) + ".999999999")

    for _ in range(300):
        bits = rng.choice([rng.getrandbits(63) % 0x7FEFFFFFFFFFFFFF, rng.getrandbits(52), 0x10000000000000 + rng.getrandbits(8)])
        around((Fraction(f64_value(bits)) + Fraction(f64_value(bits + 1))) / 2)
    for _ in range(200):
        bits = rng.getrandbits(31) % 0x7F7FFFFF
        around((Fraction(f32_value(bits)) + Fraction(f32_value(bits + 1))) / 2)
    around(Fraction(f64_value(0x7FEFFFFFFFFFFFFF)) + Fraction(2) ** 970)   # halfway to 2^1024
    around(Fraction(f32_value(0x7F7FFFFF)) + Fraction(2) ** 103)
    around(Fraction(2) ** -1075)                                         # halfway to the smallest
    around(Fraction(2) ** -150)
    for _ in range(300):
        digits = "".join(rng.choice("0123456789") for _ in range(rng.randint(1, 30)))
        frac = "".join(rng.choice("0123456789") for _ in range(rng.randint(0, 30)))
        text = digits + ("." + frac if frac else "")
        if rng.random() < 0.7:
            text += f"e{rng.randint(-360, 330)}"
        texts.append(text)
    for _ in range(20):
        texts.append("".join(rng.choice("0123456789") for _ in range(rng.randint(700, 1300))) + f"e{rng.randint(-1500, 0)}")
    texts += ["0", "0.000", "0e999999", "1" + "0" * 400 + "e-400", "0." + "0" * 400 + "1e400", "9" * 25,
              "4.9406564584124654e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
              "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
              "2.2250738585072011e-308", "2.2250738585072012e-308", "9007199254740993", "123456789012345678901234567890"]
    return texts


def expected_bits(kind: str, text: str) -> int:
    """The bits of the float nearest TEXT, ties to even, as Python's correctly rounded `float` and the
    exact `nearest_f32` give them."""
    negative = text.startswith("-")
    if kind == "d":
        return struct.unpack("<Q", struct.pack("<d", float(text)))[0]
    q = Fraction(text.lstrip("-"))
    magnitude = 0 if q == 0 else nearest_f32(q)
    return magnitude | (0x80000000 if negative else 0)


class FloatTextTests(unittest.TestCase):
    run_program = test_std_runtime.StdRuntimeTests.run_program
    expect = test_std_runtime.StdRuntimeTests.expect

    def test_shortest_round_trip_matches_python(self):
        result = self.run_program(FORMAT_PROGRAM)
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        lines = result.stdout.splitlines()
        self.assertEqual(lines[-1], "misread 0")
        checked = {"d": 0, "f": 0}
        mismatches = []
        for line in lines[:-1]:
            kind, bits, text = line.split(" ")
            want = expected_f64(int(bits)) if kind == "d" else expected_f32(int(bits))
            checked[kind] += 1
            if text != want:
                mismatches.append((kind, hex(int(bits)), text, want))
        self.assertEqual(mismatches[:10], [])
        self.assertGreater(checked["d"], 40000)
        self.assertGreater(checked["f"], 35000)

    def test_parsing_rounds_correctly(self):
        """`Parse[f64]` and `Parse[f32]` give the float nearest the decimal, ties to even, on halfway cases
        and their neighbours, long and extreme decimals, and random ones: each width rounded once."""
        texts = hard_decimals(random.Random(11))
        texts += ["-" + t for t in texts[::7]]
        cases = [(kind, text) for text in texts for kind in ("d", "f")]
        result = self.run_program(PARSE_PROGRAM, stdin="".join(f"{kind} {text}\n" for kind, text in cases))
        self.assertEqual(result.returncode, 0, result.stderr[:500])
        got = result.stdout.splitlines()
        self.assertEqual(len(got), len(cases))
        wrong = [(kind, text[:60], int(bits), expected_bits(kind, text))
                 for (kind, text), bits in zip(cases, got) if int(bits) != expected_bits(kind, text)]
        self.assertEqual(wrong[:10], [])

    def test_python_model_of_the_layout(self):
        # The cases the module notes of `core::fmt` give.
        cases = {0x4004000000000000: "2.5", 0x3FB999999999999A: "0.1", 0x3FD3333333333334: "0.30000000000000004",
                 0x4059000000000000: "100", 0x444B1AE4D6E2EF50: "1e21", 0x4415AF1D78B58C40: "100000000000000000000",
                 0x3EB0C6F7A0B5ED8D: "0.000001", 0x3E7AD7F29ABCAF48: "1e-7", 0x0000000000000001: "5e-324",
                 0x8000000000000000: "-0", 0x7FF0000000000000: "inf", 0xFFF0000000000000: "-inf",
                 0x7FF8000000000000: "NaN", 0x7FEFFFFFFFFFFFFF: "1.7976931348623157e308"}
        for bits, text in cases.items():
            with self.subTest(bits=hex(bits)):
                self.assertEqual(expected_f64(bits), text)
        self.assertEqual(expected_f32(0x3DCCCCCD), "0.1")
        self.assertEqual(expected_f32(0x7F7FFFFF), "3.4028235e38")
        self.assertEqual(expected_f32(0x00000001), "1e-45")
        rng = random.Random(7)
        for _ in range(200):
            bits = rng.getrandbits(32)
            text = expected_f32(bits)
            if text not in ("NaN", "inf", "-inf"):
                self.assertEqual(struct.unpack("<I", struct.pack("<f", float(text)))[0], bits)

    def test_interpolation_and_writers(self):
        self.expect('''use std::io::printf;

            use std::buffer::Buffer!;
            use std::io::stdout;
            fn main() -> i32 {
                let x = 2.5f64;
                let y = 0.1f32;
                let z = 0.1f64 + 0.2f64;
                let (nan, low, zero, big, tiny) = (f64::NAN, f64::NEG_INFINITY, -0.0f64, f32::MAX, f64::MIN_POSITIVE);
                printf(f"{x} {y} {z} {nan} {low} {zero} {big} {tiny}");
                0i32
            }''', stdout="2.5 0.1 0.30000000000000004 NaN -inf -0 3.4028235e38 2.2250738585072014e-308")

    def test_number_functions(self):
        self.expect('''use std::io::printf;

            use std::buffer::Buffer!;
            use std::io::stdout;
            use std::option::Option;
            fn checked(x: f64) -> i64 {
                match x.to_i64_checked() { Option::Some(v) => v, Option::None => 42i64 }
            }
            fn main() -> i32 {
                let a = (2.5f64.trunc(), (-2.5f64).trunc(), (-0.5f64).trunc(), 2.5f64.floor(), (-2.5f64).floor());
                let b = (2.5f64.ceil(), (-2.5f64).ceil(), (-0.5f64).ceil(), 2.5f64.round(), (-2.5f64).round());
                let c = (0.49999999999999994f64.round(), (-0.4f64).round(), 4503599627370497.0f64.floor(), f64::INFINITY.floor());
                let d = (1.5f32.round(), (-1.5f32).floor(), 0.7f32.trunc(), 8388609.0f32.ceil());
                let e = (f64::NAN.is_nan(), f64::INFINITY.is_infinite(), f64::MAX.is_finite(), f64::NAN.is_finite(),
                         (-0.0f64).is_sign_negative(), (-3.0f64).abs(), 3.0f64.copysign(-0.0f64));
                let f = (checked(-9223372036854775808.0f64), checked(9223372036854775808.0f64), checked(f64::NAN),
                         checked(-2.9f64), (f64::NAN as i64), (f64::INFINITY as u32), (f64::NEG_INFINITY as i8));
                let g = (f64::EPSILON == f64::from_bits(4372995238176751616u64), f64::MIN == -f64::MAX,
                         f32::EPSILON == f32::from_bits(872415232u32), f32::MIN_POSITIVE == f32::from_bits(8388608u32),
                         2.5f64.to_bits(), f64::from_bits(4612811918334230528u64), 1.0f32.to_bits());
                printf(f"{a.0} {a.1} {a.2} {a.3} {a.4}|{b.0} {b.1} {b.2} {b.3} {b.4}|{c.0} {c.1} {c.2} {c.3}|");
                printf(f"{d.0} {d.1} {d.2} {d.3}|{e.0} {e.1} {e.2} {e.3} {e.4} {e.5} {e.6}|");
                printf(f"{f.0} {f.1} {f.2} {f.3} {f.4} {f.5} {f.6}|{g.0} {g.1} {g.2} {g.3} {g.4} {g.5} {g.6}");
                0i32
            }''', stdout="2 -2 -0 2 -3|3 -2 -0 3 -3|0 -0 4503599627370497 inf|"
                         "2 -2 0 8388609|true true true false true 3 -3|"
                         "-9223372036854775808 42 42 -2 0 4294967295 -128|"
                         "true true true true 4612811918334230528 2.5 1065353216")

    def test_square_root(self):
        # Correctly rounded, through the `sqrt` builtin: -0.0 for -0.0, a NaN below zero and for a NaN.
        self.expect('''use std::io::printf;

            use std::io::stdout;
            fn main() -> i32 {
                let a = (2.0f64.sqrt(), 2.0f64.sqrt().to_bits(), 16.0f64.sqrt(), 1e-300f64.sqrt(), 0.5f64.sqrt());
                let b = (0.0f64.sqrt(), (-0.0f64).sqrt(), (-1.0f64).sqrt().is_nan(), f64::NAN.sqrt().is_nan(), f64::INFINITY.sqrt());
                let c = (2.0f32.sqrt(), 2.0f32.sqrt().to_bits(), 16.0f32.sqrt(), (-0.0f32).sqrt(), (-4.0f32).sqrt().is_nan());
                printf(f"{a.0} {a.1} {a.2} {a.3} {a.4}|{b.0} {b.1} {b.2} {b.3} {b.4}|{c.0} {c.1} {c.2} {c.3} {c.4}");
                0i32
            }''', stdout="1.4142135623730951 4609047870845172685 4 1e-150 0.7071067811865476|0 -0 true true inf|"
                         "1.4142135 1068827891 4 -0 true")


    def test_negation(self):
        # A minus flips the sign bit and nothing else, a NaN's and a zero's included: IEEE negation.
        self.expect('''use std::io::printf;

            fn flip(x: f64) -> f64 { -x }
            fn flip32(x: f32) -> f32 { -x }
            fn main() -> i32 {
                let a = (flip(f64::NAN).to_bits(), flip(flip(f64::NAN)).to_bits(), flip(0.0f64), flip(-0.0f64), flip(1.5f64));
                let b = (flip32(f32::NAN).to_bits(), flip32(0.0f32), flip32(2.5f32));
                printf(f"{a.0} {a.1} {a.2} {a.3} {a.4}|{b.0} {b.1} {b.2}");
                0i32
            }''', stdout="18444492273895866368 9221120237041090560 -0 0 -1.5|4290772992 -0 -2.5")

if __name__ == "__main__":
    unittest.main()
