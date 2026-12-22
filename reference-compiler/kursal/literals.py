"""Pure scalar-literal contract shared by source lowering and core assertions."""
import math
import re
from fractions import Fraction

from .core import FLOATS, INTEGERS, LITERAL_BITS, Prim

# The least magnitude an f32 rounds to an infinity from, ties to even: halfway between the largest f32,
# (2 - 2^-23) * 2^127, and 2^128.
F32_OVERFLOW = Fraction(2 ** 128 - 2 ** 103)


def valid_literal(ty: Prim, text: str) -> bool:
    if ty.name == "bool":
        return text in ("true", "false")
    if ty.name in FLOATS:
        if re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?", text) is None:
            return False
        try:
            value = float(text)
            if not math.isfinite(value):
                return False
            if ty.name == "f32":
                # Rounded straight to f32, exactly: what is below the midpoint between the largest f32
                # and the next is finite. Through a double, a decimal just under it would round to it,
                # then to an infinity.
                return abs(Fraction(text)) < F32_OVERFLOW
            return True
        except (ValueError, OverflowError):
            return False
    if ty.name not in INTEGERS or re.fullmatch(r"0|-?[1-9][0-9]*", text) is None:
        return False
    try:
        value = int(text, 10)
    except ValueError:
        return False
    bits = LITERAL_BITS[ty.name]
    if ty.name.startswith("i"):
        return -(1 << (bits - 1)) <= value < 1 << (bits - 1)
    return 0 <= value < 1 << bits
