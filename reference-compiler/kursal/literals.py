"""Pure scalar-literal contract shared by source lowering and core assertions."""
import math
import re

from .core import FLOATS, INTEGERS, LITERAL_BITS, Prim

# The least magnitude an f32 rounds to an infinity from, ties to even: halfway between the largest f32,
# (2 - 2^-23) * 2^127, and 2^128. It is an integer of 39 digits.
F32_OVERFLOW = 2 ** 128 - 2 ** 103


def below_f32_overflow(text: str) -> bool:
    """Whether the decimal `text`, which `valid_literal`'s pattern accepts, is below `F32_OVERFLOW` in
    magnitude, exactly, reading no more of its digits than the 39 of the integer part that decide it: a
    literal may have more digits than Python converts to an `int` at once."""
    match = re.fullmatch(r"[+-]?([0-9]*)(?:\.([0-9]*))?(?:[eE]([+-]?)([0-9]+))?", text)
    assert match is not None
    parts: list[str] = [part or "" for part in match.groups()]
    whole, fraction, sign, exponent = parts[0], parts[1], parts[2], parts[3] or "0"
    digits = (whole + fraction).lstrip("0")
    if not digits:
        return True
    # The value is `digits` times 10^shift, and 10^(places - 1) <= it < 10^places. An exponent past any
    # number of digits a literal can have is as good as any other there.
    exponent = exponent.lstrip("0") or "0"
    shift = (-1 if sign == "-" else 1) * (10 ** 18 if len(exponent) > 18 else int(exponent)) - len(fraction)
    places = len(digits) + shift
    if places != 39:
        return places < 39
    # 39 digits before the point: those 39 decide it, as the overflow is an integer.
    return int((digits + "0" * 39)[:39]) < F32_OVERFLOW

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
                return below_f32_overflow(text)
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
