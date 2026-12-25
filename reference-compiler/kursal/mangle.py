"""Symbol names in the Itanium `_ZN...E` nested-name form (`kurs::path::h<hash>`, as `c++filt`
shows them), where the hash is of the specialization's logical identity.

This is a codegen convention, not a C++ ABI or a stable linking contract.
`type_key` normalizes bound names; nominal names and free brands remain distinct. A
specialization's type arguments are keyed `unbranded`, so code made for them does not depend on
their brands.
"""
from __future__ import annotations

import hashlib
import re
from collections.abc import Callable
from typing import Sequence

from . import core as C
from .types import children, map_children


def encode(parts: tuple[str, ...]) -> str:
    """Length framing avoids ambiguity without recursively escaping nested keys."""
    return "".join(f"{len(part)}:{part}" for part in parts)


BRAND = C.permanent(C.Skolem("_"))
_UNBRANDED: dict[C.Type, C.Type] = C.compilation_cache({})


def unbranded(ty: C.Type) -> C.Type:
    """`ty` with every brand, free or bound, written as the one brand `_`.

    A brand has no representation, and coherence never tells two instance heads apart by brands
    alone, so specializations whose type arguments differ only in brands make the same C. Each part is
    rewritten once, and parts the type shares stay shared."""
    if isinstance(ty, C.Skolem):
        return BRAND
    found = _UNBRANDED.get(ty)
    if found is None:
        found = _UNBRANDED[ty] = map_children(ty, unbranded)
    return found


def _parts(ty: C.Type, scope: tuple[str, ...], key: Callable[[C.Type, tuple[str, ...]], str]) -> tuple[str, ...]:
    """The parts of `ty`'s key in `scope`, its children keyed by `key`."""
    def bound(name: str) -> str:
        return str(scope[::-1].index(name))

    match ty:
        case C.Skolem(label=n):
            return ("bound-brand", bound(n)) if n in scope else ("brand", n)
        case C.Named(name=n, args=()) if n in scope:
            return ("bound-type", bound(n))
        case C.Named(name=n, args=args):
            return ("named", n, *(key(t, scope) for t in args))
        case C.Prim(name=n):
            return ("prim", n)
        case C.Never():
            return ("never",)
        case C.Tuple(elems=elems):
            return ("tuple", *(key(t, scope) for t in elems))
        case C.Struct(fields=fields) | C.Enum(variants=fields):
            return (type(ty).__name__, *(encode((n, key(t, scope))) for n, t in fields))
        case C.Array(elem=t, length=n):
            return ("array", str(n), key(t, scope))
        case C.Ptr(inner=t) | C.NonNull(inner=t) | C.Brand(brand=t) | C.Obligation(inner=t) | C.Ownership(inner=t):
            return (type(ty).__name__, key(t, scope))
        case C.Exists(binders=names, body=t):
            return ("exists", str(len(names)), key(t, scope + names))
        case C.Foreach():
            return ("foreach", str(ty.indirect), key(ty.source, scope), key(ty.body, (*scope, ty.binder)))
        case C.Fn():
            return ("fn", str(ty.unsafe), encode(tuple(map(str, sorted(ty.places)))),
                    encode(tuple(map(str, sorted(ty.shared)))),
                    encode(tuple(key(t, scope) for t in ty.params)), key(ty.ret, scope))
    raise TypeError(f"cannot mangle type {ty!r}")


# Each part of a type in a scope, numbered by what its key says: parts with the same number have the
# same key. A part's number is found from its children's, so each part is numbered once.
_NUMBERS: dict[tuple[C.Type, tuple[str, ...]], str] = C.compilation_cache({})
_NUMBERED: dict[tuple[str, ...], str] = C.compilation_cache({})


def _number(ty: C.Type, scope: tuple[str, ...]) -> str:
    found = _NUMBERS.get((ty, scope))
    if found is None:
        parts = _parts(ty, scope, _number)
        found = _NUMBERED.setdefault(parts, str(len(_NUMBERED)))
        _NUMBERS[ty, scope] = found
    return found


def type_key(ty: C.Type, scope: tuple[str, ...] = ()) -> str:
    """`ty`'s key in `scope`, the binders around it: its parts length-framed (`encode`), bound names by
    their binders. A part with children whose key is written earlier in the same key is written
    `ref n` instead, `n` counting such parts as their keys end, as the Itanium ABI's substitutions do:
    a type that shares its parts has a key no longer than its distinct parts, and a type that repeats
    none has the key of its parts written out."""
    written: dict[str, int] = {}

    def key(t: C.Type, scope: tuple[str, ...]) -> str:
        number = _number(t, scope)
        if number in written:
            return encode(("ref", str(written[number])))
        parts = _parts(t, scope, key)
        if children(t):
            written[number] = len(written)
        return encode(parts)
    return key(ty, scope)


_ARGUMENT_KEYS: dict[C.Type, str] = C.compilation_cache({})


def argument_key(ty: C.Type) -> str:
    """The whole key of a specialization's type argument `ty`, its brands unwritten (`unbranded`): an
    argument's key is found once, though a specialization is requested at each call."""
    found = _ARGUMENT_KEYS.get(ty)
    if found is None:
        found = _ARGUMENT_KEYS[ty] = type_key(unbranded(ty))
    return found


def signature_key(params: Sequence[C.Param], ty: C.Fn) -> str:
    """A generic function's signature `ty`, its parameters `params` bound, so renaming them keeps the key."""
    return encode((encode(tuple(p.kind for p in params)), type_key(ty, tuple(p.name for p in params))))


def path_segments(name: str) -> tuple[str, ...]:
    """Decode linker segments for display, then escape bytes into C identifiers."""
    parts = []
    for part in name.split("::"):
        if re.fullmatch(r"[md](?:[0-9a-f]{2})+", part):
            try:
                part = bytes.fromhex(part[1:]).decode()
            except ValueError:
                pass
        # Escape underscores too, so punctuation cannot alias literal escapes.
        parts.append("".join(chr(b) if 48 <= b <= 57 or 65 <= b <= 90 or 97 <= b <= 122
                             else f"_{b:02x}" for b in part.encode()) or "_empty")
    return tuple(parts)


def mangle(path: tuple[str, ...], identity: str, salt: int = 0) -> str:
    digest = hashlib.sha256(encode(("kurs", identity, str(salt))).encode()).hexdigest()[:16]
    parts = ("kurs", *path, "h" + digest)
    return "_ZN" + "".join(f"{len(p)}{p}" for p in parts) + "E"
