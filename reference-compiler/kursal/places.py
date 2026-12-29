"""How a function's places are read: the type stored at a path, the type it is read at through the views
open above it, whether a type is Copy, and whether a path holds nothing linear. The planner (`PlaceFlow`)
proposes each block's place contract and the checker verifies it; both interpret places by these rules."""

from __future__ import annotations

from collections.abc import Set
from dataclasses import dataclass, field
from typing import Never as NoReturn, Optional

from .core import Closure, Enum, Exists, closure_fields, Kind, ModuleId, Skolem, Struct, Tuple, Type, ancestor_in, overlap, prefix, root_of
from .sexpr import KursError, Position
from .types import Types, subst


class CheckError(KursError):
    pass


def segments(path: str) -> list[str]:
    return path.split(".")


def canonical_tuple_index(segment: str, arity: int) -> Optional[int]:
    """Resolve a bounded decimal tuple component without parsing huge atoms."""
    if (arity == 0 or not segment.isascii() or not segment.isdecimal()
            or len(segment) > 1 and segment[0] == "0"):
        return None
    largest = str(arity - 1)
    if len(segment) > len(largest) or len(segment) == len(largest) and segment > largest:
        return None
    return int(segment)


@dataclass
class Places:
    """P = (Z, K, O): empty paths, known variants, opened views."""
    empty: set[str] = field(default_factory=set)
    known: dict[str, str] = field(default_factory=dict)
    opened: dict[str, tuple[str, ...]] = field(default_factory=dict)

    def copy(self) -> Places:
        return Places(set(self.empty), dict(self.known), dict(self.opened))

    def covered(self, path: str) -> bool:
        return ancestor_in(self.empty, path)

    def full(self, path: str) -> bool:
        return not any(overlap(z, path) for z in self.empty)

    def forget(self, path: str, keep_own_view: bool = True) -> None:
        self.known = {q: v for q, v in self.known.items() if not prefix(path, q)}
        self.opened = {q: b for q, b in self.opened.items() if not prefix(path, q) or (keep_own_view and q == path)}

    def forget_roots(self, roots: Set[str]) -> None:
        """Empties each of `roots`, none of which has a view opened at or below it, and forgets what is known
        below them: `empty` and `forget` for each, in one pass over the state."""
        self.empty = {p for p in self.empty if root_of(p) not in roots} | roots
        self.known = {q: v for q, v in self.known.items() if root_of(q) not in roots}

    def keep_opened(self, wanted: dict[str, tuple[str, ...]]) -> None:
        """Retain views only when all their opened ancestors are retained too."""
        self.opened = {p: b for p, b in wanted.items()
                       if all(q in wanted for q in self.opened if q != p and prefix(q, p))}


class PlaceRules:
    """The place state of the function being planned or checked, and the rules for reading it: its roots'
    types, what is empty, known and opened (`places`), its parameters' kinds and its module."""

    def __init__(self, types: Types) -> None:
        self.types = types
        self.where = ""
        self.module: Optional[ModuleId] = None
        self.kinds: dict[str, Kind] = {}
        self.roots: dict[str, Type] = {}
        self.places = Places()

    def fail(self, message: str, pos: Optional[Position] = None) -> NoReturn:
        raise CheckError(f"{self.where}: {message}", pos)

    def copy_type(self, ty: Type) -> bool:
        return self.types.is_copy(ty, self.kinds)

    def path_type(self, path: str) -> Type:
        return self.view(path, self.storage_type(path))

    def storage_type(self, path: str) -> Type:
        """The final slot's stored type, applying views only to its ancestors."""
        parts = segments(path)
        if parts[0] not in self.roots:
            self.fail("place_function")
        ty, sofar = self.roots[parts[0]], parts[0]
        for seg in parts[1:]:
            ty = self.view(sofar, ty)
            match self.types.shape(ty, self.module):
                case Enum(variants=variants):
                    if self.places.known.get(sofar) != seg:
                        self.fail("known")
                    component = dict(variants).get(seg)
                case Tuple(elems=elems):
                    index = canonical_tuple_index(seg, len(elems))
                    component = elems[index] if index is not None else None
                case Struct(fields=fields):
                    component = dict(fields).get(seg)
                case Closure() as closure:
                    component = dict(closure_fields(closure)).get(seg)
                case _:
                    component = None
            if component is None:
                self.fail("names_component")
            sofar = f"{sofar}.{seg}"
            ty = component
        return ty

    def view(self, path: str, ty: Type) -> Type:
        brands = self.places.opened.get(path)
        if brands is None:
            return ty
        if not isinstance(ty, Exists):
            self.fail("opened_view_requires_existential")
        return subst(ty.body, {b: Skolem(c) for b, c in zip(ty.binders, brands)})

    def no_linear(self, path: str, ty: Type) -> bool:
        """Whether p may be discarded; ty is its stored type, before its own view."""
        if self.copy_type(ty) or self.places.covered(path):
            return True
        if path in self.places.opened:
            return self.no_linear_parts(path, self.view(path, ty))
        return self.no_linear_parts(path, ty)

    def no_linear_parts(self, path: str, ty: Type) -> bool:
        if self.copy_type(ty):
            return True
        decomposed = any(prefix(path, z) and z != path for z in self.places.empty)
        if not decomposed and path not in self.places.known:
            # A full non-Copy value cannot be discarded, irrespective of shape.
            # In particular, abstract parameters have no nominal body to unfold.
            return False
        match self.types.shape(ty, self.module):
            case Enum(variants=variants) if path in self.places.known:
                variant = self.places.known[path]
                return self.no_linear(f"{path}.{variant}", dict(variants)[variant])
            case Struct(fields=rows) if decomposed:
                pass
            case Closure() as closure if decomposed:
                rows = closure_fields(closure)
            case Tuple(elems=elems) if decomposed:
                rows = tuple((str(i), e) for i, e in enumerate(elems))
            case _:
                return False
        return all(self.no_linear(f"{path}.{n}", f) for n, f in rows)
