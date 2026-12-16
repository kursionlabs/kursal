"""At most one instance head matches any fully specified trait application.

Compare full heads, including output parameters. Premises cannot establish
disjointness, and a Copy constraint only against a type declared linear (`!`),
which no instantiation makes Copy: `forall T where Copy[T]. instance D[T]` and
`instance D[Buffer!]` never match the same type. Each side gets fresh
metavariables so coincident parameter names never identify the two instances'
scopes.
Every quantified parameter needs a binder-free occurrence in its full head.

A trait's outputs (`forall T -> O.`) are chosen by its inputs: resolution matches inputs alone, so for
source (`inputs` given) two instances overlap when their inputs do, whatever their outputs, and an
instance's outputs must follow from its inputs (`check_coverage`). KURS names every argument at each
use and compares full heads.

Surface inference checks its instances here as KURS does; with `surface` set, a message writes types and
brands as a message about source does (`types.Surface`), not as KURS does.

The test over-approximates: every subterm that binds names (a package or a transform)
is compared as a wildcard. Two heads that differ only under binders count as
overlapping, so no overlap can hide in how binders are compared.
"""

from collections.abc import Iterable, Mapping, Sequence
from typing import Optional

from .core import BRAND, COPY, Exists, Foreach, Named, Param, Premise, Type
from .sexpr import KursError, Position, located
from .types import Surface, extractable_names, map_children, show, subst
from .unify import Meta, instantiate, prune, unify


def binders_as_wildcards(ty: Type) -> Type:
    if isinstance(ty, (Exists, Foreach)):
        return Meta()
    return map_children(ty, binders_as_wildcards)


def copy_meets_linear(params: tuple[Param, ...], sub: dict[str, Type]) -> bool:
    """A Copy parameter of an instance is bound, by unifying heads, to a type declared linear."""
    return any(p.kind == COPY and isinstance(bound := prune(sub[p.name]), Named) and bound.name.endswith("!")
               for p in params)


def check_instance_range(head: Premise, params: tuple[Param, ...], pos: Optional[Position],
                         surface: bool = False) -> None:
    """Every quantified parameter is extractable without crossing a binder."""
    used = {name for ty in head.args for name in extractable_names(ty)}
    for param in params:
        if param.name not in used:
            name = param.name if param.kind != BRAND else f"'{param.name}" if surface else f"${param.name}"
            trait = Surface((), {}, (head.trait,)).name(head.trait) if surface else head.trait
            raise KursError(f"instance of {trait}: parameter {name} needs a binder-free head occurrence", pos)


def check_coverage(head: Premise, params: tuple[Param, ...], premises: Sequence[Premise],
                   inputs: Mapping[str, int], pos: Optional[Position], surface: bool = False) -> None:
    """Every parameter in an output of `head` follows from its inputs: it is in an input, or in an output of a
    premise whose own inputs follow (the liberal coverage condition)."""
    count = inputs.get(head.trait, len(head.args))
    known = {name for ty in head.args[:count] for name in extractable_names(ty)}
    grown = True
    while grown:
        grown = False
        for premise in premises:
            n = inputs.get(premise.trait, len(premise.args))
            if {x for ty in premise.args[:n] for x in extractable_names(ty)} <= known:
                outs = {x for ty in premise.args[n:] for x in extractable_names(ty)}
                if not outs <= known:
                    known |= outs
                    grown = True
    for param in params:
        if param.name not in known and any(param.name in extractable_names(ty) for ty in head.args[count:]):
            name = param.name if param.kind != BRAND else f"'{param.name}" if surface else f"${param.name}"
            trait = Surface((), {}, (head.trait,)).name(head.trait) if surface else head.trait
            raise KursError(f"instance of {trait}: output parameter {name} does not follow from its inputs or "
                            "premises", pos)


def check_coherence(headers: Iterable[tuple[Premise, tuple[Param, ...], Optional[Position]]],
                    files: Sequence[str] = (), surface: bool = False, inputs: Mapping[str, int] = {}) -> None:
    """`files` names the file of each header, when it has one; `inputs` the number of inputs of each trait
    that has outputs."""
    seen: dict[str, list[tuple[Premise, tuple[Param, ...]]]] = {}
    for k, (head, params, pos) in enumerate(headers):
        try:
            coherent(head, params, pos, seen, surface, inputs.get(head.trait, len(head.args)))
        except KursError as error:
            raise located(error, files[k], pos) if files else error from None
        seen.setdefault(head.trait, []).append((head, params))


def coherent(head: Premise, params: tuple[Param, ...], pos: Optional[Position],
             seen: dict[str, list[tuple[Premise, tuple[Param, ...]]]], surface: bool, count: int) -> None:
    """The instance `head` over `params`: its range, and that it overlaps no instance `seen` before it in its
    first `count` arguments, the trait's inputs."""
    check_instance_range(head, params, pos, surface)
    for earlier, earlier_params in seen.get(head.trait, ()):
        # Freshen for every comparison: failed unification can leave some
        # variables solved, so its substitutions must not reach another pair.
        left, right = instantiate(params), instantiate(earlier_params)
        xs: tuple[Type, ...] = tuple(binders_as_wildcards(subst(t, left)) for t in head.args[:count])
        ys = tuple(binders_as_wildcards(subst(t, right)) for t in earlier.args[:count])
        if len(xs) == len(ys) and all(unify(x, y, closed=True) for x, y in zip(xs, ys)) and \
                not copy_meets_linear(params, left) and not copy_meets_linear(earlier_params, right):
            spelling = Surface((*head.args, *earlier.args), {}, (head.trait,))
            spell, trait = (spelling.show, spelling.name(head.trait)) if surface else (show, head.trait)
            current = ", ".join(map(spell, head.args))
            previous = ", ".join(map(spell, earlier.args))
            raise KursError(f"overlapping instances of {trait}: ({current}) and ({previous})", pos)
