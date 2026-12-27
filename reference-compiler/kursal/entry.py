"""The function C's `main` enters: an executable's entry, `fn main(args: A) -> R` or `fn main() -> R`,
wrapped in one whose signature the backend writes C's `main` for, `fn() -> i32` or
`fn(usize, *(*u8)) -> i32` (`cgen.Backend.entry_wrapper`).

The wrapper makes the `A` from C's `argc` and `argv` through `core::process::FromArgs`, calls the
entry, and makes the `R` the exit status through `core::process::ExitStatus`; an `i32` is the status
itself and `()` is 0, so a program on no library needs neither trait. Both traits are lang items
(`lang.LANG_ITEMS`); which types an entry may take and return is up to their instances, `std`'s for `Args` and
`Error!` among them. The wrapper is ordinary KURS, checked with the program; an entry whose types no
instance's head matches, its premises' heads as well and its premises of built-in traits holding, is
rejected here, by the entry's name, and any other failure is the checker's, as for any call."""

from typing import Mapping, Optional, Sequence

from .check import SEALED
from .lang import canonical
from .core import Op, COPY, Block, Fun, Instance, Instr, ModuleId, Prim, Ptr, Ret, Type, UNIT, USIZE, permanent
from .core import operand_of, operands_of
from .readable import type_text
from .sexpr import KursError
from .types import Types, subst
from .unify import ground, match_head

# The suffix of the wrapper's name: `app::main#entry`.
SUFFIX = "#entry"
FROM_ARGS = canonical("FromArgs")
EXIT_STATUS = canonical("ExitStatus")
I32 = permanent(Prim("i32"))
ARGV = permanent(Ptr(permanent(Ptr(permanent(Prim("u8"))))))


def matchable(types: Types, home: Optional[ModuleId], instances: Mapping[str, Sequence[Instance]], trait: str,
              args: tuple[Type, ...], depth: int = 0) -> bool:
    """Whether some instance of `trait` may hold for `args`: its head matches them, and so, in turn, do
    those of its premises'. False only when none can; whether one does is the checker's to say. A built-in
    trait has no instances: it holds by the shape of its argument, as the checker decides it, from the
    entry's module `home`."""
    if depth > 32 or not all(ground(a) for a in args):
        return True
    if trait in SEALED:
        return built_in_holds(types, home, trait, args[0])
    for inst in instances.get(trait, ()):
        sub = match_head(inst.params, inst.head, args)
        # A `Copy` premise is its parameter's kind (`kurs.parse_forall`), as `infer.Inference.copy_ok` reads it.
        if sub is not None and all(p.name not in sub or types.is_copy(sub[p.name]) for p in inst.params if p.kind == COPY) \
                and all(matchable(types, home, instances, p.trait, tuple(subst(a, sub) for a in p.args), depth + 1)
                        for p in inst.premises):
            return True
    return False


def built_in_holds(types: Types, home: Optional[ModuleId], trait: str, ty: Type) -> bool:
    """Whether the built-in trait `trait` holds for the type `ty`, which names no parameter."""
    if trait == "Copy":
        return types.is_copy(ty)
    if trait == "Sized":
        return types.sized_available(ty, ())
    if trait == "Exposed":
        return types.exposure_available(ty, home, {}, ())
    return types.atomic_available(trait, ty, ())


def entry_wrapper(fun: Fun, types: Types, instances: Mapping[str, Sequence[Instance]]) -> Fun:
    """The function C's `main` enters for the entry `fun`, given the program's types and instances."""
    if fun.params or fun.premises or fun.unsafe or fun.places or len(fun.ptypes) > 1:
        raise KursError(f"the entry {fun.name} must be safe, not generic and without premises, and take "
                        "nothing or one argument by value", fun.pos)
    needed = [(FROM_ARGS, t, "takes") for t in fun.ptypes]
    if fun.ret not in (I32, UNIT):
        needed.append((EXIT_STATUS, fun.ret, "returns"))
    for trait, ty, verb in needed:
        if not matchable(types, fun.module, instances, trait, (ty,)):
            raise KursError(f"the entry {fun.name} {verb} {type_text(ty)}, for which no instance of {trait} "
                            "holds", fun.pos)
    params: tuple[tuple[str, Prim | Ptr], ...] = ()
    instrs = []
    args: tuple[str, ...] = ()
    if fun.ptypes:
        params = (("%count", USIZE), ("%values", ARGV))
        instrs.append(Instr(("%args",), Op.TRAIT_CALL, operands_of((FROM_ARGS, "from_args", "%count", "%values")),
                            tys=(fun.ptypes[0],), unsafe=True, pos=fun.pos))
        args = ("%args",)
    instrs.append(Instr(("%result",), Op.CALL, (operand_of(fun.name), *operands_of(args)), pos=fun.pos))
    status = "%status"
    if fun.ret == I32:
        status = "%result"
    elif fun.ret == UNIT:
        instrs.append(Instr(("%status",), Op.CONST, ty=I32, lit="0", pos=fun.pos))
    else:
        instrs.append(Instr(("%status",), Op.TRAIT_CALL, operands_of((EXIT_STATUS, "exit_status", "%result")),
                            tys=(fun.ret,), pos=fun.pos))
    block = Block("entry", params, tuple(instrs), Ret(operand_of(status), fun.pos), pos=fun.pos)
    return Fun(fun.name + SUFFIX, (), (), I32, tuple(t for _, t in params), (block,), module=fun.module, pos=fun.pos)
