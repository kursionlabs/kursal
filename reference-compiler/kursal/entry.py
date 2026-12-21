"""The function C's `main` enters: an executable's entry, `fn main(args: A) -> R` or `fn main() -> R`,
wrapped in one whose signature the backend writes C's `main` for, `fn() -> i32` or
`fn(usize, *(*u8)) -> i32` (`cgen.Backend.entry_wrapper`).

The wrapper makes the `A` from C's `argc` and `argv` through `core::process::FromArgs`, calls the
entry, and makes the `R` the exit status through `core::process::ExitStatus`; an `i32` is the status
itself and `()` is 0, so a program on no library needs neither trait. The compiler knows no library
type by name: which types an entry may take and return is up to the instances, `std`'s for `Args` and
`Error!` among them. The wrapper is ordinary KURS, checked with the program; an entry whose types no
instance's head matches, its premises' heads as well, is rejected here, by the entry's name, and any
other failure is the checker's, as for any call."""

from typing import Mapping, Sequence

from .core import Block, Fun, Instance, Instr, Prim, Ptr, Ret, Type, UNIT, USIZE
from .readable import type_text
from .sexpr import KursError
from .types import subst
from .unify import ground, match_head

# The suffix of the wrapper's name: `app::main#entry`.
SUFFIX = "#entry"
FROM_ARGS = "core::process::FromArgs"
EXIT_STATUS = "core::process::ExitStatus"
I32 = Prim("i32")
ARGV = Ptr(Ptr(Prim("u8")))


def matchable(instances: Mapping[str, Sequence[Instance]], trait: str, args: tuple[Type, ...], depth: int = 0) -> bool:
    """Whether some instance of `trait` may hold for `args`: its head matches them, and so, in turn, do
    those of its premises'. False only when none can; whether one does is the checker's to say."""
    if depth > 32 or not all(ground(a) for a in args):
        return True
    for inst in instances.get(trait, ()):
        sub = match_head(inst.params, inst.head, args)
        if sub is not None and all(matchable(instances, p.trait, tuple(subst(a, sub) for a in p.args), depth + 1)
                                   for p in inst.premises):
            return True
    return False


def entry_wrapper(fun: Fun, instances: Mapping[str, Sequence[Instance]]) -> Fun:
    """The function C's `main` enters for the entry `fun`, given the program's instances."""
    if fun.params or fun.premises or fun.unsafe or fun.places or len(fun.ptypes) > 1:
        raise KursError(f"the entry {fun.name} must be safe, not generic and without premises, and take "
                        "nothing or one argument by value", fun.pos)
    needed = [(FROM_ARGS, t, "takes") for t in fun.ptypes]
    if fun.ret not in (I32, UNIT):
        needed.append((EXIT_STATUS, fun.ret, "returns"))
    for trait, ty, verb in needed:
        if not matchable(instances, trait, (ty,)):
            raise KursError(f"the entry {fun.name} {verb} {type_text(ty)}, for which no instance of {trait} "
                            "holds", fun.pos)
    params: tuple[tuple[str, Prim | Ptr], ...] = ()
    instrs = []
    args: tuple[str, ...] = ()
    if fun.ptypes:
        params = (("%count", USIZE), ("%values", ARGV))
        instrs.append(Instr(("%args",), "trait_call", (FROM_ARGS, "from_args", "%count", "%values"),
                            tys=(fun.ptypes[0],), unsafe=True, pos=fun.pos))
        args = ("%args",)
    instrs.append(Instr(("%result",), "call", (fun.name, *args), pos=fun.pos))
    status = "%status"
    if fun.ret == I32:
        status = "%result"
    elif fun.ret == UNIT:
        instrs.append(Instr(("%status",), "const", ty=I32, lit="0", pos=fun.pos))
    else:
        instrs.append(Instr(("%status",), "trait_call", (EXIT_STATUS, "exit_status", "%result"),
                            tys=(fun.ret,), pos=fun.pos))
    block = Block("entry", params, tuple(instrs), Ret(status, fun.pos), pos=fun.pos)
    return Fun(fun.name + SUFFIX, (), (), I32, tuple(t for _, t in params), (block,), module=fun.module, pos=fun.pos)
