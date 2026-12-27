"""The lang items: the declarations in package `core` that language features need. Each is named by its
path in `core`, never through the scope of the module that uses the feature, so no import, declaration
or dependency changes what a string literal, `for`, `?`, an f-string, an atomic operation, an entry or
the prelude means. B7 makes `core` the toolchain's own, so these are the declarations this table
describes; that they have the shape it states is the toolchain's to keep."""

CORE = "core"

# item: (its path in core, the feature that needs it)
LANG_ITEMS: dict[str, tuple[tuple[str, ...], str]] = {
    "Str": (("str", "Str"), "a string literal"),        # a struct of one brand parameter
    "Str::from_raw_parts_branded": (("str", "Str", "from_raw_parts_branded"), "a string literal"),  # fn(*u8, usize, Brand['k]) -> Str['k]
    "Option": (("option", "Option"), "a for loop"),     # enum Some(T), None (`OPTION_VARIANTS`)
    "Result": (("option", "Result"), "?"),              # enum Ok(T), Err(E) (`RESULT_VARIANTS`)
    "Iterate": (("iter", "Iterate"), "a for loop"),     # trait with `next`
    "Format": (("fmt", "Format"), "an f-string"),
    "Write": (("fmt", "Write"), "an f-string"),
    "Ordering": (("atomic", "Ordering"), "an atomic operation"),
    "FromArgs": (("process", "FromArgs"), "an entry"),  # trait with `from_args`
    "ExitStatus": (("process", "ExitStatus"), "an entry"),  # trait with `exit_status`
    "Dispose": (("dispose", "Dispose"), "Dispose"),
    "Discharge": (("dispose", "Discharge"), "Discharge"),
}

# The prelude: lang items every module names under their own name. No other declaration, type
# parameter, module or import takes such a name; an import under it must name the item itself.
PRELUDE = ("Dispose", "Discharge")

OPTION_VARIANTS = ("Some", "None")
RESULT_VARIANTS = ("Ok", "Err")


def canonical(item: str) -> str:
    """The item's name in KURS: `core::option::Option`."""
    return "::".join((CORE, *LANG_ITEMS[item][0]))


def needs_core(item: str) -> str:
    """The error for a feature that needs `item` in a build without package core."""
    return f"{LANG_ITEMS[item][1]} needs package core in the build"
