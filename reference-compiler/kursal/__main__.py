"""python3 -m kursal FILE.kurs [--emit-c | --emit-kurs] [--entry NAME] [-o OUT]
    [--type-header HEADER (--header-type TYPE | --header-const CONST)...]

Checks serialized KURS, printing nothing when it is sound; with --emit-c or --emit-kurs, also prints
its C or its readable form. With --type-header, it also writes HEADER: the C definitions of each
--header-type TYPE and of the types its fields need, and a `#define` of each --header-const CONST
(`cgen.type_header`), rewritten only when they change. An error goes to stderr, with status 1; a
misused command line has status 2.
"""

from collections.abc import Sequence
import argparse
import sys
from pathlib import Path
from typing import Optional

from .cgen import emit_c, type_header
from .check import check_program
from .kurs import parse_program
from .readable import emit_kurs
from .sexpr import KursError


class Arguments(argparse.Namespace):
    file: str
    emit_c: bool
    emit_kurs: bool
    entry: Optional[str]
    o: Optional[str]
    type_header: Optional[str]
    header_type: Optional[list[str]]
    header_const: Optional[list[str]]


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="python3 -m kursal", description="Check KURS text, or compile it to C.")
    parser.add_argument("file")
    output_mode = parser.add_mutually_exclusive_group()
    output_mode.add_argument("--emit-c", action="store_true", help="emit C instead of only checking")
    output_mode.add_argument("--emit-kurs", action="store_true", help="emit readable KURS (input remains S-expressions)")
    parser.add_argument("--entry", help="the function entered from C main")
    parser.add_argument("-o", metavar="OUTPUT")
    parser.add_argument("--type-header", metavar="HEADER",
                        help="write the C definitions of the --header-type types and --header-const constants")
    parser.add_argument("--header-type", metavar="TYPE", action="append", help="a type for --type-header")
    parser.add_argument("--header-const", metavar="CONST", action="append", help="a constant for --type-header")
    args = parser.parse_args(argv, namespace=Arguments())
    if (args.type_header is None) != (args.header_type is None and args.header_const is None):
        parser.error("--type-header goes with --header-type or --header-const")
    # Nothing is written over the file read, compared as the system resolves them.
    for written in (args.type_header, args.o):
        if written is not None and Path(written).resolve() == Path(args.file).resolve():
            return failure(f"cannot write {written} over {args.file}, the KURS this command reads")
    try:
        with open(args.file, "rb") as f:
            data = f.read()
    except OSError as e:
        return failure(f"cannot read {args.file} (error {e.errno})")
    try:
        text = data.decode()
    except UnicodeDecodeError:
        return failure(f"{args.file} is not UTF-8 text")
    try:
        program = parse_program(text)
        checker = check_program(program)
        if args.type_header is not None:
            header = type_header(program, checker, args.header_type or [], args.header_const or [])
            if not unchanged(args.type_header, header):
                try:
                    with open(args.type_header, "w") as f:
                        f.write(header)
                except OSError as e:
                    return failure(f"cannot write {args.type_header} (error {e.errno})")
        if args.emit_c:
            output = emit_c(program, checker, args.entry)
        elif args.emit_kurs:
            output = emit_kurs(program)
        else:
            return 0
    except KursError as e:
        return failure(str(e))
    if args.o:
        try:
            with open(args.o, "w") as f:
                f.write(output)
        except OSError as e:
            return failure(f"cannot write {args.o} (error {e.errno})")
    else:
        sys.stdout.write(output)
    return 0


def unchanged(path: str, text: str) -> bool:
    """Whether the file at `path` already holds `text`, so writing it again would only change its time."""
    try:
        with open(path) as f:
            return f.read() == text
    except (OSError, UnicodeDecodeError):
        return False


def failure(message: str) -> int:
    """Reports `message` and gives the status of a program that fails: 1."""
    print(message, file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
