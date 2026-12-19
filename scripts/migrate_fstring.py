#!/usr/bin/env python3
"""Rewrites Kursal sources for f-strings that are closures lent to a call.

    python3 scripts/migrate_fstring.py [--check] PATH...

Every `.kur`, `.py` and `.md` file under each PATH is rewritten in place (`--check` only reports what
would change), as `migrate_lend.py` reads them: a `.py` file under a `tests` directory for the Kursal
code in its string literals, and a `.md` file in its ```kursal blocks.

- `f"...".write(stdout()).dispose().ignore()` becomes `printf(f"...")`, and the same on `stderr()`
  becomes `eprintf(f"...")`; a file that gains one imports it from `std::io`;
- `f"...".write(out)` becomes `out.writef(f"...")`, and `f"...".write(&cx, out)` becomes
  `out.writef_with(&cx, f"...")`, importing `std::fmt::Write`, which provides them, where nothing does;
- any other f-string was a `Buffer!`, and is written into one: `Buffer!::new().writef(f"...")`,
  importing `std::buffer::Buffer!` where nothing imports it. That includes an f-string passed as an
  argument, which is now a closure lent to the call: one passed to `printf`, `eprintf`, `writef` or
  `writef_with` is left as it is, so run this once on code from before the change, then pass the
  f-string itself where a function of yours takes a closure.

Only the reference compiler's lexer is used. Running it twice changes nothing the second time.
"""

from __future__ import annotations

import argparse
import difflib
import io
import re
import sys
import tokenize
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference-compiler"))
from migrate_lend import KURS, close_of, decoded  # noqa: E402
from kursal.parser import Lexer, Tok  # noqa: E402
from kursal.sexpr import KursError  # noqa: E402

PRINTERS = {"stdout": "printf", "stderr": "eprintf"}
TAKES_CLOSURE = frozenset((*PRINTERS.values(), "writef", "writef_with"))


def callee_of(toks: list[Tok], i: int) -> str | None:
    """The name of the call whose argument list holds `toks[i]` directly, if any."""
    depth = 0
    for k in range(i - 1, -1, -1):
        t = toks[k]
        if t.text in (")", "]", "}") or t.kind == "FSTRING_END":
            depth += 1
        elif t.text in ("(", "[", "{", ".(", ".{") or t.kind == "FSTRING_START":
            if depth == 0:
                return toks[k - 1].text if t.text == "(" and k > 0 else None
            depth -= 1
        elif depth == 0 and t.text == ";":
            return None
    return None


def fstring_end(toks: list[Tok], i: int) -> int:
    """The index of the FSTRING_END that closes the f-string starting at `toks[i]`."""
    depth = 0
    for j in range(i, len(toks)):
        if toks[j].kind == "FSTRING_START":
            depth += 1
        elif toks[j].kind == "FSTRING_END":
            depth -= 1
            if depth == 0:
                return j
    raise ValueError("an f-string without its end")


def printed(toks: list[Tok], j: int) -> str | None:
    """`stdout` or `stderr` when `toks[j:]` is `.write(stdout()).dispose().ignore()` on that stream."""
    texts = [t.text for t in toks[j:j + 15]]
    for stream in PRINTERS:
        if texts == [".", "write", "(", stream, "(", ")", ")", ".", "dispose", "(", ")", ".", "ignore", "(", ")"]:
            return stream
    return None


# A writer before `.writef(` needs parentheses when one of these is at its top level.
LOOSE = frozenset("+ - * / % == != < > <= >= && || | ^ << >> = as if match else unsafe & @ !".split())


def arguments(toks: list[Tok], open_: int) -> list[tuple[int, int]]:
    """The token spans of the arguments of the call whose `(` is `toks[open_]`."""
    close = close_of(toks, open_)
    spans, start, depth = [], open_ + 1, 0
    for k in range(open_ + 1, close):
        if toks[k].text in ("(", "[", "{", ".(", ".{") or toks[k].kind == "FSTRING_START":
            depth += 1
        elif toks[k].text in (")", "]", "}") or toks[k].kind == "FSTRING_END":
            depth -= 1
        elif toks[k].text == "," and depth == 0:
            spans.append((start, k))
            start = k + 1
    if start < close:
        spans.append((start, close))
    return spans


def receiver(text: str, filename: str) -> str:
    """`text`, an expression, as the receiver of a method call: parenthesized unless a postfix chain."""
    toks = [t for t in Lexer(text, filename).run() if t.kind != "EOF"]
    depth = 0
    for k, t in enumerate(toks):
        if t.text in ("(", "[", "{", ".(", ".{") or t.kind == "FSTRING_START":
            depth += 1
        elif t.text in (")", "]", "}") or t.kind == "FSTRING_END":
            depth -= 1
        elif depth == 0 and t.text in LOOSE and not (k > 0 and toks[k - 1].text == "."):
            return f"({text})"
    return text


def rewrite_code(text: str, filename: str, top: bool = True) -> tuple[str, int]:
    """`text`, as Kursal code, rewritten; and how many f-strings changed. `top`: a whole file, which
    gains the imports it needs, rather than a piece of one."""
    toks = Lexer(text, filename).run()
    edits: list[tuple[int, int, str]] = []
    printers: set[str] = set()
    i = 0
    while i < len(toks):
        if toks[i].kind != "FSTRING_START":
            i += 1
            continue
        end = fstring_end(toks, i)
        after = end + 1
        stream = printed(toks, after)
        if stream is not None:
            printer = PRINTERS[stream]
            printers.add(printer)
            edits.append((toks[i].start, toks[i].start, f"{printer}("))
            edits.append((toks[end].end, toks[after + 14].end, ")"))
            i = after + 15
            continue
        written = (after + 2 < len(toks) and toks[after].text == "." and toks[after + 1].text == "write"
                   and toks[after + 2].text == "(")
        if written:
            # `f"...".write(out)` is `out.writef(f"...")`; `f"...".write(&cx, out)` is
            # `out.writef_with(&cx, f"...")`. Each argument is rewritten too.
            spans = arguments(toks, after + 2)
            pieces = [rewrite_code(text[toks[a].start:toks[b - 1].end], filename, top=False)[0] for a, b in spans]
            fstr = text[toks[i].start:toks[end].end]
            close = close_of(toks, after + 2)
            if len(pieces) == 1:
                new = f"{receiver(pieces[0], filename)}.writef({fstr})"
            elif len(pieces) == 2:
                new = f"{receiver(pieces[1], filename)}.writef_with({pieces[0]}, {fstr})"
            else:
                raise ValueError(f"{filename}:{toks[i].line}: write with {len(pieces)} arguments")
            edits.append((toks[i].start, toks[close].end, new))
            i = close + 1
            continue
        if callee_of(toks, i) not in TAKES_CLOSURE:
            edits.append((toks[i].start, toks[i].start, "Buffer!::new().writef("))
            edits.append((toks[end].end, toks[end].end, ")"))
        i = end + 1      # parts inside are rewritten with their f-string's text, never as their own
    out, last = [], 0
    for start, stop, new in sorted(edits):
        out.append(text[last:start])
        out.append(new)
        last = stop
    out.append(text[last:])
    new = "".join(out)
    if not top:
        return new, len(edits)
    if printers:
        new = imported(new, printers)
    if any(e[2] == "Buffer!::new().writef(" for e in edits) and not re.search(r"\buse [^;]*\bBuffer!", new):
        new = with_use(new, "use std::buffer::Buffer!;\n")
    if (re.search(r"\.writef(_with)?\(", new) and not re.search(r"\buse [^;]*\bWrite\b", new)
            and not re.search(r"^trait Write\b", new, re.M)):
        new = with_use(new, "use std::fmt::Write;\n")
    return new, len(edits)


def imported(text: str, names: set[str]) -> str:
    """`text` importing each of `names` from `std::io`, after its last `use` (or at its start)."""
    missing = sorted(n for n in names if not re.search(rf"\buse std::io::(\{{[^}}]*\b{n}\b|{n}\b)", text))
    if not missing:
        return text
    line = f"use std::io::{missing[0]};\n" if len(missing) == 1 else f"use std::io::{{{', '.join(missing)}}};\n"
    return with_use(text, line)


def with_use(text: str, line: str) -> str:
    """`text` with the `use` declaration `line` after its last `use` (or at its start)."""
    uses = list(re.finditer(r"^use [^\n]*;\n", text, re.M))
    at = uses[-1].end() if uses else 0
    return text[:at] + line + text[at:]


def migrate(text: str, filename: str) -> tuple[str, list[str]]:
    return rewrite_code(text, filename)[0], []


def migrate_python(text: str, filename: str) -> tuple[str, list[str]]:
    """A Python file with the Kursal code in its string literals rewritten, where written."""
    lines = text.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line))
    def offset(rc: tuple[int, int]) -> int:
        return starts[rc[0] - 1] + rc[1]
    edits, notes = [], []
    for tok in tokenize.generate_tokens(io.StringIO(text).readline):
        if tok.type != tokenize.STRING or 'f\\"' not in tok.string and 'f"' not in tok.string:
            continue
        m = re.match(r"([rRbBuUfF]*)(\"\"\"|'\'\'|\"|')", tok.string)
        if m is None or "b" in m.group(1).lower() or "f" in m.group(1).lower():
            continue
        quote = m.group(2)
        inner_start = offset(tok.start) + m.end()
        inner_end = offset(tok.end) - len(quote)
        inner = text[inner_start:inner_end]
        value, where = decoded(inner, raw="r" in m.group(1).lower())
        if KURS.match(value) or 'f"' not in value:
            continue
        try:
            # A string may hold a piece of a program, so it gains no imports: those are written by hand.
            new = rewrite_code(value, filename, top=False)[0]
        except (KursError, ValueError, IndexError):
            notes.append(f"{filename}:{tok.start[0]}: a string with an f-string not read as Kursal")
            continue
        if new == value:
            continue
        for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, value, new, autojunk=False).get_opcodes():
            if op != "equal":
                text_new = new[j1:j2]
                if quote == '"':
                    text_new = text_new.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
                elif quote == "'":
                    text_new = text_new.replace("\\", "\\\\").replace("'", "\\'").replace("\n", "\\n")
                edits.append((inner_start + where[i1], inner_start + where[i2], text_new))
    out, last = [], 0
    for start, end, new in sorted(edits):
        out.append(text[last:start])
        out.append(new)
        last = end
    out.append(text[last:])
    return "".join(out), notes


def migrate_markdown(text: str, filename: str) -> tuple[str, list[str]]:
    """A Markdown file with its ```kursal blocks rewritten."""
    out, notes, block, lang = [], [], None, ""
    for n, line in enumerate(text.splitlines(keepends=True), 1):
        fence = re.match(r"\s*```(\w*)", line)
        if block is None and fence:
            block, lang = [], fence.group(1)
            out.append(line)
        elif block is not None and fence:
            code = "".join(block)
            if lang == "kursal":
                try:
                    code = rewrite_code(code, filename, top=False)[0]
                except (KursError, ValueError, IndexError):
                    notes.append(f"{filename}:{n}: a kursal block not read")
            out.append(code)
            out.append(line)
            block = None
        elif block is not None:
            block.append(line)
        else:
            out.append(line)
    if block is not None:
        out.extend(block)
    return "".join(out), notes


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="report what would change, writing nothing")
    ap.add_argument("paths", nargs="+", type=Path)
    args = ap.parse_args()
    kinds_of = {".kur": migrate, ".py": migrate_python, ".md": migrate_markdown}
    files = sorted({f.resolve(): f for f in (f for p in args.paths
                    for f in ([p] if p.is_file() else (g for g in p.rglob("*") if g.suffix in kinds_of))
                    if ".venv" not in f.parts and "node_modules" not in f.parts
                    and f.name not in ("migrate_lend.py", "migrate_fstring.py")
                    and not (f.suffix == ".py" and "tests" not in f.parts))}.values())
    changed, failed, notes = 0, 0, []
    for f in files:
        text = f.read_text()
        try:
            new, found = kinds_of[f.suffix](text, str(f))
        except (KursError, ValueError, IndexError) as e:
            print(f"{f}: not rewritten: {e}", file=sys.stderr)
            failed += 1
            continue
        notes.extend(found)
        if new != text:
            changed += 1
            print(f)
            if not args.check:
                f.write_text(new)
    for note in notes:
        print(note)
    verb = "would change" if args.check else "changed"
    print(f"{len(files)} files, {verb} {changed}, failed {failed}, {len(notes)} places to read", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
