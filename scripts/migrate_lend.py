#!/usr/bin/env python3
"""Rewrites Kursal sources from the `&mut` lend syntax to `@`, with receiver lends on the dot, and
`let mut` to `var`.

    python3 scripts/migrate_lend.py [--check] PATH...

Every `.kur`, `.py` and `.md` file under each PATH is rewritten in place (`--check` only reports what
would change). A `.py` file is read only under a `tests` directory, for the Kursal code in its string
literals (decoded, and edited where written; KURS, the core language in S-expressions, keeps its
syntax and is left), and in a `.md` file in
```kursal blocks and code spans; a `.kur` file is code throughout:

- `&mut` becomes `@` wherever it is written: parameters (`@self`, `@x: T`), closure types and
  parameters (`closure(@_: T)`, `|@n|`), arguments (`f(@x)`), lent closures (`@|x| e`), scrutinees
  (`match @x`) and pointer lends (`@*p`);
- a lend in front of a postfix chain whose first method call lends its receiver moves to that call's
  dot: `&mut x.f.m(a)` becomes `x.f.@m(a)`, and `&x.m()` becomes `x.&m()`;
- `let mut` becomes `var`: `var x = 0u32;`, `var exists 'k. (a, b) = f();`, `var self = self;`.

The marked call is the first method call of the chain, and the chain before it is a place (a local,
then fields and tuple indexes, or a parenthesized place): the rule the compiler applied to the old
syntax, which a program that compiled under it always meets. Code in comments is rewritten the same
way inside backticks (`` `&mut x.m()` ``); `&mut` or `let mut` left in comment prose and in string
literals is reported, file and line, for a person to read.

Only the reference compiler's lexer is used, so the script works on old sources and new ones alike;
running it twice changes nothing the second time.
"""

from __future__ import annotations

import argparse
import difflib
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference-compiler"))
import kursal.parser as parser  # noqa: E402
from kursal.parser import Lexer, Tok  # noqa: E402
from kursal.sexpr import KursError  # noqa: E402

# A lexer from before the change has no `@`: let it lex one, so the script reads its own output and
# sources already migrated.
if parser.SCAN.match("@") is None or parser.SCAN.match("@").lastgroup != "OP":
    parser.SCAN = re.compile(parser.SCAN.pattern.replace(r"{}?])", r"{}?@])", 1), parser.SCAN.flags)

# After one of these a `&` is the binary and: an operand ends here.
OPERAND_END = frozenset(("NAME", "INT", "FLOAT", "BYTE", "STRING", "FSTRING_END", "TUPLE_INDEX",
                         "true", "false", "self", ")", "]", "?"))
PLACE_ROOT = frozenset(("NAME", "self"))


def close_of(toks: list[Tok], i: int) -> int:
    """The index of the bracket closing the one at `i`."""
    pairs = {"(": ")", "[": "]", "{": "}", ".{": "}"}
    depth, opener = 0, toks[i].kind
    for k in range(i, len(toks)):
        kind = toks[k].kind
        if kind in pairs:
            depth += 1
        elif kind in (")", "]", "}"):
            depth -= 1
            if depth == 0:
                return k
    raise ValueError(f"unbalanced {opener}")


def place_end(toks: list[Tok], j: int) -> int | None:
    """The index just past the place starting at `j` (a local, then `.field`s and tuple indexes, or
    a parenthesized place followed by them), or None when no place starts there."""
    if toks[j].kind in PLACE_ROOT and toks[j + 1].kind not in ("::", "(", ".{", "["):
        k = j + 1
    elif toks[j].kind == "(":
        close = close_of(toks, j)
        if place_end(toks, j + 1) != close:
            return None
        k = close + 1
    else:
        return None
    while True:
        if toks[k].kind == "TUPLE_INDEX":
            k += 1
        elif toks[k].kind == "." and toks[k + 1].kind == "NAME" and toks[k + 2].kind != "(":
            k += 2
        else:
            return k


def receiver_dot(toks: list[Tok], j: int) -> int | None:
    """For a lend whose operand starts at `j`: the index of the `.` of the method call whose receiver
    it lends, when the operand is a place followed by a method call."""
    end = place_end(toks, j)
    if end is not None and toks[end].kind == "." and toks[end + 1].kind == "NAME" and toks[end + 2].kind == "(":
        return end
    return None


def rewrite_code(text: str, filename: str) -> tuple[str, int]:
    """`text`, as Kursal code, in the new syntax; and how many lends and bindings it rewrote."""
    toks = Lexer(text, filename).run()
    edits: list[tuple[int, int, str]] = []
    for i, tok in enumerate(toks):
        if tok.kind == "let" and toks[i + 1].kind == "mut":
            edits.append((tok.start, toks[i + 1].end, "var"))      # `let mut x` is `var x`
            continue
        if tok.kind != "&":
            continue
        mut = toks[i + 1].kind == "mut"
        unary = i == 0 or toks[i - 1].kind not in OPERAND_END
        if not unary and not mut:
            continue                                            # `a & b`: the binary and
        j = i + 2 if mut else i + 1
        dot = receiver_dot(toks, j) if unary else None
        if dot is not None:
            edits.append((tok.start, toks[j].start, ""))
            edits.append((toks[dot].start, toks[dot].end, ".@" if mut else ".&"))
        elif mut:
            edits.append((tok.start, toks[j].start, "@"))
    out, last = [], 0
    for start, end, new in sorted(edits):
        out.append(text[last:start])
        out.append(new)
        last = end
    out.append(text[last:])
    return "".join(out), sum(1 for e in edits if e[2] != "")


def comment_spans(text: str, toks: list[Tok]) -> list[tuple[int, int]]:
    """The byte ranges of `//` comments: in the gaps between tokens, so never inside a string."""
    spans, last = [], 0
    for tok in toks:
        gap = text[last:tok.start]
        for m in re.finditer(r"//[^\n]*", gap):
            spans.append((last + m.start(), last + m.end()))
        last = tok.end
    return spans


def rewrite_comment(comment: str, filename: str) -> str:
    """A comment with the code in its backtick spans rewritten; a span that does not lex is left."""
    def code(m: re.Match[str]) -> str:
        try:
            new, _ = rewrite_code(m.group(1), filename)
        except (KursError, ValueError, IndexError):
            return m.group(0)
        return f"`{new}`"
    return re.sub(r"`([^`\n]+)`", code, comment)


def migrate(text: str, filename: str) -> tuple[str, list[str]]:
    """The file in the new syntax, and the places a person should read: old syntax in comment prose or in
    a string literal."""
    new, _ = rewrite_code(text, filename)
    toks = Lexer(new, filename).run()
    pieces, last = [], 0
    for start, end in comment_spans(new, toks):
        pieces.append(new[last:start])
        pieces.append(rewrite_comment(new[start:end], filename))
        last = end
    pieces.append(new[last:])
    new = "".join(pieces)
    notes = []
    toks = Lexer(new, filename).run()
    for start, end in comment_spans(new, toks):
        if OLD.search(re.sub(r"`[^`\n]+`", "", new[start:end])):
            notes.append(f"{filename}:{new.count(chr(10), 0, start) + 1}: old syntax in comment prose")
    for tok in toks:
        if tok.kind in ("STRING", "FSTRING_TEXT") and OLD.search(tok.text):
            notes.append(f"{filename}:{tok.line}: old syntax in a string literal")
    return new, notes


OLD = re.compile(r"&mut|\blet\s+mut\b")          # the old spellings, reported where they are not code
KURS = re.compile(r"\s*\(((fun|type|extern|trait|instance|const|struct|enum|program)\b|\()")
MESSAGE = re.compile(r"\b(lends?|lent|parameter|cannot|must|takes|is not)\b|^\d+:\d+: ")
CODE_HINT = re.compile(r"\b(fn|let|forall|struct|impl|match|use|instance|trait)\b|[{;]")


def decoded(source: str, raw: bool) -> tuple[str, list[int]]:
    """A Python string literal's text as written, decoded; and for each decoded character, and one past
    the end, its offset in the text as written."""
    if raw:
        return source, list(range(len(source) + 1))
    value, where, i = [], [], 0
    simple = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", "'": "'", '"': '"'}
    while i < len(source):
        if source[i] == "\\" and i + 1 < len(source):
            c = source[i + 1]
            if c == "\n":
                i += 2                                              # a line continuation: no character
            elif c in simple:
                value.append(simple[c]); where.append(i); i += 2
            elif c == "x":
                value.append(chr(int(source[i + 2:i + 4], 16))); where.append(i); i += 4
            elif c in "uU":
                width = 4 if c == "u" else 8
                value.append(chr(int(source[i + 2:i + 2 + width], 16))); where.append(i); i += 2 + width
            else:
                value.append("\\"); where.append(i); i += 1
        else:
            value.append(source[i]); where.append(i); i += 1
    where.append(len(source))
    return "".join(value), where


def migrate_python(text: str, filename: str) -> tuple[str, list[str]]:
    """A Python file with the Kursal code in its string literals rewritten: each literal holding a `&`
    whose text lexes as Kursal, edited in the source as written. A rewritten literal that does not
    look like code (an expected message, say) is reported, as is one that could not be read."""
    import io
    import tokenize
    lines = text.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line))
    def offset(rc: tuple[int, int]) -> int:
        return starts[rc[0] - 1] + rc[1]
    edits, notes = [], []
    for tok in tokenize.generate_tokens(io.StringIO(text).readline):
        if tok.type != tokenize.STRING or ("&" not in tok.string and "mut" not in tok.string):
            if tok.type == getattr(tokenize, "FSTRING_MIDDLE", -1) and OLD.search(tok.string):
                notes.append(f"{filename}:{tok.start[0]}: old syntax in an f-string")
            continue
        m = re.match(r"([rRbBuU]*)(\"\"\"|'\'\'|\"|')", tok.string)
        if m is None or "b" in m.group(1).lower():
            continue
        quote = m.group(2)
        inner_start = offset(tok.start) + m.end()
        inner_end = offset(tok.end) - len(quote)
        inner = text[inner_start:inner_end]
        if inner.strip() in ("&", "&mut"):
            continue                                            # a lend mode as a value, not code
        value, where = decoded(inner, raw="r" in m.group(1).lower())
        if KURS.match(value):
            continue                                            # KURS, the core language, keeps its syntax
        if MESSAGE.search(value) and not CODE_HINT.search(value):
            if OLD.search(value):
                notes.append(f"{filename}:{tok.start[0]}: a message with old syntax, left: {inner[:60]!r}")
            continue                                            # an expected message: changed with the compiler's
        try:
            new = migrate(value, filename)[0]
        except (KursError, ValueError, IndexError):
            if OLD.search(inner):
                notes.append(f"{filename}:{tok.start[0]}: a string with old syntax not read as Kursal")
            continue
        if new == value:
            continue
        for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, value, new, autojunk=False).get_opcodes():
            if op != "equal":
                edits.append((inner_start + where[i1], inner_start + where[i2], new[j1:j2]))
        if not CODE_HINT.search(value):
            notes.append(f"{filename}:{tok.start[0]}: rewrote a string that may not be code: {inner[:60]!r}")
    out, last = [], 0
    for start, end, new in edits:
        out.append(text[last:start])
        out.append(new)
        last = end
    out.append(text[last:])
    return "".join(out), notes


def migrate_markdown(text: str, filename: str) -> tuple[str, list[str]]:
    """A Markdown file with its ```kursal blocks rewritten as code and the code spans elsewhere as in a
    comment; `&mut` left in prose is reported."""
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
                    code = migrate(code, filename)[0]
                except (KursError, ValueError, IndexError):
                    notes.append(f"{filename}:{n}: a kursal block not read")
            elif OLD.search(code):
                notes.append(f"{filename}:{n}: old syntax in a ```{lang} block")
            out.append(code)
            out.append(line)
            block = None
        elif block is not None:
            block.append(line)
        else:
            new = rewrite_comment(line, filename)
            if OLD.search(re.sub(r"`[^`\n]+`", "", new)):
                notes.append(f"{filename}:{n}: old syntax in prose")
            out.append(new)
    if block is not None:
        out.extend(block)
    return "".join(out), notes


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="report what would change, writing nothing")
    ap.add_argument("paths", nargs="+", type=Path)
    args = ap.parse_args()
    kinds = {".kur": migrate, ".py": migrate_python, ".md": migrate_markdown}
    # One path per file: a file reached by symlinks too is rewritten and counted once.
    files = sorted({f.resolve(): f for f in (f for p in args.paths
                    for f in ([p] if p.is_file() else (g for g in p.rglob("*") if g.suffix in kinds))
                    if ".venv" not in f.parts and "node_modules" not in f.parts and f.name != "migrate_lend.py"
                    and not (f.suffix == ".py" and "tests" not in f.parts))}.values())
    changed, failed, notes = 0, 0, []
    for f in files:
        text = f.read_text()
        try:
            new, found = kinds[f.suffix](text, str(f))
        except (KursError, ValueError, IndexError) as e:
            print(f"{f}: not rewritten: {e}", file=sys.stderr)
            failed += 1
            continue
        notes.extend(found)
        if new != text:
            changed += 1
            if not args.check:
                f.write_text(new)
    for note in notes:
        print(note)
    verb = "would change" if args.check else "changed"
    print(f"{len(files)} files, {verb} {changed}, failed {failed}, {len(notes)} places to read", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
