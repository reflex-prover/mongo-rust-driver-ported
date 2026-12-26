#!/usr/bin/env python3
"""What Verus does not see of the port, and check.sh must reject.

  gates.py <src> [<crate.vir>]

1. The program that Verus checks is the one that runs: nothing in the source depends on how it is compiled (`cfg`, `env!` and the like),
   there is no code outside `verus! { .. }`, which Verus would leave alone, and only the harness takes a file from elsewhere (`#[path]`).
2. With the VIR log of the case: every executable function that others can call has its contract in contracts.rs, which calls it. So a new
   way into the port, or out of it, cannot come without a statement of what it does. The methods of the port's own traits are declared and
   implemented there. The port implements no other trait, but for what `#[derive]` writes.

Each failure is a line that begins with `gate:` and ends with the place, in brackets."""
import re
import sys
from pathlib import Path

PORT = "lib::ports::sdam"
CONTRACTS = PORT + "::contracts"
# Text that comes out differently in another build, in another place or on another machine, and text that Verus does not read.
# (`cfg` alone is also a parameter of the framework's traits.)
CONDITIONAL = re.compile(r"\bcfg\s*(?:!|\(|as\b)|::\s*cfg\b|\bcfg_attr\b|\bdebug_assertions\b|\b(?:env|option_env|include|include_str|include_bytes|file|line|column|module_path)\s*!"
                         r"|\bdebug_assert\w*\s*!|\bmacro_rules\s*!|\b(?:global_)?asm\s*!|\b(?:extern|static|unsafe)\b")
STRING = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'')


def code(text):
    """The text without comments; strings are emptied."""
    out = []
    for line in STRING.sub(lambda m: '""' if m[0][0] == '"' else "' '", text).split("\n"):
        out.append(line.split("//")[0])
    return re.sub(r"/\*.*?\*/", " ", "\n".join(out), flags=re.S)


def outside(text):
    """What is not in a `verus! { .. }` block."""
    out, i = "", 0
    for m in re.finditer(r"\bverus! \{", text):
        if m.start() < i:
            continue
        out += text[i:m.start()]
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
    return out + text[i:]


def one_program(src):
    for f in sorted(p for p in src.rglob("*.rs")):
        name = f.relative_to(src)
        text = code(f.read_text())
        for m in CONDITIONAL.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            yield f"`{m[0]}`: the program may differ from the one that is verified [{name}:{line}]"
        for m in re.finditer(r"#\s*!?\s*\[\s*path\b", "" if str(name) == "sdam_harness.rs" else text):
            yield f"`#[path]`: a file that this script may not read [{name}:{text.count(chr(10), 0, m.start()) + 1}]"
        rest = outside(text)
        if str(name) == "sdam_harness.rs":
            rest = re.sub(r"#!?\[[^\n]*\]", "", rest)
        rest = re.sub(r"\b(?:pub )?use [^;]*;", "", rest)
        rest = re.sub(r"\bpub mod \w+;", "", rest)
        rest = re.sub(r"\b(?:pub )?mod \w+ \{\s*\}", "", rest)
        if rest.strip():
            yield f"code outside `verus!`: {' '.join(rest.split())[:80]} [{name}]"


def functions(vir):
    """The function items of a VIR log: path, kind, where it can be called, mode, module, whether a trait gives it a body, the text."""
    item = []

    def parse():
        text = re.sub(r"\s+", " ", "".join(item)).replace("( ", "(").replace(" )", ")").replace("::t%", "::")
        if "(Function :name" not in text[:400]:
            return None
        field = lambda pattern: (re.search(pattern, text) or [None, None])[1]
        return {
            "path": field(r":name \(Fun :path ([^\s)]+)\)"), "kind": field(r":kind \(FunctionKind (\w+)"), "method": field(r":method \(Fun :path ([^\s)]+)\)"),
            "seen": field(r":visibility \(Visibility :restricted_to ([^\s)]+)\)"), "mode": field(r":mode (\w+)"), "module": field(r":owning_module ([^\s)]+)"),
            "at": field(r'^\(@ "([^"]*?): \d+:\d+ \(#\d+\)"'), "default": ":has_default true" in text, "text": text,
        }

    with open(vir, encoding="utf-8", errors="replace") as log:
        for line in log:
            if line.startswith("(") and item:
                if f := parse():
                    yield f
                item = []
            item.append(line)
    if f := parse():
        yield f


def derived(at):
    file, line = at.split(":")[:2]
    text = Path(file)
    return text.is_file() and text.read_text().split("\n")[int(line) - 1].strip().startswith("#[derive(")


def restated(vir):
    ours = [f for f in functions(vir) if f["mode"] == "Exec" and (f["module"] or "").startswith(PORT)]
    said = [f for f in ours if f["module"] == CONTRACTS]
    port = [f for f in ours if f["module"] != CONTRACTS]
    called = {p for f in said for p in re.findall(r"\(Fun :path ([^\s)]+)\)", f["text"])}
    kept = {f["method"] for f in said if f["kind"] == "TraitMethodImpl"}
    if len(port) < 50 or len(said) < 50 or not all(f["path"] and f["seen"] and f["kind"] for f in ours):
        yield f"the VIR log is not what this script reads: {len(port)} functions of the port, {len(said)} contracts [{vir}]"
        return
    count = 0
    for f in port:
        name = f["path"].removeprefix(PORT + "::")
        if f["kind"] == "TraitMethodImpl":
            if not derived(f["at"]):
                yield f"{name}: the port implements a trait with code that no contract speaks of [{f['at']}]"
        elif f["kind"] == "TraitMethodDecl":
            if f["path"] not in kept or f["default"]:
                yield f"{name}: a method that the port asks its surroundings for, and contracts.rs does not have it [{f['at']}]"
        elif f["seen"] == "None" or not f["seen"].startswith(PORT):
            count += 1
            if f["path"] not in called:
                yield f"{name}: anyone can call it, and contracts.rs does not say what it does [{f['at']}]"
    print(f"{count} public functions of the port, each with its contract in contracts.rs")


def main():
    src = Path(sys.argv[1])
    found = list(one_program(src)) + (list(restated(sys.argv[2])) if len(sys.argv) > 2 else [])
    for line in found:
        print("gate: " + line)
    sys.exit(1 if found else 0)


main()
