#!/usr/bin/env python3
"""What Verus does not see of the port, and check.sh must reject.

  gates.py <src> [<crate.vir>]

1. Read off the text. The program that Verus checks is the one that runs: nothing in the source depends on how or where it is compiled,
   there is no code outside `verus! { .. }`, which Verus would leave alone, and the harness only lists the framework's files and the case's
   modules. The attributes, the macros and the traits that a type implements are those of three short lists: what is not on them is stopped,
   whether this script knows what it does or not.
2. Read off Verus's own log of the case (VIR). Nothing in the port or the specification is taken on faith, and Verus checks each function in
   full, that its loops end too. Every function of contracts.rs and published.rs was verified. Every executable function and every
   constant that others can see is in contracts.rs, which calls it or says its value. So a new way into the port, or out of it, cannot
   come without a statement of what it does. The methods of the port's own traits are declared and implemented there. Every part of every
   type of the port is held against its type in published.rs. What the port calls of std and vstd is on a short list, and it never calls
   itself.

Each failure is a line that begins with `gate:` and ends with the place, in brackets."""
import re
import sys
from pathlib import Path

PORT = "lib::ports::sdam"
OURS = ("lib::ports", "lib::protocol::Sdam")
CONTRACTS = PORT + "::contracts"
PUBLISHED = PORT + "::published"
HARNESS = "sdam_harness.rs"

# Text that comes out differently in another build, in another place or on another machine, and text that Verus does not read.
# (`cfg` alone is also a parameter of the framework's traits.)
CONDITIONAL = re.compile(r"\bcfg\s*(?:!|\(|as\b)|::\s*cfg\b|\bcfg_attr\b|\bdebug_assertions\b|\b(?:env|option_env|include|include_str|include_bytes|file|line|column|module_path)\s*!"
                         r"|\bdebug_assert\w*\s*!|\bmacro_rules\s*!|\b(?:global_)?asm\s*!|\b(?:extern|static|unsafe)\b")
# The attributes that the case uses: which terms start a proof step, a solver of its own for a function, and copies of plain values.
ATTRIBUTE = re.compile(r"trigger|trigger .*|verifier::spinoff_prover|derive\(Clone, Copy\)")
MACROS = {"verus", "matches", "seq"}
# Words that `!` follows as an operator.
WORDS = {"if", "while", "match", "return", "in", "else", "ensures", "requires", "invariant", "implies"}
# The traits that the port implements outside contracts.rs, but for what the attributes above derive.
IMPLS = {("ExecBridge<S>", "Wire"), ("PartialEq", "ServerAddress"), ("PartialEqSpecImpl", "ServerAddress"), ("Differ", "Is<A, B>")}
# What the port's programs may call of std and vstd. None of these waits for anything, as a lock, a channel or another thread would, and none takes memory for a number
# of elements that it is told: a list grows by one element at a time, or is a copy of one that is there. (`_` stands for an `impl`.)
USES = {
    "alloc::string::_::as_str", "alloc::string::_::clone", "alloc::string::_::eq", "alloc::vec::_::clone", "alloc::vec::_::deref_mut", "alloc::vec::_::len", "alloc::vec::_::new", "alloc::vec::_::pop",
    "alloc::vec::_::push", "alloc::vec::_::swap_remove", "core::clone::Clone::clone", "core::cmp::PartialEq::eq", "core::cmp::PartialEq::ne", "core::cmp::impls::_::eq", "core::num::_::checked_add",
    "core::ops::deref::DerefMut::deref_mut", "core::ops::try_trait::FromResidual::from_residual", "core::ops::try_trait::Try::branch", "core::option::_::as_ref", "core::option::_::is_none",
    "core::option::_::is_some", "core::result::_::branch", "core::result::_::from_residual", "core::slice::_::reverse", "vstd::pervasive::_::set", "vstd::pervasive::exec_nonstatic_call",
    "vstd::std_specs::vec::vec_index",
}
HARNESS_LINES = re.compile(r'|#!\[allow\(non_snake_case, unused_imports, unused_macros, dead_code\)\]|#!\[verifier::deprecated_postcondition_mut_ref_style\(true\)\]'
                           r'|#\[path = "\.\./\.\./\.\./\.\./src/protocol/ghost_log_\w+\.rs"\]|pub mod (?:ghost_log_\w+|Sdam|sdam);|pub mod (?:protocol|ports) \{|\}')
# What Verus notes of a function. A value that is not here means that it checks less of it, or takes something on faith.
NOTES = {
    "auto_ext_equal": None, "inline": None, "print_as_method": None, "print_zero_args": None, "prophecy_dependent": None, "spinoff_prover": None, "has_trivial_clone": None,
    "autospec": "None", "rlimit": "None",
}


def code(text):
    """The text without comments, and with every string and character empty. Lines stay where they are."""
    out, i, n = [], 0, len(text)
    blank = lambda s: "\n" * s.count("\n")
    while i < n:
        rest = text[i:i + 2]
        if rest == "//":
            i = (text.find("\n", i) + n + 1) % (n + 1)
        elif rest == "/*":
            j, depth = i + 2, 1
            while depth and j < n:
                step = {"/*": 1, "*/": -1}.get(text[j:j + 2], 0)
                depth += step
                j += 2 if step else 1
            out.append(" " + blank(text[i:j]))
            i = j
        elif (m := re.compile(r'(?<![\w#])(?:b|c)?r(#*)"').match(text, i)) and (j := text.find('"' + m[1], m.end())) >= 0:
            out.append('""' + blank(text[i:j]))
            i = j + 1 + len(m[1])
        elif m := re.compile(r'"(?:\\.|[^"\\])*"', re.S).match(text, i):
            out.append('""' + blank(m[0]))
            i = m.end()
        elif m := re.compile(r"'(?:\\(?:x..|u\{[^}]*\}|.)|[^'\\])'", re.S).match(text, i):
            out.append("' '")
            i = m.end()
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def closing(text, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (text[i] in "([{") - (text[i] in ")]}")
        i += 1
        if not depth:
            return i


def outside(text):
    """What is not in a `verus! { .. }` block."""
    out, i = "", 0
    for m in re.finditer(r"\bverus! \{", text):
        if m.start() >= i:
            out += text[i:m.start()]
            i = closing(text, m.end() - 1)
    return out + text[i:]


def one_program(src):
    for f in sorted(p for p in src.rglob("*.rs")):
        name = str(f.relative_to(src))
        text = code(f.read_text())
        at = lambda m: f"[{name}:{text.count(chr(10), 0, m.start()) + 1}]"
        for m in CONDITIONAL.finditer(text):
            yield f"`{m[0]}`: the program may differ from the one that is verified {at(m)}"
        if name == HARNESS:
            for i, line in enumerate(re.sub(r"(?m)//.*$", "", f.read_text()).split("\n"), 1):
                if not HARNESS_LINES.fullmatch(line.strip()):
                    yield f"`{line.strip()}`: the harness only lists files [{name}:{i}]"
            continue
        for m in re.finditer(r"#\s*!?\s*(?=\[)", text):
            attribute = " ".join(text[m.end() + 1:closing(text, m.end()) - 1].split())
            if not ATTRIBUTE.fullmatch(attribute):
                yield f"`#[{attribute}]`: an attribute that is not on the list {at(m)}"
        for m in re.finditer(r"\b(\w+)\s*!\s*[(\[{]", text):
            if m[1] not in MACROS | WORDS:
                yield f"`{m[1]}!`: a macro that is not on the list {at(m)}"
        for m in re.finditer(rf"\bas\s+(?:{'|'.join(sorted(MACROS))})\b", text):
            yield f"`{m[0]}`: another macro under the name of one on the list {at(m)}"
        if name != "ports/sdam/contracts.rs" and name.startswith("ports/"):
            for m in re.finditer(r"\bimpl\b([^{;]*?)\bfor\s+(?!<)([^{;]*?)\s*\{", text):
                trait = " ".join(re.sub(r"^\s*<.*?>\s(?=\S)", "", m[1]).split())
                if (trait, m[2]) not in IMPLS:
                    yield f"`{trait}` for `{m[2]}`: the port implements a trait that is not on the list {at(m)}"
        rest = re.sub(r"\b(?:pub )?use [^;]*;", "", outside(text))
        rest = re.sub(r"\bpub mod \w+;", "", rest)
        rest = re.sub(r"\b(?:pub )?mod \w+ \{\s*\}", "", rest)
        if rest.strip():
            yield f"code outside `verus!`: {' '.join(rest.split())[:80]} [{name}]"


def names(text, i):
    """The names in the list of `(-> name ..)` that begins at i."""
    i += 1
    while text[i] != ")":
        if text[i] == "(":
            yield re.compile(r"\(-> (\S+)").match(text, i)[1].strip('"')
            i = closing(text, i)
        else:
            i += 1


def functions(vir):
    """The items of a VIR log: the functions, the types (kind `type`), and the functions that Verus leaves alone (kind `external`)."""
    item = []

    def parse():
        text = re.sub(r"\s+", " ", "".join(item)).replace("( ", "(").replace(" )", ")").replace("::t%", "::")
        field = lambda pattern: (re.search(pattern, text) or [None, None])[1]
        if text.startswith("(external_fn"):
            path = field(r":path ([^\s)]+)")
            return {"kind": "external", "path": path, "module": path.rpartition("::")[0]}
        if "(Datatype :name (Dt Path " in text[:400]:
            path = field(r":name \(Dt Path ([^\s)]+)\)")
            parts = {(path, m[1], part) for m in re.finditer(r'\(Variant :name "([^"]+)" :fields (?=\()', text) for part in names(text, m.end())}
            return {"kind": "type", "path": path, "module": field(r":owning_module ([^\s)]+)") or "", "at": field(r'^\(@ "([^"]*?): \d+:\d+ \(#\d+\)"'), "parts": parts}
        if "(Function :name" not in text[:400]:
            return None
        rest = text[text.find(" :attrs (FunctionAttrs"):]
        return {
            "path": field(r":name \(Fun :path ([^\s)]+)\)"), "kind": field(r":kind \(FunctionKind (\w+)"), "method": field(r":method \(Fun :path ([^\s)]+)\)"),
            "trait": field(r":kind \(FunctionKind TraitMethodImpl .*?:trait_path ([^\s)]+)"), "std": field(r":inherit_body_from \(?(?:Some )?\(?Fun :path ((?:core|alloc|std)::[^\s)]+)"), "item": field(r":item_kind \(ItemKind (\w+)\)"),
            "seen": field(r":visibility \(Visibility :restricted_to ([^\s)]+)\)"), "mode": field(r":mode (\w+)"), "module": field(r":owning_module ([^\s)]+)"),
            "at": field(r'^\(@ "([^"]*?): \d+:\d+ \(#\d+\)"'), "default": ":has_default true" in text, "text": text,
            "notes": dict(re.findall(r":(\w+) (\w+|\([^()]*\))", rest[22:closing(rest, 8) - 1])), "body": (re.match(r" :body (\w+|\()", rest[closing(rest, 8):]) or [None, None])[1],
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


def on_faith(f):
    """What Verus was told to believe of a function."""
    for note, value in f["notes"].items():
        known = NOTES.get(note, "false")
        if known is not None and value != known:
            yield f"`{note}`"
    if f["body"] is None:
        yield "a body that this script cannot read"
    if f["body"] == "None" and f["kind"] != "TraitMethodDecl" and not f["std"] and "clone_clause_autoderived" not in f["path"]:
        yield "no body"
    for m in re.finditer(r":is_assume true :expr (?=\()", f["text"]):
        said = re.sub(r'"[^"]*"', "", f["text"][m.end():closing(f["text"], m.end())])
        # Verus itself adds that a mutable reference has reached its last value
        if "UnaryOpr HasResolved" not in said or re.search(r"\((?:> )?(?:Const|Call|Quant|AssertAssume)\b", said):
            yield "an assumption"


def restated(src, vir):
    log = list(functions(vir))
    everything = [f for f in log if (f["module"] or "").startswith(OURS) and f["kind"] != "type"]
    ours = [f for f in everything if f["kind"] != "external"]
    said = [f for f in ours if f["module"] == CONTRACTS and f["mode"] == "Exec"]
    port = [f for f in ours if f["module"] != CONTRACTS]
    if len(port) < 50 or len(said) < 50 or not all(f["path"] and f["seen"] and f["kind"] and f["mode"] and f["item"] and len(f["notes"]) > 20 for f in ours):
        yield f"the VIR log is not what this script reads: {len(port)} functions of the port, {len(said)} contracts [{vir}]"
        return
    for f in everything:
        if f["kind"] == "external":
            if not f["path"].rpartition("::")[2].startswith("arrow_"):
                yield f"{f['path']}: Verus leaves it alone [{vir}]"
        else:
            for what in on_faith(f):
                yield f"{f['path'].removeprefix(PORT + '::')}: taken on faith, {what} [{f['at']}]"
    all_there = True
    for module, file in ((CONTRACTS, "contracts.rs"), (PUBLISHED, "published.rs")):
        there = {f["path"].rpartition("::")[2] for f in ours if f["module"] == module}
        missing = [name for name in re.findall(r"\bfn (\w+)", code((src / "ports/sdam" / file).read_text())) if name not in there]
        if missing:
            yield f"{file}: Verus did not see {len(missing)} of its functions, {missing[0]} first [{vir}]"
            all_there = False
    if not all_there:
        return  # what follows reads them
    # the types: each part is in a statement of published.rs that says which type it has (`*_typed`)
    types = [f for f in log if f["kind"] == "type" and f["module"].startswith(PORT) and f["module"] not in (CONTRACTS, PUBLISHED)]
    typed = set()
    for f in ours:
        if f["module"] == PUBLISHED and f["path"].endswith("_typed"):
            typed |= {(m[1], m[2], m[3]) for m in re.finditer(r'\(FieldOpr :datatype \(Dt Path ([^\s)]+)\) :variant "(\w+)" :field "?(\w+)', f["text"])}
            typed |= {(m[1], m[2], part) for m in re.finditer(r'\(Pattern Constructor \(Dt Path ([^\s)]+)\) "(\w+)" (?=\()', f["text"]) for part in names(f["text"], m.end())}
    if len(types) < 20 or not typed:
        yield f"the VIR log is not what this script reads: {len(types)} types of the port, {len(typed)} parts in published.rs [{vir}]"
        return
    for f in types:
        for path, variant, part in sorted(f["parts"] - typed):
            name = path.removeprefix(PORT + "::")
            yield f"{name}{'' if name.endswith('::' + variant) else '::' + variant}.{part}: published.rs does not say which type it has [{f['at']}]"
    # what the programs call outside the case, and whether they call themselves
    mode = {f["path"]: f.get("mode") for f in log if f["kind"] not in ("type", "external")}
    for f in port:
        if f["mode"] != "Exec":
            continue
        if not re.search(r":decrease \(\)", f["text"]) or re.search(r":decrease \((.)", f["text"])[1] != ")":
            yield f"{f['path'].removeprefix(PORT + '::')}: it calls itself, so its stack grows with its input [{f['at']}]"
        for p in sorted({re.sub(r"impl&%\d+", "_", p) for p in re.findall(r"\(Fun :path ([^\s)]+)\)", f["text"]) if not p.startswith(PORT + "::") and mode.get(p, "Exec") == "Exec"} - USES):
            yield f"{f['path'].removeprefix(PORT + '::')}: it calls {p}, which is not on the list of what the port may use [{f['at']}]"
    called = {p for f in ours if f["module"] == CONTRACTS for p in re.findall(r"\(Fun :path ([^\s)]+)\)", f["text"])}
    kept = {f["method"] for f in said if f["kind"] == "TraitMethodImpl"}
    count = constants = 0
    for f in port:
        name = f["path"].removeprefix(PORT + "::")
        public = f["seen"] == "None" or not (f["seen"] + "::").startswith(PORT + "::")
        if f["item"] != "Function":
            if public and f["module"].startswith("lib::ports"):
                constants += 1
                if f["path"] not in called:
                    yield f"{name}: anyone can read it, and contracts.rs does not say what it is [{f['at']}]"
        elif f["mode"] != "Exec":
            continue
        elif not (f["module"] + "::").startswith(PORT + "::"):
            yield f"{f['path']}: a program outside the port [{f['at']}]"
        elif f["kind"] == "TraitMethodImpl":
            # copies of plain values, and what std itself writes for a method that the port leaves out (`ne`)
            if f["path"] not in called and not f["std"] and not (f["trait"] == "core::clone::Clone" and f["notes"]["has_trivial_clone"] == "true"):
                yield f"{name}: the port implements a trait with code that no contract speaks of [{f['at']}]"
        elif f["kind"] == "TraitMethodDecl":
            if f["path"] not in kept or f["default"]:
                yield f"{name}: a method that the port asks its surroundings for, and contracts.rs does not have it [{f['at']}]"
        elif public:
            count += 1
            if f["path"] not in called:
                yield f"{name}: anyone can call it, and contracts.rs does not say what it does [{f['at']}]"
    print(f"{count} public functions of the port, each with its contract in contracts.rs, and {constants} constants, each with its value there")
    print(f"{sum(len(f['parts']) for f in types)} parts of {len(types)} types, each with its type in published.rs")


def main():
    src = Path(sys.argv[1])
    found = list(one_program(src)) + (list(restated(src, sys.argv[2])) if len(sys.argv) > 2 else [])
    for line in found:
        print("gate: " + line)
    sys.exit(1 if found else 0)


main()
