"""Read-only source inventory, separate from the official Lean checker."""

import hashlib
import json
from pathlib import Path
import re
import sys


def uncomment(src):
    # Preserve columns and lines. The marker search excludes strings and
    # quoted Lean identifiers and understands nested block comments.
    marker = re.compile(r'/\-|-\/|--|"(?:[^"\\]|\\.)*"|«[^»]*»', re.DOTALL)
    result = list(src)
    depth = 0
    comment_begin = 0
    i = 0
    while hit := marker.search(src, i):
        i = hit.end()
        token = hit.group()
        if token[0] in '"«':
            if not depth:
                continue
            i = hit.start() + 1
        elif token == "/-":
            if not depth:
                comment_begin = hit.start()
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
            if not depth:
                for j in range(comment_begin, i):
                    if result[j] != "\n":
                        result[j] = " "
        elif token == "--" and not depth:
            newline = src.find("\n", i)
            i = len(src) if newline == -1 else newline
            result[hit.start():i] = " " * (i - hit.start())
    assert depth == 0, "unterminated comment"
    return "".join(result)


def inventory(path):
    contents = path.read_bytes()
    code = uncomment(contents.decode("utf-8"))
    imports = re.findall(r"^\s*import\s+([^\n]+)", code, re.MULTILINE)
    forbidden = re.compile(
        r"\b(?:sorry|admit|axiom|axioms|native_decide|unsafe|partial|opaque|extern|"
        r"implemented_by|macro\w*|syntax\w*|elab\w*|by_elab|run_elab|run_tac|run_cmd|"
        r"initialize|builtin_initialize|attribute|notation\w*|infix[lr]?|postfix|prefix|"
        r"set_option|meta|Lean\.ofReduceBool|Lean\.trustCompiler)\b|^\s*#[A-Za-z]+"
    )
    source_matches = []
    target_text = []
    simp_rules = []
    instances = []
    namespaces = set()
    for i, line in enumerate(code.splitlines(), 1):
        for match in forbidden.finditer(line):
            source_matches.append([i, match.group()])
        if "OMA.S_mo_317288.main" in line:
            target_text.append([i, line.strip()])
        if hit := re.match(r"\s*@\[simp\]\s+theorem\s+(\w+)", line):
            simp_rules.append([i, hit.group(1)])
        if hit := re.match(r"\s*namespace\s+(\S+)", line):
            namespaces.add(hit.group(1))
        if re.search(r'^\s*(?:(?:local|scoped)\s+)?instance\b', line):
            instances.append([i, line.strip()])
    assert not source_matches, source_matches
    assert imports == ["OMAStatements.S_mo_317288"], imports
    if re.search(r"\bnamespace\s+OMA\.S_mo_317288\b", code):
        raise AssertionError("target namespace shadowed")
    assert not instances, instances
    assert all("type_of% @OMA.S_mo_317288.main" in line for _, line in target_text)
    audit = {
        "sha256": hashlib.sha256(contents).hexdigest(),
        "bytes": len(contents),
        "imports": imports,
        "forbidden_hits": source_matches,
        "namespace_declarations": sorted(namespaces),
        "instance_declarations": instances,
        "target_occurrences": target_text,
        "simp_rules": simp_rules,
    }
    print(json.dumps(audit, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    inventory(Path(sys.argv[1]))
