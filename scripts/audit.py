#!/usr/bin/env python3
"""Inspect local imports and the actual output of Lean's #print axioms.

This is a reproducible source and transcript check. Lean's elaborator,
the kernel and the independent comparator are separate checks.
"""
from argparse import ArgumentParser
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = {
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "lake-manifest.json": "038071f833ff81ac11a0e5ee90ada8f9e036f447f0d2d2f4e567f18133ce6b59",
}
FLAGS = re.compile(r"\b(?:axiom|sorry|admit|native_decide|unsafe|implemented_by|"
                   r"ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac|extern|"
                   r"skipKernelTC|trustCompiler|lcProofs)\b")
IMPORTS = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(.+?)\s*$", re.M)
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.M,
)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def code(content):
    """Replace comments by whitespace so line numbers remain meaningful."""
    block = re.compile(r"/-|-/")
    other = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
    parts, i, depth = [], 0, 0
    while i < len(content):
        m = (block if depth else other).search(content, i)
        stop = m.start() if m else len(content)
        piece = content[i:stop]
        parts.append((" " + "\n" * piece.count("\n")) if depth else piece)
        if not m:
            break
        item = m.group()
        if item == "/-":
            depth += 1
        elif item == "-/":
            depth -= 1
        parts.append(" " + "\n" * item.count("\n"))
        i = m.end()
    check(depth == 0, "unclosed comment in source scan")
    return "".join(parts)


def path_for(name):
    check(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name),
          f"unexpected module name {name}")
    return ROOT.joinpath(*name.split(".")).with_suffix(".lean")


def check_source(path):
    check(path.is_file() and not path.is_symlink(), f"invalid source {path}")
    raw = path.read_bytes()
    check(len(raw.splitlines()) <= 10000, f"oversized module {path}")
    text = code(raw.decode("utf8"))
    check(re.match(r"\s*module[ \t]*\r?\n", text), f"missing module header in {path}")
    return raw, text


def check_challenge(cfg):
    raw, text = check_source(path_for("Challenge"))
    check(len(raw) <= 102400 and len(raw.splitlines()) <= 1000, "oversized Challenge")
    imports = [x for s in IMPORTS.findall(text) for x in s.split()]
    check(imports and all(x.startswith("Mathlib.") for x in imports),
          "challenge must use only Mathlib")
    check(cfg.get("definition_names", []) == [], "unexpected definition comparison")
    check(re.findall(r"^namespace\s+(\S+)", text, re.M) == ["GsqgSingular", "ClosedTrace"],
          "review changes to the comparison namespaces")
    names = ["GsqgSingular." + x for x in re.findall(r"^theorem\s+(\S+)", text, re.M)]
    check(sorted(names) == sorted(cfg["theorem_names"]) and len(names) == len(set(names)),
          "comparison declarations do not match configuration")
    check(FLAGS.findall(text) == ["sorry"] * len(names), "unexpected challenge tokens")
    for body in re.split(r"^theorem\s+", text, flags=re.M)[1:]:
        check(len(re.findall(r":=\s*by\s+sorry\b", body)) == 1,
              "expected one open body for each compared theorem")
    print(f"challenge {len(names)} theorems, {len(raw.splitlines())} lines, {len(raw)} bytes")


def check_applications():
    paths = sorted((ROOT / "verification").glob("*.lean"))
    check(paths, "no application tests")
    for path in paths:
        _, text = check_source(path)
        check(not FLAGS.search(text), f"unexpected proof token in {path}")
        imports = [x for s in IMPORTS.findall(text) for x in s.split()]
        check(imports and all(x == "Solution" or x.startswith("GsqgSingular.") for x in imports),
              f"unexpected application import in {path}")
    print(f"applications {len(paths)} independent files")


def source_graph(roots):
    graph, contents, pending = {}, {}, list(roots)
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        check(name == "Solution" or name.split(".")[0] == "GsqgSingular",
              f"unexpected local proof import {name}")
        path = path_for(name)
        raw, text = check_source(path)
        contents[name] = raw
        for match in FLAGS.finditer(text):
            line = 1 + text[:match.start()].count("\n")
            raise ValueError(f"{name}:{line} unexpected token {match.group()}")
        deps = [x for s in IMPORTS.findall(text) for x in s.split()]
        graph[name] = [x for x in deps if x.split(".")[0] != "Mathlib"]
        pending.extend(graph[name])
    order = list(TopologicalSorter(graph).static_order())
    digest, lines = sha256(), 0
    for name in sorted(order):
        digest.update(name.encode() + b"\0" + sha256(contents[name]).digest())
        lines += len(contents[name].splitlines())
    print(f"proof closure {len(graph)} modules, {lines} lines, {digest.hexdigest()}")
    return graph


def reports(paths):
    names = set()
    for path in paths:
        data = Path(path).read_text(encoding="utf8")
        check(not re.search(r"\berror:|\bwarning:.*\bsorry\b", data),
              f"Lean diagnostic in {path}")
        matches = list(REPORT.finditer(data))
        check(len(matches) > 0, f"no axiom reports found in {path}")
        check(len(matches) == data.count("depends on axioms:") +
              data.count("does not depend on any axioms"),
              f"unrecognized axiom report in {path}")
        for match in matches:
            name, payload = match.groups()
            axioms = {a.strip() for a in (payload or "").split(",") if a.strip()}
            check(axioms <= ALLOWED, f"{name} depends on {axioms - ALLOWED}")
            names.add(name)
        print(f"{path} checked {len(matches)} axiom reports")
    return names


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--roots", nargs="+", default=["Solution"])
    parser.add_argument("--all", action="store_true", help="require complete library coverage")
    parser.add_argument("--axioms", nargs="+", default=[])

    parser.add_argument("--require-comparison-names", action="store_true")
    parser.add_argument("--require-names", nargs="+", default=[])
    args = parser.parse_args()
    for name, checksum in PIN.items():
        check(sha256((ROOT / name).read_bytes()).hexdigest() == checksum,
              f"pin changed for {name}")
    cfg = json.loads((ROOT / "comparator.json").read_text())
    check(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution",
          "expected separate challenge and solution")
    check(set(cfg["permitted_axioms"]) <= ALLOWED, "unexpected permission in comparator")
    check_challenge(cfg)
    check_applications()
    graph = source_graph(args.roots + (["GsqgSingular", "Solution"] if args.all else []))
    if args.all:
        actual = {str(f.relative_to(ROOT).with_suffix("")).replace("/", ".")
                  for f in (ROOT / "GsqgSingular").rglob("*.lean")}
        check(not actual.difference(graph), f"uncovered modules {sorted(actual.difference(graph))}")
    names = reports(args.axioms)
    required = set(args.require_names)
    if args.require_comparison_names:
        required.update(cfg["theorem_names"])
    missing = required - names
    check(not missing, f"missing axiom reports {sorted(missing)}")


if __name__ == "__main__":
    try:
        main()
    except ValueError as ex:
        print(ex, file=sys.stderr)
        sys.exit(1)

