#!/usr/bin/env python3
"""Check Lean `#print axioms` output against the three standard axioms.

Reads one or more Lean compilation logs and requires that every listed theorem
appears. A theorem may depend on no axioms, or only on a subset of
`{propext, Classical.choice, Quot.sound}`. The script exits with status 1 if a
listed theorem is missing, or if any printed axiom is outside that set
(including `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom
axioms).
"""

from __future__ import annotations

import argparse
import re
import sys

ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})

NO_AXIOMS = re.compile(
    r"^'(?P<name>[^']+)' does not depend on any axioms\s*$"
)
DEPENDS = re.compile(
    r"^'(?P<name>[^']+)' depends on axioms:\s*\[(?P<axioms>.*)\]\s*$",
    re.DOTALL,
)


def normalize_log(text: str) -> str:
    """Join wrapped `#print axioms` lines into one record per theorem."""
    lines = text.splitlines()
    records: list[str] = []
    buf = ""
    for line in lines:
        if buf:
            buf += " " + line.strip()
            if "]" in line:
                records.append(buf)
                buf = ""
            continue
        if "depends on axioms:" in line and "]" not in line:
            buf = line.rstrip()
            continue
        records.append(line)
    if buf:
        records.append(buf)
    return "\n".join(records)


def parse_axioms(text: str) -> dict[str, list[str] | None]:
    """Map theorem name to axiom list, or None if the theorem uses no axioms."""
    found: dict[str, list[str] | None] = {}
    for raw in normalize_log(text).splitlines():
        line = raw.strip()
        m0 = NO_AXIOMS.match(line)
        if m0:
            found[m0.group("name")] = None
            continue
        m1 = DEPENDS.match(line)
        if m1:
            body = m1.group("axioms").strip()
            axioms = [a.strip() for a in body.split(",") if a.strip()] if body else []
            found[m1.group("name")] = axioms
    return found


def check_log(path: str, theorems: list[str]) -> int:
    try:
        text = open(path, encoding="utf-8").read()
    except OSError as exc:
        print(f"FAIL  cannot read {path}: {exc}")
        return 1

    printed = parse_axioms(text)
    failures = 0
    for thm in theorems:
        if thm not in printed:
            print(f"FAIL  {thm}: no `#print axioms` result in {path}")
            failures += 1
            continue
        axioms = printed[thm]
        if axioms is None:
            print(f"OK    {thm}: does not depend on any axioms")
            continue
        extra = [a for a in axioms if a not in ALLOWED]
        if extra:
            print(f"FAIL  {thm}: disallowed axioms {extra} (printed {axioms})")
            failures += 1
        else:
            print(f"OK    {thm}: {axioms}")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", help="Lean compilation log containing `#print axioms` output")
    parser.add_argument("theorems", nargs="+", help="Fully qualified theorem names to check")
    args = parser.parse_args()
    failures = check_log(args.log, args.theorems)
    if failures:
        print(f"{failures} axiom check(s) failed.")
        return 1
    print("ALL AXIOM CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
