#!/usr/bin/env python3
"""
Reproduce the Lean dependency audit in Section 4 (Tables 1-2) of

  "A Computer-Free Deduction of Fermat's Last Theorem from a Height Bound for
   Full Integers" (Aaron Esbenshade, December 20, 2026).

The audit is purely textual: it follows "import" statements in the Lean sources
of openai/math and never compiles Lean.  Standard library only.

Usage
-----
  python3 scripts/audit_lean_deps.py --repo-path PATH [--no-fetch] [--no-assert]

PATH may be
  * a checkout of openai/math (the repository root, or its "lean/" folder), or
  * a partial / sparse checkout that contains OAI/NumberTheory/Beal/ but not the
    other OAI modules.  In that case the missing modules are read from the git
    object database of the enclosing repository (a blobless clone fetches them
    from GitHub on demand unless --no-fetch is given).

To obtain the sources at the audited commit:

  git clone --filter=blob:none https://github.com/openai/math.git
  cd math && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2

Exit status is 0 if and only if every count matches the paper.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys

AUDITED_COMMIT = "25d68c071b4859f800ddbe07a3d51f37830104d2"
BEAL = "OAI.NumberTheory.Beal."

# Import lists used to define the pruned FLT-specific import subgraph (Section 4.2).
PRUNED_IMPORTS = {
    BEAL + "Main": [
        BEAL + "Signatures",
        BEAL + "SpectralBound.Inequality",
        BEAL + "Cyclic.LocalEstimate",
        BEAL + "Cyclic.Bridge",
        BEAL + "Cyclic.Rational",
        BEAL + "Pair",
    ],
    BEAL + "Pair": [
        BEAL + "ReducedPowers",
        BEAL + "Cyclic.RationalBounds",
        BEAL + "Pair.Rectangles",
        "Mathlib.NumberTheory.FLT.Four",
    ],
    BEAL + "SmallSignatures": [
        BEAL + "ReducedPowers",
        "Mathlib.NumberTheory.FLT.Three",
    ],
}

EXCLUDED_FAMILIES = [
    "DegreeSix", "DegreeTwelve", "Klein", "Edwards",
    "Mordell", "TwoCubes", "Eisenstein", "QuarticCube",
]
EXPECTED_PAIR_FILES = [
    "Pair", "Pair.Ranges", "Pair.Rectangles", "Pair.Sieve",
    "Pair.SieveProof", "Pair.Verify", "Pair.Wheel", "Pair.WheelProof",
]

IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)"
)

FAILURES = 0


def check(label: str, got, expected) -> None:
    global FAILURES
    ok = got == expected
    if not ok:
        FAILURES += 1
    print(f"  {'OK  ' if ok else 'FAIL'}  {label}: {fmt(got)}" + ("" if ok else f"  (paper: {fmt(expected)})"))


def fmt(v) -> str:
    if isinstance(v, bool):
        return str(v)
    if isinstance(v, int):
        return f"{v:,}"
    return str(v)


def count_lines(text: str) -> int:
    """Same as 'wc -l': number of newline characters."""
    return text.count("\n")


def git(repo: str, *args: str, no_fetch: bool = False) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if no_fetch:
        env["GIT_NO_LAZY_FETCH"] = "1"
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, env=env)


class Sources:
    """Maps Lean module names to source text, from the working tree or from git."""

    def __init__(self, path: str, no_fetch: bool) -> None:
        self.no_fetch = no_fetch
        self.disk: dict[str, str] = {}
        self.git_root: str | None = None
        self.git_paths: dict[str, str] = {}
        self.cache: dict[str, str | None] = {}

        path = os.path.abspath(path)
        # Locate the directory that contains OAI/NumberTheory/Beal.
        base = None
        for cand in (path, os.path.join(path, "lean")):
            if os.path.isdir(os.path.join(cand, "OAI", "NumberTheory", "Beal")):
                base = cand
                break

        top = git(path, "rev-parse", "--show-toplevel")
        if top.returncode == 0:
            self.git_root = top.stdout.strip()

        if base is not None:
            for dp, _dn, fn in os.walk(os.path.join(base, "OAI")):
                for f in fn:
                    if f.endswith(".lean"):
                        p = os.path.join(dp, f)
                        mod = os.path.relpath(p, base)[:-5].replace(os.sep, ".")
                        self.disk[mod] = p

        if self.git_root is not None:
            tree = git(self.git_root, "ls-tree", "-r", "--name-only", "HEAD").stdout.split("\n")
            prefix = None
            for t in tree:
                if t.endswith("OAI/NumberTheory/Beal/Main.lean"):
                    prefix = t[: -len("OAI/NumberTheory/Beal/Main.lean")]
                    break
            if prefix is not None:
                for t in tree:
                    if t.endswith(".lean") and t.startswith(prefix + "OAI/"):
                        self.git_paths[t[len(prefix):-5].replace("/", ".")] = t

        if not self.disk and not self.git_paths:
            sys.exit(f"error: could not find OAI/NumberTheory/Beal under {path}")

        self.missing_external: set[str] = set()

    def commit(self) -> str | None:
        if self.git_root is None:
            return None
        r = git(self.git_root, "rev-parse", "HEAD")
        return r.stdout.strip() if r.returncode == 0 else None

    def text(self, mod: str) -> str | None:
        if mod in self.cache:
            return self.cache[mod]
        txt: str | None = None
        if mod in self.disk:
            with open(self.disk[mod], encoding="utf-8", errors="replace") as fh:
                txt = fh.read()
        elif mod in self.git_paths and self.git_root is not None:
            r = git(self.git_root, "show", "HEAD:" + self.git_paths[mod], no_fetch=self.no_fetch)
            if r.returncode == 0:
                txt = r.stdout
        if txt is None and mod.startswith("OAI."):
            self.missing_external.add(mod)
        self.cache[mod] = txt
        return txt

    def exists(self, mod: str) -> bool:
        return mod in self.disk or mod in self.git_paths

    def imports(self, mod: str) -> list[str]:
        txt = self.text(mod)
        if txt is None:
            return []
        out = []
        for line in txt.splitlines():
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
        return out

    def lines(self, mods) -> int:
        return sum(count_lines(self.text(m) or "") for m in mods)


def closure(src: Sources, starts, prune: dict[str, list[str]] | None = None) -> set[str]:
    prune = prune or {}
    seen: set[str] = set()
    stack = list(starts)
    while stack:
        m = stack.pop()
        if m in seen or not src.exists(m):
            continue  # Mathlib and other non-OAI modules are not part of the audit
        seen.add(m)
        stack.extend(prune.get(m, src.imports(m)))
    return seen


def is_beal(m: str) -> bool:
    return m.startswith(BEAL)


def short(m: str) -> str:
    return m[len(BEAL):] if is_beal(m) else m


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo-path", default=".", help="openai/math checkout (default: current directory)")
    ap.add_argument("--no-fetch", action="store_true", help="do not let git lazily fetch missing blobs")
    ap.add_argument("--no-assert", action="store_true", help="print counts without comparing to the paper")
    args = ap.parse_args()

    src = Sources(args.repo_path, args.no_fetch)
    commit = src.commit()
    print("Lean dependency audit of OAI/NumberTheory/Beal/")
    print(f"  source: {os.path.abspath(args.repo_path)}")
    print(f"  commit: {commit or '(not a git checkout)'}")
    if commit and commit != AUDITED_COMMIT:
        print(f"  WARNING: the paper audits commit {AUDITED_COMMIT}")

    beal_all = {m for m in set(src.disk) | set(src.git_paths) if is_beal(m)}

    # ---- Table: dependency audit ----
    all_files, all_lines = len(beal_all), src.lines(beal_all)
    kernel_all = sorted(m for m in beal_all if "decide +kernel" in (src.text(m) or ""))
    native_all = sorted(m for m in beal_all if "native_decide" in (src.text(m) or ""))

    flt_literal = closure(src, [BEAL + "FermatLastTheorem"])
    spec = {m for m in closure(src, [BEAL + "SpectralBound.Inequality"]) if is_beal(m)}
    spec_plus = {
        m for m in closure(src, [
            BEAL + "SpectralBound.Inequality", BEAL + "Cyclic.Bridge",
            BEAL + "Cyclic.LocalEstimate", BEAL + "Cyclic.Rational",
        ]) if is_beal(m)
    }
    pruned_full = closure(src, [BEAL + "FermatLastTheorem"], PRUNED_IMPORTS)
    pruned = {m for m in pruned_full if is_beal(m)}

    unavailable = {i for f in beal_all for i in src.imports(f)
                   if i.startswith("OAI.") and not is_beal(i) and not src.exists(i)}
    src.missing_external |= unavailable
    if src.missing_external:
        print(f"\nerror: {len(src.missing_external)} external OAI module(s) could not be read, e.g. "
              f"{sorted(src.missing_external)[0]}. Use a full checkout or allow git to fetch blobs.")
        return 2

    print("\nTable: import-dependency audit (files in OAI/NumberTheory/Beal/)")
    print(f"  {'subgraph':<62}{'files':>7}{'lines':>9}{'% lines':>9}{'kernel':>8}")
    rows = [
        ("All of OAI/NumberTheory/Beal/", beal_all),
        ("Closure of SpectralBound.Inequality", spec),
        ("  + Cyclic.Bridge, Cyclic.LocalEstimate, Cyclic.Rational", spec_plus),
        ("Pruned FLT-specific import subgraph", pruned),
    ]
    for name, s in rows:
        k = sum(1 for m in s if "decide +kernel" in (src.text(m) or ""))
        print(f"  {name:<62}{len(s):>7,}{src.lines(s):>9,}{100 * src.lines(s) / all_lines:>9.1f}{k:>8}")

    print("\nChecks against the paper")
    check("All of Beal/: files", all_files, 655)
    check("All of Beal/: lines", all_lines, 98128)
    check("All of Beal/: decide +kernel files", len(kernel_all), 13)
    check("All of Beal/: native_decide files", len(native_all), 0)
    check("Literal import closure of FermatLastTheorem.lean (Beal files)",
          len({m for m in flt_literal if is_beal(m)}), 655)
    check("Closure of SpectralBound.Inequality: files", len(spec), 504)
    check("Closure of SpectralBound.Inequality: lines", src.lines(spec), 72310)
    check("Closure of SpectralBound.Inequality: % of lines", f"{100 * src.lines(spec) / all_lines:.1f}", "73.7")
    check("+ Bridge, LocalEstimate, Rational: files", len(spec_plus), 539)
    check("+ Bridge, LocalEstimate, Rational: lines", src.lines(spec_plus), 76992)
    check("+ Bridge, LocalEstimate, Rational: % of lines", f"{100 * src.lines(spec_plus) / all_lines:.1f}", "78.5")
    check("Pruned FLT-specific subgraph: files", len(pruned), 553)
    check("Pruned FLT-specific subgraph: lines", src.lines(pruned), 78466)
    check("Pruned FLT-specific subgraph: % of lines", f"{100 * src.lines(pruned) / all_lines:.1f}", "80.0")

    pruned_kernel = sorted(short(m) for m in pruned if "decide +kernel" in (src.text(m) or ""))
    check("Pruned subgraph: decide +kernel files", pruned_kernel, ["Pair.Verify", "Pair.WheelProof"])
    check("Pruned subgraph: native_decide files",
          sum(1 for m in pruned if "native_decide" in (src.text(m) or "")), 0)

    present_excluded = sorted(f for f in EXCLUDED_FAMILIES
                              if any(short(m) == f or short(m).startswith(f + ".") for m in pruned))
    check("Pruned subgraph contains none of " + ", ".join(EXCLUDED_FAMILIES), present_excluded, [])
    pair_files = sorted(short(m) for m in pruned if short(m) == "Pair" or short(m).startswith("Pair."))
    check("Pruned subgraph: Pair files", pair_files, sorted(EXPECTED_PAIR_FILES))

    # ---- pruned import lists ----
    print("\nPruned import lists (Section 4.2)")
    for mod, keep in PRUNED_IMPORTS.items():
        original = src.imports(mod)
        removed = [i for i in original if i not in keep]
        print(f"  {short(mod)}.lean")
        print(f"    original imports : {', '.join(short(i) for i in original)}")
        print(f"    kept / replaced  : {', '.join(short(i) for i in keep)}")
        print(f"    excluded         : {', '.join(short(i) for i in removed) or '(none)'}")

    # ---- external OAI modules ----
    direct_all = {i for f in beal_all for i in src.imports(f) if i.startswith("OAI.") and not is_beal(i)}
    direct_spec = {i for f in spec for i in src.imports(f) if i.startswith("OAI.") and not is_beal(i)}
    ext_trans = {m for m in closure(src, sorted(direct_all)) if not is_beal(m)}
    ext_lines = src.lines(ext_trans)
    families = sorted({(".".join(m.split(".")[1:3]) + ".Price" if m.startswith("OAI.NumberTheory.ExtendedRiemannHypothesis") else ".".join(m.split(".")[1:3]))
                       for m in direct_all})
    print("\nExternal OAI modules imported by OAI/NumberTheory/Beal/")
    print(f"  families of direct imports: {', '.join(families)}")
    check("Direct external OAI imports from Beal/", len(direct_all), 43)
    check("Direct external OAI imports that lie in the SpectralBound.Inequality closure",
          len(direct_spec & direct_all), 43)
    check("Transitive external OAI modules", len(ext_trans), 271)
    check("Lines in the transitive external OAI modules", ext_lines, 78278)

    print()
    if args.no_assert:
        return 0
    if FAILURES == 0:
        print("ALL COUNTS MATCH THE PAPER.")
        return 0
    print(f"{FAILURES} COUNT(S) DIFFER FROM THE PAPER.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
