# A Computer-Free Deduction of Fermat's Last Theorem from a Height Bound for Full Integers

[![CI](https://github.com/ajesbenshade/flt-computer-free/actions/workflows/ci.yml/badge.svg)](https://github.com/ajesbenshade/flt-computer-free/actions/workflows/ci.yml)

**Aaron Esbenshade**, December 22, 2026. An expository and simplification note.

- Paper (PDF): [paper/flt-simplification.pdf](paper/flt-simplification.pdf)
- LaTeX source: [paper/flt-simplification.tex](paper/flt-simplification.tex)

## The core argument

Theorem 1.2 of OpenAI's preprint gives $z^p < 2^{42}$ for a primitive solution of $x^p + y^p = z^p$ with prime exponent $p \ge 5$, and a four-line parity argument gives $z > 2^{p-1}$. Combining them forces $p(p-1) < 42$, which excludes every prime $p \ge 7$ in one line (since $7 \cdot 6 = 42$) and leaves only $p = 5$, which is settled by the fifth-power residues modulo 25, elementary valuations, and convexity.

## What the paper does

Assuming the height bound of Theorem 1.2 in OpenAI's preprint *Beal's conjecture and primes of
order three* (December 14, 2026), the note gives a computer-free deduction of Fermat's Last
Theorem.

- **Section 2 (computer-free endgame).** For a primitive solution of $x^n + y^n = z^n$ with
  $n \ge 4$, Theorem 1.2 specializes to $z^n < 2^{42}$. An elementary parity argument gives
  $z > 2^{p-1}$ for odd prime exponents $p$, so $2^{p(p-1)} < z^p < 2^{42}$ and hence
  $p(p-1) < 42$, which excludes every $p \ge 7$ (note $7 \cdot 6 = 42$). The remaining exponent
  $p = 5$ is excluded by the fifth-power residues modulo 25, an elementary valuation lemma, and
  convexity, using $5^{10} > 2^{23}$. With the classical descents for exponents 3 and 4, this
  completes the deduction without finite enumeration.
- **Section 3 (refined bound).** Using only the preprint's degree-12 cover $X$, the bound
  improves to $z^n < 2^{36}$.
- **Section 4 (comparison with Lean 4).** Compares the preprint's route to FLT with the route in
  the Lean formalization, reports a textual import-dependency audit, and tabulates the effect of
  specializing the degree-4 cover `Fiber.four` to higher exponents. With the parity
  bound, the $M = 7$ specialization ($z^7 < 2^{39.78}$) would conditionally exclude every
  prime exponent $p \ge 7$, since the ceiling $\beta_M$ decreases with $M$.
- **Section 5 (one-layer limitations).** Proves analytically the exact one-layer suprema on
  `Fiber.three`, `Fiber.four`, `Fiber.six` / cover $D$, and cover $X$, none of which
  clears its threshold. These suprema use a common interval parameter $T$ for both
  flags; Remark 5.2 notes that the sources use one order profile per cover, and shows
  that independently chosen interval parameters would give $0.3952869\ldots > 1/3$ on
  `Fiber.six` (about $18.59\%$ above the threshold).
- **Section 6 and Appendix A.** Four open simplification problems, including Problem 6.4
  on independent interval parameters, and historical observations.
- **Appendix B (direct deduction from the public degree-four bound).** Uses only the public
  Lean bound `c4_lt`, $z^p < 2^{74}$, from `Cyclic.Rational`. The parity
  bound leaves only $p = 5$ and $p = 7$, and elementary arguments exclude both
  ($z \le 28{,}526$ and $z \le 1{,}521$ respectively). This bypasses the custom
  specializations of Proposition 4.1.
- **Appendix C (how weak a height bound would suffice?).** An elementary lower bound
  $x + y \ge \min\{(6p+1)^p,\, p^{2p-1}\}$ shows that an upper bound $T \le 2^{100}$ would
  suffice for all primes $p \ge 5$; a hand calculation modulo 11 raises this to $2^{186}$,
  and finite residue checks raise it to $2^{655}$. It also states an unproved restricted
  target $T \le 2^K \operatorname{rad}(UVT)^{3/2}$ for primitive sums of 5-full integers and
  notes a limitation of an elementary lattice approach. No new upper bound is proved.

The note does **not** prove FLT independently of OpenAI's preprint: every upper height bound
used in it depends on the results of the preprint or their counterparts in the Lean development.

## Continuous integration

GitHub Actions runs on pushes to `main`, on pull requests, and on manual dispatch. The workflow
checks that `scripts/verify_paper.py` passes in a clean Python 3 environment, that
`lean/CeilingChecks.lean` and `lean/ParityLemma.lean` compile with Lean 4.34.1, and that
`lean/Direct74.lean` and `lean/PrimeGeFive.lean` compile against
[openai/math](https://github.com/openai/math) at commit `25d68c0` with no `sorry`.
`PrimeGeFive.lean` imports the standalone `ParityLemma.lean` module together with `Direct74.lean`
in that Lake environment. After compilation, `scripts/check_lean_axioms.py` reads the
`#print axioms` output of every main theorem in those files, including
`prime_ge_five` and `flt_of_G`, and fails the workflow if any theorem depends on an axiom
outside `{propext, Classical.choice, Quot.sound}` (including `sorryAx`, `Lean.ofReduceBool`,
and `Lean.trustCompiler`). A theorem that depends on no axioms passes. A further job compiles
`paper/flt-simplification.tex` with `pdflatex`, fails on LaTeX errors or undefined references
or citations, builds an arXiv source tarball containing only `flt-simplification.tex`, and
recompiles that bundle from scratch. These checks confirm that the scripts, Lean files, and
paper source in this repository run as documented. They do not independently prove FLT:
`flt_of_G` is the implication `G → FermatLastTheorem`, and `G` itself remains
conditional on OpenAI's preprint and its Lean development.

## Sources and commits

| Source | Commit / version |
|---|---|
| Lean formalization, [openai/math](https://github.com/openai/math) | `25d68c071b4859f800ddbe07a3d51f37830104d2` (December 19, 2026) |
| Andrew Sutherland, [verification status page](https://math.mit.edu/~drew/beal/) | checks run at `d8a83e95f278` (page last updated December 15, 2026) |

The dependency counts in Section 4 refer only to commit `25d68c0`, which is not the commit
checked on Sutherland's page.

## Repository layout

```text
paper/flt-simplification.tex     LaTeX source
paper/flt-simplification.pdf     compiled paper
scripts/verify_paper.py          checks every numerical and algebraic claim in the paper
scripts/audit_lean_deps.py       reproduces the Section 4 Lean dependency counts
scripts/check_lean_axioms.py     fails if a checked Lean theorem uses a non-standard axiom
lean/ParityLemma.lean            Lemma 2.2: parity bound z > 2^{p-1}, and the p >= 7 corollary
lean/Direct74.lean               Appendix B: Lean 4 proof from the public c4_lt bound
lean/PrimeGeFive.lean            Appendix B: primes p >= 5, and G -> FermatLastTheorem
lean/CeilingChecks.lean          Appendix C: finite modular and numerical certificates
.github/workflows/ci.yml         GitHub Actions: paper checks, Lean compilation, axiom gate, PDF and arXiv bundle
LICENSE                          MIT
```

## Verify the numerical and algebraic claims

Requires Python 3 only (standard library).

```bash
python3 scripts/verify_paper.py
```

The script checks:

- **Theorem 2.5:** fifth-power residues modulo 25 are $\{0, \pm 1, \pm 7\}$; the sumset
  $\{\pm 1, \pm 7\} + \{\pm 1, \pm 7\} = \{0, \pm 2, \pm 6, \pm 8, \pm 14\}$ is disjoint from
  $\{\pm 1, \pm 7\}$; and $5^{10} > 2^{23}$, hence $5^{20}/16 > 2^{42}$.
- **Proposition 3.1 and Remark 3.2:** $\Delta$, $\tfrac{1}{2}\log 2.087$, the refined bound
  $2^{36}$ ($35.6508\ldots$), the general-constant bound $2^{41}$ ($40.8600\ldots$), and
  $147^5 < 2^{36} < 148^5$.
- **Table 3:** `unitGain(M, true/false)`, $j_M$, $\beta_M$, the upward-rounded $\beta_M$,
  and $\lfloor 2^{\beta_M/p}\rfloor$ for $M = 4, 5, 7, 11, 37, \infty$, plus Lean's rounded
  $\lfloor 2^{74/5}\rfloor = 28{,}526$.
- **Proposition 5.1 and Table 4:** the exact closed-form suprema, discriminants, flag activation
  thresholds $T > 2/\sqrt{3}$ and $T > 2\sqrt{3}$, the maximizers $T_* = 1 + 2/\sqrt{3}$
  (`Fiber.three`) and $T_6 > 2\sqrt{3}$ (`Fiber.six`), the shortened activity chain in (iii),
  $t_6 = (\alpha + \beta)/(2m_6) > \tfrac{3}{2}\sqrt{2} > 2 > 12^{1/4} = 1/\beta$, and dense-grid sanity checks
  for all four covers.
- **Section 4 discussion after Table 3:** the specialized unit gains and $j_M$ are strictly
  increasing and $\beta_M$ is strictly decreasing in $M$; $\beta_7 < 39.78 < 42 = 7 \cdot 6 \le p(p-1)$
  for every prime $p \ge 7$, the numerical content of the conditional exclusion of all primes
  $p \ge 7$.
- **Remark 5.2 and Problem 6.4:** the single-flag suprema
  $\tfrac{1}{2}\bigl(1 - \sqrt{1 - e^{-2S}}\bigr)$, the independent-parameter suprema
  $0.3952869\ldots > 1/3$ on `Fiber.six` and $0.09882\ldots > 1/12$ on the cover $X$, and the
  margin of about $18.59\%$ above $1/3$.
- **Appendix B:** $28{,}526^5 < 2^{74} < 28{,}527^5$, $1{,}521^7 < 2^{74} < 1{,}522^7$,
  $5^9 = 1{,}953{,}125 > 57{,}052 = 2 \cdot 28{,}526$, $7^6 = 117{,}649 > 3{,}042 = 2 \cdot 1{,}521$,
  $1 + 128 + 2{,}187 = 2{,}316$, and that $1{,}158$ and $1{,}030$ are both even.
- **Appendix C:** the six values of $P_5(-2, e, f) \bmod 11$ ($2, 10, 9, 1, 10, 3$),
  $5^9 \cdot 11^5 = 314{,}552{,}734{,}375 > 2^{38}$ and $2^{5 \cdot 38 - 4} = 2^{186}$; Python
  transcriptions of `firstTest` and `secondTest` from
  `lean/CeilingChecks.lean` with the $|S|^2$ table values; the size bounds
  $2^{100} < L(5, 1) < 2^{101}$, $2^{186} < L(5, 11) < 2^{187}$,
  $2^{655} < L(5, 11 \cdot 61 \cdot 71 \cdot 101) < 2^{656}$, $L(7, 29 \cdot 71) > 2^{788}$,
  $67^{121}/2^{10} > 2^{723}$ and $L(11, 1) > 2^{789}$; and
  $\tfrac{1}{2} + (\tfrac{1}{2} + 2.020/\log 2)/655 \approx 0.505213$.
- **Decimal audit:** every decimal printed with $\ldots$ in `paper/flt-simplification.tex` is a
  truncation of the exact value, not a rounding.

It exits with status 0 and prints `ALL CHECKS PASSED.` when every check succeeds.

## Reproduce the Lean dependency audit

Requires Python 3 and git (standard library only).

```bash
git clone --filter=blob:none https://github.com/openai/math.git
cd math && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2 && cd ..
python3 scripts/audit_lean_deps.py --repo-path math
```

The audit is textual: it follows `import` statements and never compiles Lean. A blobless clone
is enough, because modules outside `OAI/NumberTheory/Beal/` are read from git and fetched on
demand. A sparse checkout that contains only `OAI/NumberTheory/Beal/` also works, as long as it
sits inside the git repository. If the external modules cannot be read, the script stops with an
error instead of reporting partial counts.

Expected results (Section 4, dependency-audit table):

| Subgraph | Files | Lines | % of lines | `decide +kernel` files |
|---|---:|---:|---:|---:|
| All of `OAI/NumberTheory/Beal/` | 655 | 98,128 | 100.0 | 13 |
| Closure of `SpectralBound.Inequality` | 504 | 72,310 | 73.7 | 0 |
| + `Cyclic.Bridge`, `Cyclic.LocalEstimate`, `Cyclic.Rational` | 539 | 76,992 | 78.5 | 0 |
| Pruned FLT-specific import subgraph | 553 | 78,466 | 80.0 | 2 |

The script also prints the pruned import lists for `Main.lean`, `Pair.lean` and
`SmallSignatures.lean`, confirms that the pruned subgraph contains the two
`decide +kernel` files `Pair/Verify.lean` and `Pair/WheelProof.lean` and no
`native_decide`, and checks the external dependencies: 43 modules from other parts of `OAI`
are imported directly by `Beal/`, and transitively they depend on 271 modules outside
`Beal/` (78,278 lines). It exits with status 0 and prints `ALL COUNTS MATCH THE PAPER.`
when every count matches.

## Check the Lean files

**`lean/Direct74.lean`** (Appendix B) imports only `OAI.NumberTheory.Beal.Cyclic.Rational`.
It takes `Global Shape.Local` as an input, derives $z^p < 2^{74}$ from `(rationalBounds G).c4_lt`,
and excludes primitive solutions of exponents 5 and 7. Run it inside a checkout of
[openai/math](https://github.com/openai/math) at commit `25d68c0`, which pins Lean 4.34.1 and
Mathlib `d13f23b7`:

```bash
git clone https://github.com/openai/math.git
cd math/lean && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2
lake exe cache get          # optional: download prebuilt Mathlib
lake build OAI.NumberTheory.Beal.Cyclic.Rational
cp /path/to/flt-computer-free/lean/Direct74.lean .
lake env lean Direct74.lean
```

**`lean/CeilingChecks.lean`** (Appendix C) is standalone (Lean 4.34.1, `import Std` only, no
Mathlib or `openai/math` dependency):

```bash
cd lean
lean CeilingChecks.lean
```

It checks the modular tests and the numerical threshold comparisons of Appendix C. It does
not formalize the surrounding reduction, and it does not prove any upper height bound.

**`lean/ParityLemma.lean`** (Lemma 2.2) is likewise standalone (Lean 4.34.1, `import Std` only):

```bash
cd lean
lean ParityLemma.lean
```

It formalizes the parity bound: if $p \ge 3$ is prime and $x, y, z$ are positive pairwise
coprime integers with $x^p + y^p = z^p$, then $z > 2^{p-1}$. A companion theorem records the
comparison used in Section 2: under the additional hypothesis $z^p < 2^{42}$, no such solution
exists for a prime $p \ge 7$. The file does not prove the height bound, and that corollary
remains conditional on Theorem 1.2 of OpenAI's preprint. It stays standalone so it can be
compiled without `openai/math`.

**`lean/PrimeGeFive.lean`** unifies Appendix B and records the resulting implication to
Mathlib's `FermatLastTheorem`. Both theorems were contributed by Yanush Feshter
([@YaffFesh](https://x.com/YaffFesh),
[X reply](https://x.com/YaffFesh/status/2135417615300346196)).

- `OAI.NumberTheory.Beal.Direct74.prime_ge_five`: assuming `Global Shape.Local`, there is no
  positive pairwise coprime solution of $x^p + y^p = z^p$ for any prime $p \ge 5$. Drafted with
  Claude and verified by compilation on `main@74931d9`. It uses `Direct74.ceiling`
  ($z^p < 2^{74}$), `ParityLemma.mul_pred_lt_of_pow_lt`, and the existing `exponent5` /
  `exponent7` exclusions.
- `OAI.NumberTheory.Beal.Direct74.flt_of_G`: `Global Shape.Local → FermatLastTheorem`. Written
  with Claude Opus 5.5. This proves the implication `G ⟹ FermatLastTheorem`, conditional on
  `G` as an input from `openai/math`. Exponent 4 and the reduction to odd primes come from
  Mathlib (`FermatLastTheorem.of_odd_primes`, which uses `fermatLastTheoremFour`); exponent 3
  is Mathlib's `fermatLastTheoremThree`; primes $p \ge 5$ are `prime_ge_five`.

Compile the file in the same `openai/math` Lake environment as `Direct74.lean`, after copying
`ParityLemma.lean`, `Direct74.lean`, and `PrimeGeFive.lean` into that checkout's `lean/`
directory:

```bash
lake env lean -o .lake/build/lib/lean/ParityLemma.olean ParityLemma.lean
lake env lean -o .lake/build/lib/lean/Direct74.olean Direct74.lean
lake env lean PrimeGeFive.lean
```

The file does not duplicate `ParityLemma.lean`. Both theorems remain conditional on `G`,
hence on the public `c4_lt` bound from `openai/math`.

To check that the main theorems in these files use only standard Lean axioms:

```bash
cd lean
lean CeilingChecks.lean 2>&1 | tee /tmp/ceiling-checks.log
lean ParityLemma.lean 2>&1 | tee /tmp/parity-lemma.log
python3 ../scripts/check_lean_axioms.py /tmp/ceiling-checks.log \
  CeilingChecks.first CeilingChecks.five CeilingChecks.seven CeilingChecks.sizes
python3 ../scripts/check_lean_axioms.py /tmp/parity-lemma.log \
  ParityLemma.parity_bound_of_odd ParityLemma.parity_bound \
  ParityLemma.mul_pred_lt_of_pow_lt ParityLemma.no_solution_of_prime_ge_seven
```

The same script is applied in CI to `Direct74.lean` and `PrimeGeFive.lean` after those files
are compiled against `openai/math`.

## Rebuild the PDF

Requires a TeX distribution with `pdflatex` (packages: geometry, amsmath, amssymb, amsthm,
mathtools, booktabs, array, microtype, enumitem, xcolor, hyperref).

```bash
cd paper
pdflatex flt-simplification.tex
pdflatex flt-simplification.tex   # second pass for the table of contents and references
```

The arXiv source bundle is the single file `flt-simplification.tex`:

```bash
tar -czf flt-simplification-arxiv.tar.gz -C paper flt-simplification.tex
```

## License

MIT. See [LICENSE](LICENSE).
