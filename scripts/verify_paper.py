#!/usr/bin/env python3
r"""
Standalone verification script for:
  "A Computer-Free Deduction of Fermat's Last Theorem from a Height Bound for
   Full Integers" (Aaron Esbenshade, December 22, 2026)

Reproduces and asserts every numerical and algebraic claim in:
  - Theorem 2.5 (mod-25 fifth-power residues, sumset, 5^10 > 2^23 => 5^20/16 > 2^42)
  - Proposition 3.1 & Remark 3.2 (cover-X refined bound 2^36, general C_X bound 2^41,
    147^5 < 2^36 < 148^5)
  - Proposition 4.1 & Table 3 (Fiber.four specialization for M = 4, 5, 7, 11, 37, inf)
  - Section 4 discussion after Table 3 (monotonicity of the unit gains, j_M and beta_M in M;
    beta_7 < 39.78 < 42 <= p(p-1) for primes p >= 7)
  - Proposition 5.1 & Table 4 (exact analytical one-layer suprema, discriminants,
    maximizers, flag activation thresholds, the shortened activity chain in (iii),
    and dense-grid sanity checks)
  - Remark 5.2 & Problem 6.4 (independent-interval one-layer suprema and the
    ~18.59% margin above the threshold 1/3 on Fiber.six)
  - Appendix B (direct deduction from the public bound z^p < 2^74: size bounds for
    p = 5 and p = 7, and the exponent-five and exponent-seven endgames)
  - Appendix C (Proposition C.1, the mod-11 hand calculation, Python transcriptions of
    firstTest and secondTest from lean/CeilingChecks.lean, the L(p, Q) size bounds, and the
    one-layer threshold 0.505213...)
  - Decimal audit: every decimal printed with \ldots in the paper source is a
    truncation (not a rounding) of the exact value
  - TeX source consistency audit: directly parses paper/flt-simplification.tex to
    verify Table 3, Table 4, the Appendix C certificate table, and key printed integer
    and ceiling constants (Theorem 2.5, Remark 3.2, Appendix B, Appendix C)

Uses only the Python 3 standard library.
"""

from __future__ import annotations

import math
import sys

FAILURES = 0


def check(label: str, condition: bool, detail: str = "") -> None:
    global FAILURES
    status = "OK  " if condition else "FAIL"
    if not condition:
        FAILURES += 1
    suffix = f"  [{detail}]" if detail else ""
    print(f"  {status}  {label}{suffix}")


def verify_theorem_2_5() -> None:
    print("1. Theorem 2.5 (exponent p = 5: mod-25 sumset and 5^10 > 2^23)")
    residues = sorted({pow(a, 5, 25) for a in range(25)})
    check(
        "Fifth-power residues mod 25 are {0, +-1, +-7}",
        residues == [0, 1, 7, 18, 24],
        f"residues={residues}",
    )
    check(
        "Shift invariance (a + 5k)^5 == a^5 (mod 25)",
        all(pow(a + 5 * k, 5, 25) == pow(a, 5, 25) for a in range(25) for k in range(5)),
    )

    nz = {1, 24, 7, 18}
    sumset = sorted({(a + b) % 25 for a in nz for b in nz})
    expected_sumset = sorted({0, 2, 23, 6, 19, 8, 17, 14, 11})
    check(
        "Sumset {+-1, +-7} + {+-1, +-7} == {0, +-2, +-6, +-8, +-14} (mod 25)",
        sumset == expected_sumset,
        f"sumset={sumset}",
    )
    check("(-1 + 7) mod 25 = 6 is in sumset", (-1 + 7) % 25 == 6 and 6 in sumset)
    overlap = sorted(set(sumset) & nz)
    check("Sumset is disjoint from {+-1, +-7} (mod 25)", len(overlap) == 0, f"overlap={overlap}")

    check("7 * (7 - 1) == 42 (sharp parity cutoff for p >= 7)", 7 * 6 == 42)
    check("5^10 == 9,765,625", 5**10 == 9_765_625, f"5^10={5**10:,}")
    check("2^23 == 8,388,608", 2**23 == 8_388_608, f"2^23={2**23:,}")
    check("5^10 > 2^23", 5**10 > 2**23)
    check("5^20 > 2^46 and 625^5 == 5^20", 5**20 > 2**46 and 625**5 == 5**20)
    check(
        "5^20 / 16 > 2^42",
        5**20 > 16 * 2**42 and 2**46 == 16 * 2**42,
        f"5^20/16={5**20 / 16:,.4f}, 2^42={2**42:,}",
    )


def verify_section_3() -> None:
    print("\n2. Proposition 3.1 & Remark 3.2 (cover-X refined bound z^n < 2^36)")
    G4 = 0.10729
    delta = G4 - 1.0 / 12.0
    check(
        "Delta = G_4 - 1/12 = 0.023956666...",
        abs(delta - 0.023956666666666668) < 1e-12,
        f"Delta={delta:.12f}",
    )

    r_bound = 0.5 * math.log(2.087)
    check(
        "(1/2) log(2.087) = 0.36786... < 0.368",
        abs(r_bound - 0.3678638140) < 1e-9 and r_bound < 0.368,
        f"(1/2)log(2.087)={r_bound:.10f}",
    )

    f_X = -0.31891
    c_X_exact = (1.0 / 4.0 + 5.0 / 36.0) * math.log(3.0) + f_X + (1.0 / 6.0) * math.log(2.0)
    check(
        "(1/4 + 5/36) log 3 + f_X + (1/6) log 2 = 0.22385... < 0.224",
        abs(c_X_exact - 0.22385346) < 1e-6 and c_X_exact < 0.224,
        f"C_X_exact={c_X_exact:.10f}",
    )

    H_36 = (0.368 + 0.224) / delta
    log2_36 = H_36 / math.log(2.0)
    check(
        "H < (0.368 + 0.224) / Delta = 24.7112... < 35.651 log 2 < 36 log 2",
        abs(H_36 - 24.711284) < 1e-4 and abs(log2_36 - 35.650846) < 1e-4 and log2_36 < 35.651 < 36.0,
        f"H={H_36:.6f}, H/log2={log2_36:.6f}",
    )

    H_41 = (0.368 + 0.31050) / delta
    log2_41 = H_41 / math.log(2.0)
    check(
        "General C_X = 0.31050 gives H = 28.3219... < 40.860 log 2 < 41 log 2",
        abs(H_41 - 28.321970) < 1e-4 and abs(log2_41 - 40.8600) < 1e-3 and log2_41 < 40.860 < 41.0,
        f"H={H_41:.6f}, H/log2={log2_41:.6f}",
    )

    check("2^36 == 68,719,476,736", 2**36 == 68_719_476_736)
    check("147^5 == 68,641,485,507 < 2^36", 147**5 == 68_641_485_507 and 147**5 < 2**36)
    check("148^5 == 71,008,211,968 > 2^36", 148**5 == 71_008_211_968 and 148**5 > 2**36)


def verify_table_3() -> None:
    print("\n3. Proposition 4.1 & Table 3 (Fiber.four specialization)")
    q = 21.0 / 8.0
    expense = 2.020
    cap = 5.0 / 6.0

    def unit_gain(M: float | None, s_true: bool) -> float:
        d = 1.0 if M is None else (M - 1.0) / M
        sigma = 0.0 if s_true else 0.5 * math.log(2.0)
        return 2.0 * (math.exp(-sigma / 2.0) * math.sqrt(q) * math.sqrt(d * (2.0 - d)) - 1.0) / (q - 1.0)

    # Expected Table 3 rows: (M, u_true, u_false, j_M, j_M-0.5, beta_up, exp_p, floor_base)
    expected = [
        (4, 0.699985, 0.392795, 0.546390, 0.046390, 73.60, 5, 26_987),
        (5, 0.723016, 0.412162, 0.567589, 0.067589, 50.52, 5, 1_100),
        (7, 0.742852, 0.428842, 0.585847, 0.085847, 39.78, 7, 51),
        (11, 0.755048, 0.439097, 0.597072, 0.097072, 35.18, 11, 9),
        (37, 0.762576, 0.445428, 0.604002, 0.104002, 32.83, 37, 1),
        (None, 0.763305, 0.446040, 0.604673, 0.104673, 32.62, None, None),
    ]

    for M, exp_ut, exp_uf, exp_j, exp_jm, exp_beta, exp_p, exp_base in expected:
        label = "inf" if M is None else str(M)
        d = 1.0 if M is None else (M - 1.0) / M
        ut = unit_gain(M, True)
        uf = unit_gain(M, False)
        j_avg = 0.5 * (ut + uf)
        j_cap = cap * d
        j_M = min(j_cap, j_avg)
        beta_exact = (0.5 + expense / math.log(2.0)) / (j_M - 0.5)
        beta_up = math.ceil(beta_exact * 100.0) / 100.0

        row_ok = (
            round(ut, 6) == exp_ut
            and round(uf, 6) == exp_uf
            and round(j_M, 6) == exp_j
            and round(j_M - 0.5, 6) == exp_jm
            and abs(beta_up - exp_beta) < 1e-12
        )
        detail = f"ut={ut:.6f}, uf={uf:.6f}, j={j_M:.6f}, beta={beta_exact:.5f} -> {beta_up:.2f}"
        if exp_p is not None and exp_base is not None:
            base = math.floor(2.0 ** (beta_up / exp_p))
            row_ok = row_ok and (base == exp_base)
            detail += f", floor(2^({beta_up:.2f}/{exp_p}))={base}"
        check(f"Table 3 row M = {label}", row_ok, detail)

    # Lean's rounded bound T < 2^74 gives floor(2^(74/5)) = 28,526
    lean_base = math.floor(2.0 ** (74.0 / 5.0))
    check("Lean rounded bound floor(2^(74/5)) == 28,526", lean_base == 28_526, f"value={lean_base}")

    # Section 5: as d -> c, Lean's unit gain is 2 * g_1(S/2; q), not 2 * g_1(S; q).
    def g1(S: float, T: float) -> float:
        s_eff = max(S, -0.5 * math.log(T))
        return (math.exp(-s_eff) * math.sqrt(T) - 1.0) / (T - 1.0) if T > math.exp(2.0 * s_eff) else 0.0

    for s_true, S in ((True, 0.0), (False, 0.5 * math.log(2.0))):
        u = unit_gain(None, s_true)
        check(f"Section 5: unitGain(inf) = 2 g_1(S/2; 21/8) at S = {S:.6f}",
              abs(u - 2.0 * g1(S / 2.0, q)) < 1e-12,
              f"u={u:.9f}, 2g1(S/2)={2.0 * g1(S / 2.0, q):.9f}, 2g1(S)={2.0 * g1(S, q):.9f}")

    # The same identity from Equation (4.9): with d = c = 1, I_2 = 2 I_1, so the
    # two-layer profile a = 2 on [1, q) gives the one-layer gain at height S/2, for every weight w.
    def gain(S: float, w: float, two_layer: bool, n: int = 200_000) -> float:
        h = (q - 1.0) / n
        total = 0.0
        for k in range(n):
            z = 1.0 + (k + 0.5) * h
            x = w * z
            i_val = min(x, 1.0, 2.0 - x) if two_layer else min(x / 2.0, 1.0 - x / 2.0)
            total += i_val / (z * z)
        total *= h
        R = (2.0 if two_layer else 1.0) * (1.0 - 1.0 / q)
        return (total - S * w) / R

    S_half = 0.25 * math.log(2.0)
    ok = all(abs(gain(2.0 * S_half, w, True) - gain(S_half, w, False)) < 1e-9 for w in (0.3, 0.6, 0.9))
    check("Section 5: two-layer Eq. (4.9) gain at height S equals one-layer gain at S/2 (d = c)", ok)


def verify_section_5() -> None:
    print("\n4. Proposition 5.1 & Table 4 (exact analytical one-layer suprema)")

    def g1(S: float, T: float) -> float:
        s_eff = max(S, -0.5 * math.log(T))
        if T <= math.exp(2.0 * s_eff):
            return 0.0
        return (math.exp(-s_eff) * math.sqrt(T) - 1.0) / (T - 1.0)

    S_short = 0.25 * math.log(4.0 / 3.0)
    S_long = 0.25 * math.log(12.0)
    S_half = 0.5 * math.log(2.0)

    alpha = (3.0 / 4.0) ** 0.25
    beta = 12.0 ** (-0.25)

    check("alpha = exp(-S_short)", abs(alpha - math.exp(-S_short)) < 1e-15)
    check("beta = exp(-S_long)", abs(beta - math.exp(-S_long)) < 1e-15)
    check(
        "Short flag activation threshold exp(2 S_short) = 2/sqrt(3)",
        abs(math.exp(2.0 * S_short) - 2.0 / math.sqrt(3.0)) < 1e-14
        and abs(1.0 / (alpha * alpha) - 2.0 / math.sqrt(3.0)) < 1e-14,
    )
    check(
        "Long flag activation threshold exp(2 S_long) = 2 sqrt(3)",
        abs(math.exp(2.0 * S_long) - 2.0 * math.sqrt(3.0)) < 1e-14
        and abs(1.0 / (beta * beta) - 2.0 * math.sqrt(3.0)) < 1e-14,
    )
    check(
        "S_eff = S for all T > 1 and nonnegative flag heights",
        all(
            max(S, -0.5 * math.log(T)) == S
            for T in (1.0001, 1.2, 2.0, 3.5, 10.0)
            for S in (0.0, S_half, S_short, S_long)
        ),
    )

    def sup_grid(fn, lo: float = 1.0 + 1e-12, hi: float = 1e5, steps: int = 500_000) -> tuple[float, float]:
        best_v = -1.0
        best_T = lo
        log_lo = math.log(lo)
        log_span = math.log(hi / lo)
        for i in range(steps + 1):
            T = math.exp(log_lo + log_span * (i / steps))
            v = fn(T)
            if v > best_v:
                best_v = v
                best_T = T
        return best_v, best_T

    # (i) Fiber.three
    m = (3.0 - math.sqrt(3.0)) / 4.0
    T_star = 1.0 + 2.0 / math.sqrt(3.0)
    t_star = alpha / (2.0 * m)
    check(
        "(i) Fiber.three: 4 m (1 - m) = alpha^2 = sqrt(3)/2",
        abs(4.0 * m * (1.0 - m) - alpha * alpha) < 1e-15,
    )
    check(
        "(i) Fiber.three: maximizer t_*^2 = 1 + 2/sqrt(3) > 2/sqrt(3)",
        abs(t_star * t_star - T_star) < 1e-13 and T_star > 2.0 / math.sqrt(3.0),
        f"T_*={T_star:.10f}",
    )
    check(
        "(i) Fiber.three: 2 g_1(S_short; T_*) = (3 - sqrt(3))/2 = 0.63397... < 2/3",
        abs(2.0 * g1(S_short, T_star) - 2.0 * m) < 1e-13 and 2.0 * m < 2.0 / 3.0 and 25 < 27,
        f"sup={2.0 * m:.10f}",
    )
    g_three, _ = sup_grid(lambda T: 2.0 * g1(S_short, T))
    check(
        "(i) Fiber.three: dense-grid supremum agrees with (3 - sqrt(3))/2",
        abs(g_three - 2.0 * m) < 1e-8,
        f"grid={g_three:.10f}",
    )

    # (ii) Fiber.four
    disc_4 = (2.0 + math.sqrt(2.0)) ** 2 - 12.0
    check(
        "(ii) Fiber.four: discriminant (2 + sqrt(2))^2 - 12 = 4 sqrt(2) - 6 < 0 (32 < 36)",
        abs(disc_4 - (4.0 * math.sqrt(2.0) - 6.0)) < 1e-14 and disc_4 < 0.0 and 32 < 36,
        f"disc={disc_4:.10f}",
    )
    g_four_hi, T_four_hi = sup_grid(lambda T: g1(0.0, T) + g1(S_half, T), lo=2.0 + 1e-9, hi=1e4)
    check(
        "(ii) Fiber.four: local max for T > 2 is 0.47899... near T ~ 3.18 (< 1/2)",
        abs(g_four_hi - 0.47899) < 1e-4 and abs(T_four_hi - 3.18) < 0.02 and g_four_hi < 0.5,
        f"local_max={g_four_hi:.8f} at T={T_four_hi:.4f}",
    )
    g_four_all, _ = sup_grid(lambda T: g1(0.0, T) + g1(S_half, T))
    check(
        "(ii) Fiber.four: supremum 1/2 approached as T -> 1+ and never exceeded",
        g_four_all <= 0.5 and abs(g_four_all - 0.5) < 1e-6,
        f"grid_sup={g_four_all:.10f}",
    )

    # (iii) Fiber.six / cover D
    s = alpha + beta
    check(
        "(iii) Fiber.six: (alpha + beta)^2 = 1 + 2/sqrt(3)",
        abs(s * s - (1.0 + 2.0 / math.sqrt(3.0))) < 1e-14,
        f"(a+b)^2={s*s:.12f}",
    )
    disc_6 = 9.0 * s * s - 20.0
    check(
        "(iii) Fiber.six: discriminant 9(alpha+beta)^2 - 20 = 6 sqrt(3) - 11 < 0 (108 < 121)",
        abs(disc_6 - (6.0 * math.sqrt(3.0) - 11.0)) < 1e-13 and disc_6 < 0.0 and 108 < 121,
        f"disc={disc_6:.10f}",
    )
    sigma = math.sqrt(3.0 - 2.0 / math.sqrt(3.0))
    m6 = 1.0 - 0.5 * sigma
    t6 = s / (2.0 * m6)
    T6 = t6 * t6
    check(
        "(iii) Fiber.six: m_6 solves 4 m^2 - 8 m + (1 + 2/sqrt(3)) = 0",
        abs(4.0 * m6 * m6 - 8.0 * m6 + (1.0 + 2.0 / math.sqrt(3.0))) < 1e-14,
    )
    lhs_active = 16.0 * sigma * sigma - (20.0 / 3.0 - 5.0 / (2.0 * math.sqrt(3.0))) ** 2
    rhs_active = 53.0 / 36.0 + 4.0 / (3.0 * math.sqrt(3.0))
    check(
        "(iii) Fiber.six: exact activation identity 16 sigma^2 - (20/3 - 5/(2 sqrt(3)))^2 = 53/36 + 4/(3 sqrt(3)) > 0",
        abs(lhs_active - rhs_active) < 1e-13 and rhs_active > 0.0,
        f"value={rhs_active:.10f}",
    )
    check(
        "(iii) Fiber.six: T_6 > 2 sqrt(3) (both flags strictly active at maximizer)",
        T6 > 2.0 * math.sqrt(3.0) and g1(S_short, T6) > 0.0 and g1(S_long, T6) > 0.0,
        f"T_6={T6:.10f}, 2sqrt(3)={2.0*math.sqrt(3.0):.10f}",
    )
    check(
        "(iii) Fiber.six: G_6(T_6) = m_6 = 0.32079... < 1/3 (324 < 363) and (3-sqrt(3))/4 < m_6 (49 > 48)",
        abs(g1(S_short, T6) + g1(S_long, T6) - m6) < 1e-13
        and m < m6 < 1.0 / 3.0
        and 324 < 363
        and 49 > 48,
        f"m_6={m6:.10f}",
    )
    g_six, _ = sup_grid(lambda T: g1(S_short, T) + g1(S_long, T))
    check(
        "(iii) Fiber.six: dense-grid supremum agrees with m_6",
        abs(g_six - m6) < 1e-8,
        f"grid={g_six:.10f}",
    )

    # (iv) Cover X
    mX = 0.25 - 0.125 * sigma
    mX_lean = 0.5 - 0.25 * sigma
    check(
        "(iv) Cover X: m_X = m_6 / 4 = 0.08019... < 1/12",
        abs(mX - m6 / 4.0) < 1e-15 and mX < 1.0 / 12.0,
        f"m_X={mX:.10f}",
    )
    check(
        "(iv) Cover X (Lean units): m_6 / 2 = 0.16039... < 1/6",
        abs(mX_lean - m6 / 2.0) < 1e-15 and mX_lean < 1.0 / 6.0,
        f"m_X_lean={mX_lean:.10f}",
    )
    g_X, _ = sup_grid(lambda T: 0.25 * (g1(S_short, T) + g1(S_long, T)))
    check(
        "(iv) Cover X: dense-grid supremum agrees with m_X",
        abs(g_X - mX) < 1e-8,
        f"grid={g_X:.10f}",
    )

    # Shortened activity check in (iii): m_6 < 1/3 and (alpha+beta)^2 > 2 give
    # t_6 = (alpha+beta)/(2 m_6) > (3/2) sqrt(2) > 2 > 12^(1/4) = 1/beta.
    check(
        "(iii) Fiber.six: shortened chain m_6 < 1/3 and (alpha+beta)^2 = 1 + 2/sqrt(3) > 2",
        m6 < 1.0 / 3.0 and abs(s * s - (1.0 + 2.0 / math.sqrt(3.0))) < 1e-14 and s * s > 2.0,
        f"m_6={m6:.10f}, (a+b)^2={s*s:.10f}",
    )
    chain = [t6, 1.5 * math.sqrt(2.0), 2.0, 12.0 ** 0.25, 1.0 / beta]
    check(
        "(iii) Fiber.six: t_6 > (3/2) sqrt(2) > 2 > 12^(1/4) = 1/beta (both flags active at t_6)",
        chain[0] > chain[1] > chain[2] > chain[3] and abs(chain[3] - chain[4]) < 1e-14,
        " > ".join(f"{v:.6f}" for v in chain),
    )
    check(
        "(iii) Fiber.six: (3/2) sqrt(2) > 2 since (9/4)*2 = 9/2 > 4, and 2 > 12^(1/4) since 16 > 12",
        (9.0 / 4.0) * 2.0 == 4.5 and 4.5 > 4.0 and 16 > 12,
    )


def single_flag_sup(S: float) -> float:
    """sup_{T>1} g_1(S; T) = (1 - sqrt(1 - exp(-2S))) / 2 for S > 0."""
    return 0.5 * (1.0 - math.sqrt(1.0 - math.exp(-2.0 * S)))


def verify_independent_parameters() -> None:
    print("\n5. Remark 5.2 (independent interval parameters T_1, T_2)")

    def g1(S: float, T: float) -> float:
        s_eff = max(S, -0.5 * math.log(T))
        if T <= math.exp(2.0 * s_eff):
            return 0.0
        return (math.exp(-s_eff) * math.sqrt(T) - 1.0) / (T - 1.0)

    def grid_max(S: float, steps: int = 2_000_000) -> tuple[float, float]:
        best_v, best_T = -1.0, 1.0
        lo, hi = 1.0 + 1e-12, 1e5
        for i in range(steps + 1):
            T = math.exp(math.log(lo) + math.log(hi / lo) * i / steps)
            v = g1(S, T)
            if v > best_v:
                best_v, best_T = v, T
        return best_v, best_T

    S_short = 0.25 * math.log(4.0 / 3.0)
    S_long = 0.25 * math.log(12.0)
    S_half = 0.5 * math.log(2.0)
    check(
        "exp(-2 S_short) = sqrt(3)/2 and exp(-2 S_long) = sqrt(3)/6",
        abs(math.exp(-2.0 * S_short) - math.sqrt(3.0) / 2.0) < 1e-14
        and abs(math.exp(-2.0 * S_long) - math.sqrt(3.0) / 6.0) < 1e-14,
    )
    maxima = {}
    for name, S in (("0", 0.0), ("(1/2) log 2", S_half), ("short", S_short), ("long", S_long)):
        gv, Tv = grid_max(S)
        closed = 0.5 if S == 0.0 else single_flag_sup(S)
        maxima[name] = closed
        check(
            f"Single-flag supremum for S = {name}: grid agrees with (1 - sqrt(1 - exp(-2S)))/2",
            abs(gv - closed) < 1e-8,
            f"grid={gv:.10f} at T={Tv:.6f}, closed={closed:.10f}",
        )
        if S > 0.0:
            a2 = math.exp(-2.0 * S)
            mm = closed
            t_max = math.sqrt(a2) / (2.0 * mm)
            check(
                f"Single-flag maximizer for S = {name} is active (alpha^2 > 2m iff sqrt(1-alpha^2) > 1-alpha^2)",
                a2 > 2.0 * mm and math.sqrt(1.0 - a2) > 1.0 - a2 and t_max > 1.0 / math.sqrt(a2),
                f"t_max={t_max:.6f}, 1/alpha={1.0/math.sqrt(a2):.6f}",
            )

    exact_short = 0.5 * (1.0 - math.sqrt(1.0 - math.sqrt(3.0) / 2.0))
    exact_long = 0.5 * (1.0 - math.sqrt(1.0 - math.sqrt(3.0) / 6.0))
    indep_six = exact_short + exact_long
    # Independent supremum = sum of separate suprema, confirmed on a 2-D grid.
    best2 = -1.0
    n = 1500
    Ts = [math.exp(math.log(1.0 + 1e-9) + math.log(1e4 / (1.0 + 1e-9)) * i / n) for i in range(n + 1)]
    vs_short = [g1(S_short, T) for T in Ts]
    vs_long = [g1(S_long, T) for T in Ts]
    best2 = max(vs_short) + max(vs_long)
    m6 = 1.0 - 0.5 * math.sqrt(3.0 - 2.0 / math.sqrt(3.0))
    check(
        "Fiber.six: sup_{T1,T2>1} [g_1(S_short;T1) + g_1(S_long;T2)] = 0.3952869... > 1/3",
        abs(indep_six - 0.39528691116) < 1e-9 and indep_six > 1.0 / 3.0 and abs(best2 - indep_six) < 1e-6,
        f"exact={indep_six:.10f}, 2D grid={best2:.10f}, common-T sup={m6:.10f}",
    )
    check(
        "Fiber.six: independent supremum exceeds the common-T supremum m_6",
        indep_six > m6,
        f"{indep_six:.10f} > {m6:.10f}",
    )
    margin = (indep_six - 1.0 / 3.0) / (1.0 / 3.0)
    check(
        "Fiber.six: independent supremum exceeds the threshold 1/3 by about 18.59%",
        abs(margin - 0.18586073) < 1e-7 and round(margin * 100.0, 2) == 18.59,
        f"margin={margin * 100.0:.4f}%",
    )
    indep_X = indep_six / 4.0
    check(
        "Cover X: quarter of the independent supremum = 0.09882... > 1/12",
        abs(indep_X - 0.09882172779) < 1e-9 and indep_X > 1.0 / 12.0,
        f"value={indep_X:.10f}",
    )
    indep_three = 2.0 * exact_short
    check(
        "Fiber.three: both flags are short, so independent and common-T suprema agree = (3 - sqrt(3))/2 < 2/3",
        abs(indep_three - (3.0 - math.sqrt(3.0)) / 2.0) < 1e-14 and indep_three < 2.0 / 3.0,
        f"value={indep_three:.10f}",
    )
    indep_four = 0.5 + single_flag_sup(S_half)
    check(
        "Fiber.four: independent supremum = 1/2 + (1 - 1/sqrt(2))/2 = 0.64645... > 1/2",
        abs(indep_four - (1.0 - math.sqrt(2.0) / 4.0)) < 1e-14 and indep_four > 0.5,
        f"value={indep_four:.10f}",
    )

def verify_section_4_monotonicity() -> None:
    print("\n3b. Section 4 discussion after Table 3 (monotonicity in M; conditional exclusion of primes p >= 7)")
    q = 21.0 / 8.0
    expense = 2.020
    cap = 5.0 / 6.0

    def unit_gain(M: float, s_true: bool) -> float:
        d = (M - 1.0) / M
        sigma = 0.0 if s_true else 0.5 * math.log(2.0)
        return 2.0 * (math.exp(-sigma / 2.0) * math.sqrt(q) * math.sqrt(d * (2.0 - d)) - 1.0) / (q - 1.0)

    def j_of(M: float) -> float:
        d = (M - 1.0) / M
        return min(cap * d, 0.5 * (unit_gain(M, True) + unit_gain(M, False)))

    def beta_of(M: float) -> float:
        return (0.5 + expense / math.log(2.0)) / (j_of(M) - 0.5)

    Ms = list(range(4, 1001))
    inc_true = all(unit_gain(M + 1, True) > unit_gain(M, True) for M in Ms)
    inc_false = all(unit_gain(M + 1, False) > unit_gain(M, False) for M in Ms)
    inc_cap = all(cap * (1 - 1 / (M + 1)) > cap * (1 - 1 / M) for M in Ms)
    avg_binds = all(0.5 * (unit_gain(M, True) + unit_gain(M, False)) < cap * (1 - 1 / M) for M in Ms)
    check(
        "unitGain(M, true), unitGain(M, false) and cap*(M-1)/M strictly increase for 4 <= M <= 1000 (average binds, not the cap)",
        inc_true and inc_false and inc_cap and avg_binds,
    )
    inc_j = all(j_of(M + 1) > j_of(M) for M in Ms)
    dec_beta = all(beta_of(M + 1) < beta_of(M) for M in Ms)
    check(
        "j_M strictly increasing and beta_M strictly decreasing for 4 <= M <= 1000, with j_M > 1/2",
        inc_j and dec_beta and all(j_of(M) > 0.5 for M in Ms),
        f"beta_4={beta_of(4):.5f}, beta_7={beta_of(7):.5f}, beta_1000={beta_of(1000):.5f}",
    )
    b7 = beta_of(7)
    check(
        "M = 7: beta_7 < 39.78 (upward-rounded) < 42 = 7 * 6 <= p(p-1) for every prime p >= 7",
        b7 < 39.78 < 42.0 and 7 * 6 == 42 and all(p * (p - 1) >= 42 for p in (7, 11, 13, 37, 101)),
        f"beta_7={b7:.5f}",
    )
    # p-full implies 7-full for p >= 7, so the M = 7 conclusion applies to every prime exponent p >= 7.
    check(
        "For prime p >= 7, z^p < 2^beta_7 < 2^39.78 < 2^42 <= 2^(p(p-1)) < z^p would be contradictory",
        all(b7 < 39.78 < 42 <= p * (p - 1) for p in (7, 11, 13, 17, 19, 23, 37)),
    )


def verify_decimal_audit(tex_path: str | None = None) -> None:
    print("\n6. Decimal audit (decimals printed with \\ldots in paper/flt-simplification.tex are truncations)")
    import os
    import re
    from decimal import Decimal, getcontext

    tex = tex_path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "flt-simplification.tex")
    if not os.path.exists(tex):
        check("paper/flt-simplification.tex found for decimal audit", False, tex)
        return
    getcontext().prec = 60
    D = Decimal
    s3 = D(3).sqrt()
    ln = lambda x: x.ln()
    delta = D("0.10729") - D(1) / 12
    sig = (3 - 2 / s3).sqrt()
    m6 = 1 - sig / 2
    indep = (1 - (1 - s3 / 2).sqrt()) / 2 + (1 - (1 - s3 / 6).sqrt()) / 2
    # Fiber.four local max for T > 2: maximize ((1 + 1/sqrt2) t - 2)/(t^2 - 1)
    a = 1 + 1 / D(2).sqrt()
    lo, hi = D("1.5"), D("2.5")
    f = lambda t: a * (t * t - 1) - 2 * t * (a * t - 2)
    for _ in range(250):
        mid = (lo + hi) / 2
        if (f(mid) > 0) == (f(lo) > 0):
            lo = mid
        else:
            hi = mid
    local4 = (a * lo - 2) / (lo * lo - 1)
    exact = {
        "0.0239566": delta,
        "0.36786": ln(D("2.087")) / 2,
        "0.22385": (D(1) / 4 + D(5) / 36) * ln(D(3)) + D("-0.31891") + ln(D(2)) / 6,
        "24.7112": (D("0.368") + D("0.224")) / delta,
        "28.3219": (D("0.368") + D("0.31050")) / delta,
        "0.63397": (3 - s3) / 2,
        "0.32079": m6,
        "0.08019": m6 / 4,
        "0.16039": m6 / 2,
        "0.47899": local4,
        "0.3952869": indep,
        "0.09882": indep / 4,
        "0.76330": 2 * (D(21 / 8).sqrt() - 1) / (D(21) / 8 - 1),
        "0.44604": 2 * (D(2) ** (D(-1) / 4) * D(21 / 8).sqrt() - 1) / (D(21) / 8 - 1),
    }
    src = open(tex, encoding="utf-8").read()
    found = [m.group(1) for m in re.finditer(r"(\d+\.\d+)\s*(?:\\ldots|\.\.\.|\\dots)", src)]
    unknown = sorted(set(found) - set(exact))
    check("Every decimal followed by \\ldots in the source is a known audited value", not unknown and len(found) > 0,
          f"{len(found)} occurrences, unknown={unknown}")
    bad = []
    for k in sorted(set(found)):
        if k in exact:
            v = exact[k]
            digits = len(k.split(".")[1])
            trunc = v.quantize(D(1).scaleb(-digits), rounding="ROUND_DOWN")
            ok = D(k) == trunc and v >= D(k)
            print(f"        {k}\\ldots  exact={str(v)[:digits + 8]}  {'truncation' if ok else 'NOT A TRUNCATION'}")
            if not ok:
                bad.append(k)
    check("All printed \\ldots decimals are truncations of the exact values", not bad, f"bad={bad}")
    stale = [k for k in ("0.39529", "0.08020", "0.16040") if re.search(re.escape(k) + r"\s*\\ldots", src)]
    check("No rounded \\ldots decimals remain (0.39529, 0.08020, 0.16040)", not stale, f"stale={stale}")



def _powers(p: int, q: int) -> list:
    out = []
    for a in range(q):
        r = pow(a, p, q)
        if r not in out:
            out.append(r)
    return out


def first_test(p: int, q: int) -> bool:
    """Python transcription of firstTest in lean/CeilingChecks.lean."""
    s = [a for a in _powers(p, q) if a != 0]
    return (
        p not in s
        and all((a + 1) % q not in s for a in s)
        and all(a == b or pow(a, p, q) != pow(b, p, q) for a in s for b in s)
    )


def second_test(p: int, q: int, d: int) -> bool:
    """Python transcription of secondTest in lean/CeilingChecks.lean."""
    s = _powers(p, q)
    return (
        (p * d) % q == 1
        and d < q
        and all(
            (pow(q + e + f - d, p) + pow(q + d + f - e, p) + pow(q + d + e - f, p)) % q != 0
            for e in s
            for f in s
        )
    )


def _P(p: int, D: int, E: int, F: int) -> int:
    return (E + F - D) ** p + (D + F - E) ** p + (D + E - F) ** p


def _L(p: int, Q: int) -> int:
    return (p ** (2 * p - 1) * Q ** p) ** p // 2 ** (p - 1)


def verify_appendix_b() -> None:
    print("\n7. Appendix B (direct deduction from the public bound z^p < 2^74)")
    check("28,526^5 < 2^74 < 28,527^5 (so z <= 28,526)", 28526**5 < 2**74 < 28527**5)
    check("1,521^7 < 2^74 < 1,522^7 (so z <= 1,521)", 1521**7 < 2**74 < 1522**7)
    check("p = 11: 11 * 10 = 110 > 74, so p(p-1) < 74 leaves only p = 5, 7", 11 * 10 > 74 and 7 * 6 < 74)
    check("5^9 == 1,953,125 > 57,052 == 2 * 28,526", 5**9 == 1_953_125 and 5**9 > 57052 == 2 * 28526)
    check("7^6 == 117,649 > 3,042 == 2 * 1,521", 7**6 == 117_649 and 7**6 > 3042 == 2 * 1521)
    seventh = [k**7 for k in range(1, 8)]
    check("Seventh powers below 3,042 are 1, 128, 2,187, 16,384, ...", seventh[:4] == [1, 128, 2187, 16384], f"{seventh[:4]}")
    check("1 + 128 + 2,187 == 2,316", 1 + 128 + 2187 == 2316)
    z = 2316 // 2
    check("2,316 / 2 == 1,158 is even, and 1,158 - 128 == 1,030 is even", 2316 % 2 == 0 and z == 1158 and z % 2 == 0 and (z - 128) == 1030 and (z - 128) % 2 == 0)


def verify_appendix_c() -> None:
    print("\n8. Appendix C (how weak a height bound would suffice)")
    # Proposition C.1
    ok = True
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        Dp = min((6 * p + 1) ** p, p ** (2 * p - 1))
        ok = ok and Dp > 2 * (3 * p) ** p
    check("D_p = min{(6p+1)^p, p^(2p-1)} > 2 (3p)^p for primes 5 <= p <= 31", ok)
    check("p^(p-1)/3^p >= 5^4/3^5 > 2 at p = 5 (the ratio is increasing)", 5**4 * 1 > 2 * 3**5 and 625 > 486)
    check("n^p == n (mod 6p) for p = 5, 7, 11 and 0 <= n < 6p (spot check via 2, 3, p)",
          all(pow(n, p, m) == n % m for p in (5, 7, 11) for m in (2, 3, p) for n in range(6 * p)))
    check("p = 5: D_5 = min{31^5, 5^9} == 5^9", min(31**5, 5**9) == 5**9)
    check("5^16 > 2^37 and 5^13 > 2^30, hence 5^45 > 2^104", 5**16 > 2**37 and 5**13 > 2**30 and 5**45 > 2**104 and 3 * 16 + 13 == 45 + 16)
    check("5^45 / 2^4 = 5^45/16 > 2^100", 5**45 > 16 * 2**100)
    check("p >= 7: (6p+1)^p >= 43^7 > 2^35 and p^(2p-1) >= 7^13 > 2^35", 43**7 > 2**35 and 7**13 > 2**35)

    # Hand calculation mod 11
    vals = [_P(5, -2, e, f) % 11 for (e, f) in [(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 1)]]
    check("P_5(-2, e, f) mod 11 for the six pairs == 2, 10, 9, 1, 10, 3", vals == [2, 10, 9, 1, 10, 3], f"values={vals}")
    check("5^(-1) == -2 (mod 11)", (5 * 9) % 11 == 1 and (-2) % 11 == 9)
    check("5^9 * 11^5 == 314,552,734,375 > 2^38", 5**9 * 11**5 == 314_552_734_375 and 5**9 * 11**5 > 2**38)
    check("2^(5*38 - 4) == 2^186 and (2^38)^5 / 2^4 == 2^186", 5 * 38 - 4 == 186 and (2**38) ** 5 // 2**4 == 2**186)
    check("L(5, 11) > 2^186", _L(5, 11) > 2**186)

    # Finite certificate: Lean-equivalent tests
    check("firstTest(5, 11) == true", first_test(5, 11))
    check("firstTest(7, 29) == true", first_test(7, 29))
    five = [(5, 11, 9), (5, 61, 49), (5, 71, 57), (5, 101, 81)]
    seven = [(7, 29, 25), (7, 71, 61)]
    for p, q, d in five + seven:
        S = _powers(p, q)
        zeros = sum(1 for e in S for f in S if _P(p, d, e, f) % q == 0)
        check(f"secondTest({p}, {q}, {d}) == true; |S|^2 == {len(S)**2}, zero count == {zeros}",
              second_test(p, q, d) and zeros == 0)
    rows = {(5, 11): 9, (5, 61): 169, (5, 71): 225, (5, 101): 441, (7, 29): 25, (7, 71): 121}
    check("Table |S|^2 values 9, 169, 225, 441, 25, 121 match",
          all(len(_powers(p, q)) ** 2 == v for (p, q), v in rows.items()))
    check("Nonzero pth powers: S* = {+-1} mod 11 (p=5), {+-1, +-12} mod 29 (p=7)",
          sorted(a for a in _powers(5, 11) if a) == [1, 10] and sorted(a for a in _powers(7, 29) if a) == [1, 12, 17, 28])

    # Size bounds, as in CeilingChecks.sizes
    L51 = _L(5, 1)
    check("2^100 < L(5, 1) < 2^101", 2**100 < L51 < 2**101, f"log2 L = {L51.bit_length() - 1}")
    L511 = _L(5, 11)
    check("2^186 < L(5, 11) < 2^187", 2**186 < L511 < 2**187)
    L5 = _L(5, 11 * 61 * 71 * 101)
    check("2^655 < L(5, 11*61*71*101) < 2^656", 2**655 < L5 < 2**656)
    check("2^788 < L(7, 29*71)", 2**788 < _L(7, 29 * 71))
    check("2^723 < 67^121 / 2^10", 2**723 < 67**121 // 2**10)
    check("2^789 < L(11, 1)", 2**789 < _L(11, 1))
    check("p >= 11: min(67^11, 11^21) > 2^66", min(67**11, 11**21) > 2**66)

    # Reduction (*): K = 19 -> 2^184, K = 66 -> 2^654; lattice T > 32
    check("10*19 - 6 == 184 and 10*66 - 6 == 654", 10 * 19 - 6 == 184 and 10 * 66 - 6 == 654)
    check("T^(1/5)/2 > 1 for T > 32 (since 2^5 = 32)", 33 ** 0.2 / 2 > 1 and 2**5 == 32)

    # One-layer model
    v = 0.5 + (0.5 + 2.020 / math.log(2.0)) / 655
    check("1/2 + (1/2 + 2.020/log 2)/655 = 0.505213...", abs(v - 0.505213) < 5e-7 and v > 0.5,
          f"value={v:.9f}")
    check("0.505213 is the correctly rounded value (printed with \\approx) and exceeds 1/2", round(v, 6) == 0.505213 and v > 0.5)

def _clean_tex_int(s: str) -> int:
    cleaned = s.replace("{,}", "").replace("\\,", "").replace(",", "").replace(" ", "")
    return int(cleaned)


def verify_tex_consistency(tex_path: str | None = None) -> None:
    print("\n9. TeX source consistency audit (direct parsing of paper/flt-simplification.tex)")
    import os
    import re

    tex = tex_path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "flt-simplification.tex")
    if not os.path.exists(tex):
        check("paper/flt-simplification.tex found for TeX consistency audit", False, tex)
        return
    src = open(tex, encoding="utf-8").read()

    # --- 9a. Theorem 2.5 printed comparison: 5^{10} = 9,765,625 > 8,388,608 = 2^{23} ---
    m_thm25 = re.search(
        r"5\^\{10\}\s*=\s*([0-9{,}\\,]+)\s*>\s*([0-9{,}\\,]+)\s*=\s*2\^\{23\}",
        src,
    )
    if m_thm25:
        lhs_int = _clean_tex_int(m_thm25.group(1))
        rhs_int = _clean_tex_int(m_thm25.group(2))
        check(
            "TeX Theorem 2.5: printed 5^{10} and 2^{23} values match exact integers",
            lhs_int == 5**10 and rhs_int == 2**23 and lhs_int > rhs_int,
            f"5^10={lhs_int:,}, 2^23={rhs_int:,}",
        )
    else:
        check("TeX Theorem 2.5: 5^{10} = ... > ... = 2^{23} found", False)

    # --- 9b. Remark 3.2 printed bounds: 2^{36}, 147^5, 148^5, and z <= 147 ---
    m_rem32 = re.search(
        r"2\^\{36\}\s*=\s*([0-9{,}\\,]+).*?147\^5\s*=\s*([0-9{,}\\,]+).*?148\^5\s*=\s*([0-9{,}\\,]+).*?gives\s*\$z\\le\s*([0-9{,}\\,]+)\$",
        src,
        re.S,
    )
    if m_rem32:
        v_236 = _clean_tex_int(m_rem32.group(1))
        v_147 = _clean_tex_int(m_rem32.group(2))
        v_148 = _clean_tex_int(m_rem32.group(3))
        z_cap = _clean_tex_int(m_rem32.group(4))
        check(
            "TeX Remark 3.2: printed 2^{36}, 147^5, 148^5 and z <= 147 match exact values",
            v_236 == 2**36
            and v_147 == 147**5
            and v_148 == 148**5
            and z_cap**5 < 2**36 < (z_cap + 1) ** 5,
            f"2^36={v_236:,}, z_cap={z_cap}",
        )
    else:
        check("TeX Remark 3.2: 2^{36}, 147^5, 148^5, z <= N found", False)

    # --- 9c. Table 3 (tab:fiber): parse every row and verify all 6 numeric columns + last column ---
    m_tab3 = re.search(
        r"\\begin\{tabular\}\{@\{\}rrrrrrl@\{\}\}(.*?)\\end\{tabular\}(.*?)\\label\{tab:fiber\}",
        src,
        re.S,
    )
    if m_tab3:
        body3, cap3 = m_tab3.group(1), m_tab3.group(2)
        q = 21.0 / 8.0
        expense = 2.020
        cap = 5.0 / 6.0

        def _unit_gain(M: float | None, s_true: bool) -> float:
            d = 1.0 if M is None else (M - 1.0) / M
            sigma = 0.0 if s_true else 0.5 * math.log(2.0)
            return 2.0 * (math.exp(-sigma / 2.0) * math.sqrt(q) * math.sqrt(d * (2.0 - d)) - 1.0) / (q - 1.0)

        rows3 = []
        for raw_line in body3.splitlines():
            line = raw_line.strip()
            if not line or line.startswith("\\") and not line.startswith("$"):
                if not line.startswith("$\\infty$"):
                    continue
            if "&" not in line or "\\mathrm{unitGain}" in line:
                continue
            cols = [c.strip().rstrip("\\").strip() for c in line.split("&")]
            if len(cols) != 7:
                continue
            rows3.append(cols)

        check("TeX Table 3: parsed all 6 data rows", len(rows3) == 6, f"rows={len(rows3)}")
        expected_Ms: list[int | None] = [4, 5, 7, 11, 37, None]
        for idx, cols in enumerate(rows3):
            m_str = cols[0].strip("$").strip()
            M_val: int | None = None if m_str == "\\infty" else int(m_str)
            ut_str = cols[1].strip("$").strip()
            uf_str = cols[2].strip("$").strip()
            j_str = cols[3].strip("$").strip()
            jm_str = cols[4].strip("$").strip()
            beta_str = cols[5].strip("$").strip()
            last_col = cols[6]

            d = 1.0 if M_val is None else (M_val - 1.0) / M_val
            ut = _unit_gain(M_val, True)
            uf = _unit_gain(M_val, False)
            j_M = min(cap * d, 0.5 * (ut + uf))
            beta_exact = (0.5 + expense / math.log(2.0)) / (j_M - 0.5)
            beta_up = math.ceil(beta_exact * 100.0) / 100.0

            ok_row = (
                (idx < len(expected_Ms) and M_val == expected_Ms[idx])
                and ut_str == f"{ut:.6f}"
                and uf_str == f"{uf:.6f}"
                and j_str == f"{j_M:.6f}"
                and jm_str == f"{j_M - 0.5:.6f}"
                and beta_str == f"{beta_up:.2f}"
            )
            if M_val is None:
                ok_row = ok_row and ("---" in last_col)
            elif M_val == 37:
                ok_row = ok_row and ("z<2" in last_col) and (math.floor(2.0 ** (beta_up / 37)) == 1)
            else:
                m_last = re.search(r"z\\le\s*([0-9{,}\\,]+)\$\s*for exponent\s*\$(\d+)\$", last_col)
                if m_last:
                    printed_z = _clean_tex_int(m_last.group(1))
                    printed_p = int(m_last.group(2))
                    ok_row = ok_row and (printed_z == math.floor(2.0 ** (beta_up / printed_p)))
                else:
                    ok_row = False

            check(
                f"TeX Table 3 row M = {'inf' if M_val is None else M_val} matches recomputed values",
                ok_row,
                f"j={j_str}, beta={beta_str}, last={last_col}",
            )

        m_cap_74 = re.search(r"\\lfloor\s*2\^\{74/5\}\\rfloor\s*=\s*([0-9{,}\\,]+)", cap3)
        if m_cap_74:
            v74 = _clean_tex_int(m_cap_74.group(1))
            check(
                "TeX Table 3 caption: floor(2^{74/5}) matches printed value",
                v74 == math.floor(2.0 ** (74.0 / 5.0)),
                f"printed={v74:,}",
            )
        else:
            check("TeX Table 3 caption: floor(2^{74/5}) found", False)
    else:
        check("TeX Table 3 (tab:fiber) found", False)

    # --- 9d. Table 4 (tab:onelayer): verify printed suprema and thresholds ---
    m_tab4 = re.search(
        r"\\begin\{tabular\}\{llcc\}(.*?)\\end\{tabular\}.*?\\label\{tab:onelayer\}",
        src,
        re.S,
    )
    if m_tab4:
        body4 = m_tab4.group(1)
        expected_tab4 = [
            ("Fiber.three", "0.63397\\ldots", "$2/3$"),
            ("Fiber.four", "$1/2$", "$1/2$"),
            ("Fiber.six", "0.32079\\ldots", "$1/3$"),
            ("Cover $X$", "0.08019\\ldots", "$1/12$"),
        ]
        for label4, sup_tok, thr_tok in expected_tab4:
            ok4 = (label4 in body4) and (sup_tok in body4) and (thr_tok in body4)
            check(f"TeX Table 4 row ({label4}) printed supremum and threshold present", ok4, f"{sup_tok}, {thr_tok}")
    else:
        check("TeX Table 4 (tab:onelayer) found", False)

    # --- 9e. Appendix B printed bounds ---
    m_appb5 = re.search(r"\\paragraph\{Exponent five\.\}.*?Here \$z\\le\s*([0-9{,}\\,]+)\$.*?2z\\le\s*([0-9{,}\\,]+)", src, re.S)
    if m_appb5:
        z5 = _clean_tex_int(m_appb5.group(1))
        two_z5 = _clean_tex_int(m_appb5.group(2))
        check(
            "TeX Appendix B (p=5): printed z <= 28526 and 2z <= 57052 match 2^74 bound",
            z5**5 < 2**74 < (z5 + 1) ** 5 and two_z5 == 2 * z5,
            f"z5={z5}, 2z5={two_z5}",
        )
    else:
        check("TeX Appendix B (p=5) bounds found", False)

    m_appb7 = re.search(
        r"\\paragraph\{Exponent seven\.\}.*?Here \$z\\le\s*([0-9{,}\\,]+)\$.*?x\+y<([0-9{,}\\,]+).*?2z=1\+128\+2187=([0-9{,}\\,]+)",
        src,
        re.S,
    )
    if m_appb7:
        z7 = _clean_tex_int(m_appb7.group(1))
        two_z7 = _clean_tex_int(m_appb7.group(2))
        sum7 = _clean_tex_int(m_appb7.group(3))
        check(
            "TeX Appendix B (p=7): printed z <= 1521, 2z = 3042, and 1+128+2187 = 2316 match",
            z7**7 < 2**74 < (z7 + 1) ** 7 and two_z7 == 2 * z7 and sum7 == 1 + 2**7 + 3**7,
            f"z7={z7}, 2z7={two_z7}, sum={sum7}",
        )
    else:
        check("TeX Appendix B (p=7) bounds found", False)

    # --- 9f. Appendix C printed 5^9 * 11^5, certificate table, and 0.505213 ---
    m_c_prod = re.search(r"5\^9\s*11\^5\s*=\s*([0-9{,}\\,]+)\s*>\s*2\^\{38\}", src)
    if m_c_prod:
        prod_val = _clean_tex_int(m_c_prod.group(1))
        check(
            "TeX Appendix C: printed 5^9 * 11^5 matches exact value",
            prod_val == 5**9 * 11**5 and prod_val > 2**38,
            f"printed={prod_val:,}",
        )
    else:
        check("TeX Appendix C: 5^9 11^5 = ... > 2^{38} found", False)

    m_c_arr = re.search(r"\\begin\{array\}\{rrr\|rr\}(.*?)\\end\{array\}", src, re.S)
    if m_c_arr:
        c_rows = re.findall(r"(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)", m_c_arr.group(1))
        check("TeX Appendix C certificate table: parsed all 6 rows", len(c_rows) == 6, f"rows={len(c_rows)}")
        all_c_ok = True
        for ps, qs, ds, s2s, zcs in c_rows:
            p_i, q_i, d_i, s2_i, zc_i = int(ps), int(qs), int(ds), int(s2s), int(zcs)
            S = _powers(p_i, q_i)
            zeros = sum(1 for e in S for f in S if _P(p_i, d_i, e, f) % q_i == 0)
            row_ok = second_test(p_i, q_i, d_i) and len(S) ** 2 == s2_i and zeros == zc_i == 0
            all_c_ok = all_c_ok and row_ok
        check("TeX Appendix C certificate table: every printed (p, q, d, |S|^2, zeros) row verified", all_c_ok)
    else:
        check("TeX Appendix C certificate table found", False)

    m_c_thr = re.search(r"j\\ge\s*1/2\+\(1/2\+2\.020/\\log 2\)/655\\approx\s*([0-9.]+)", src)
    if m_c_thr:
        v_thr = 0.5 + (0.5 + 2.020 / math.log(2.0)) / 655
        check(
            "TeX Appendix C: printed one-layer threshold 0.505213 matches recomputed value",
            m_c_thr.group(1) == f"{round(v_thr, 6):.6f}",
            f"printed={m_c_thr.group(1)}, exact={v_thr:.9f}",
        )
    else:
        check("TeX Appendix C: one-layer threshold found", False)


def main() -> int:
    import argparse

    parser = argparse.ArgumentParser(description="Verify numerical, algebraic, and TeX-consistency claims in flt-simplification.tex.")
    parser.add_argument("--tex", default=None, help="Optional path to flt-simplification.tex (defaults to ../paper/flt-simplification.tex)")
    args = parser.parse_args()

    verify_theorem_2_5()
    verify_section_3()
    verify_table_3()
    verify_section_5()
    verify_section_4_monotonicity()
    verify_independent_parameters()
    verify_decimal_audit(args.tex)
    verify_appendix_b()
    verify_appendix_c()
    verify_tex_consistency(args.tex)
    print()
    if FAILURES == 0:
        print("ALL CHECKS PASSED.")
        return 0
    print(f"{FAILURES} CHECK(S) FAILED.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
