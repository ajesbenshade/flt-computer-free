/-
Unified exclusion of primitive solutions of x^p + y^p = z^p for every prime
p ≥ 5, and Mathlib's `FermatLastTheorem` conditional only on `G`.
This file is compiled in the openai/math Lake environment together with
ParityLemma.lean and Direct74.lean; it does not duplicate either source.

`prime_ge_five` is Appendix B of the note: (rationalBounds G).c4_lt gives
z^p < 2^74, the parity bound gives p(p-1) < 74 for odd p, and the remaining
primes 5 and 7 are excluded by Direct74.exponent5 and Direct74.exponent7.

`flt_of_G` proves `G → FermatLastTheorem`. It does not prove `G` itself.
The implication remains conditional on `Global Shape.Local` from openai/math.
Exponent 4 and the reduction to odd primes come from Mathlib; exponent 3 is
`fermatLastTheoremThree`; primes p ≥ 5 are `prime_ge_five`.

Both theorems were contributed by Yanush Feshter (@YaffFesh):
https://x.com/YaffFesh/status/2135417615300346196
`prime_ge_five` was drafted with Claude and verified on main@74931d9.
`flt_of_G` was written with Claude Opus 5.5.

Inside a checkout of openai/math at 25d68c0, after
  lake build OAI.NumberTheory.Beal.Cyclic.Rational
copy ParityLemma.lean, Direct74.lean, and PrimeGeFive.lean into lean/ and run:
  lake env lean -o .lake/build/lib/lean/ParityLemma.olean ParityLemma.lean
  lake env lean -o .lake/build/lib/lean/Direct74.olean Direct74.lean
  lake env lean PrimeGeFive.lean
-/
import Direct74
import ParityLemma
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

namespace OAI.NumberTheory.Beal.Direct74

open Cyclic

/-- Exclude primitive solutions of `x^p + y^p = z^p` for every prime `p ≥ 5`,
assuming `Global Shape.Local`. Uses `ceiling` (`z^p < 2^74`) and, for `p ≥ 11`,
`ParityLemma.mul_pred_lt_of_pow_lt`. The cases `p = 5` and `p = 7` are
`exponent5` and `exponent7`.

Contributed by Yanush Feshter (`@YaffFesh`):
https://x.com/YaffFesh/status/2135417615300346196 -/
theorem prime_ge_five (G : Global Shape.Local) {p x y z : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (xy : x.Coprime y) (xz : x.Coprime z)
    (yz : y.Coprime z) (eq : x^p + y^p = z^p) : False := by
  by_cases h11 : p ≤ 10
  · interval_cases p
    · exact exponent5 G hx hy xy xz yz eq
    · exact absurd hp (by decide)
    · exact exponent7 G hx hy xy xz yz eq
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  · have hodd : ParityLemma.Odd p := by
      unfold ParityLemma.Odd
      by_contra hne
      have h2 : 2 ∣ p := by omega
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hc := ceiling G (by omega : 4 ≤ p) hx hy xy xz yz eq
    have hlt := ParityLemma.mul_pred_lt_of_pow_lt hodd (by omega) hx hy xy xz yz eq hc
    have : 11 * 10 ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

#print axioms prime_ge_five

/-! ### Extension: Mathlib's full `FermatLastTheorem`, conditional only on `G`. -/

set_option autoImplicit false

/-- If a prime dividing two of `a, b, c` always divides the third, then
`gcd {a, b, c} = 1` makes `a` and `b` coprime. -/
private lemma coprime_of_finset_gcd {a b c : ℕ}
    (hg : ({a, b, c} : Finset ℕ).gcd id = 1)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b → q ∣ c) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro q hq ha hb
  have hc := h q hq ha hb
  have hd : q ∣ ({a, b, c} : Finset ℕ).gcd id := by
    apply Finset.dvd_gcd
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  rw [hg] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Fermat's Last Theorem (Mathlib's statement), conditional only on `G`.
This proves `G → FermatLastTheorem`. It does not prove `G`.
Exponent 4 and the reduction to odd primes come from
`FermatLastTheorem.of_odd_primes` (which uses `fermatLastTheoremFour`);
exponent 3 is `fermatLastTheoremThree`; primes `p ≥ 5` are `prime_ge_five`
after Mathlib's reduction to `gcd {a, b, c} = 1`.

Contributed by Yanush Feshter (`@YaffFesh`), written with Claude Opus 5.5. -/
theorem flt_of_G (G : Global Shape.Local) : FermatLastTheorem := by
  apply FermatLastTheorem.of_odd_primes
  intro p hp hodd
  by_cases h3 : p = 3
  · subst h3
    exact fermatLastTheoremThree
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨k, rfl⟩ := hodd
    omega
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hg heq
  have hn : p ≠ 0 := hp.ne_zero
  -- A prime dividing two of `a, b, c` divides the third.
  have hab : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b → q ∣ c := fun q hq h1 h2 =>
    hq.dvd_of_dvd_pow (n := p) (heq ▸ dvd_add (dvd_pow h1 hn) (dvd_pow h2 hn))
  have hac : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ c → q ∣ b := fun q hq h1 h2 =>
    hq.dvd_of_dvd_pow (n := p)
      ((Nat.dvd_add_right (dvd_pow h1 hn)).mp (heq ▸ dvd_pow h2 hn))
  have hbc : ∀ q : ℕ, q.Prime → q ∣ b → q ∣ c → q ∣ a := fun q hq h1 h2 =>
    hq.dvd_of_dvd_pow (n := p)
      ((Nat.dvd_add_left (dvd_pow h1 hn)).mp (heq ▸ dvd_pow h2 hn))
  have hg' : ({a, c, b} : Finset ℕ).gcd id = 1 := by
    rw [show ({a, c, b} : Finset ℕ) = {a, b, c} by ext; simp; tauto]; exact hg
  have hg'' : ({b, c, a} : Finset ℕ).gcd id = 1 := by
    rw [show ({b, c, a} : Finset ℕ) = {a, b, c} by ext; simp; tauto]; exact hg
  have xy : a.Coprime b := coprime_of_finset_gcd hg hab
  have xz : a.Coprime c := coprime_of_finset_gcd hg' hac
  have yz : b.Coprime c := coprime_of_finset_gcd hg'' hbc
  exact prime_ge_five G hp hp5 (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    xy xz yz heq

#print axioms flt_of_G

end OAI.NumberTheory.Beal.Direct74
