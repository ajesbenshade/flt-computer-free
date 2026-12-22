/- Direct application of the public c4_lt inequality from openai/math 25d68c0.
In lean/ run lake build OAI.NumberTheory.Beal.Cyclic.Rational
then lake env lean Direct74.lean. No other local Lean files are needed. -/
import OAI.NumberTheory.Beal.Cyclic.Rational
set_option maxHeartbeats 2000000
namespace OAI.NumberTheory.Beal.Direct74

private lemma residues (n : ℕ) :
    n^5 % 5 = n % 5 ∧ (5 ∣ n ∨ n^5 % 25 = 1 ∨ n^5 % 25 = 24 ∨
      n^5 % 25 = 7 ∨ n^5 % 25 = 18) := by
  have h : ∀ r : Fin 25, r.val^5 % 5 = r.val % 5 ∧ (5 ∣ r.val ∨
      r.val^5 % 25 = 1 ∨ r.val^5 % 25 = 24 ∨ r.val^5 % 25 = 7 ∨
      r.val^5 % 25 = 18) := by decide
  have e := h ⟨n%25, by omega⟩
  have t : (n%25)^5 % 25 = n^5 % 25 :=
    Nat.ModEq.pow 5 (show n%25 ≡ n [MOD 25] from Nat.mod_mod n 25)
  simp only at e
  omega

-- Both expansions give the same cofactor residue modulo 5d.
private lemma factor {a b d : ℕ} (hd : 0 < d)
    (eq : a^5 + b^5 = (d+b)^5 ∨ ∃ c : ℕ, d = c+b ∧ a^5 = c^5+b^5) :
    ∃ q : ℕ, d*q = a^5 ∧ ∃ k : ℤ,
      (q : ℤ) = 5*b^4 + 5*d*k + (d : ℤ)^4 := by
  have aux : ∃ k : ℤ, (a : ℤ)^5 = d * (5*(b : ℤ)^4 + 5*d*k + (d : ℤ)^4) := by
    rcases eq with h | ⟨c,rfl,h⟩
    · use 2*(b:ℤ)^3 + 2*d*b^2 + (d:ℤ)^2*b
      zify at h
      linear_combination h
    · use -2*(b:ℤ)^3 + 2*((c:ℤ)+b)*b^2 - ((c:ℤ)+b)^2*b
      zify at h
      push_cast
      linear_combination h
  obtain ⟨k,hk⟩ := aux
  have dvd : d ∣ a^5 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨_, hk⟩
  obtain ⟨q,hq⟩ := dvd
  refine ⟨q,hq.symm,k,?_⟩
  zify at hq
  exact mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) (hq.symm.trans hk)

-- A multiple of five forces 625 | d. Otherwise d is a fifth power.
private lemma classify {a b d : ℕ} (hd : 0 < d) (bound : d ≤ 57052)
    (cop : a.Coprime b)
    (eq : a^5 + b^5 = (d+b)^5 ∨ ∃ c : ℕ, d = c+b ∧ a^5 = c^5+b^5) :
    (5 ∣ a ∧ 625 ∣ d ∧ ¬25 ∣ a) ∨
    (¬5 ∣ a ∧ (∃ t : ℕ, d = t^5)) := by
  obtain ⟨q,hq,k,hk⟩ := factor hd eq
  have p : Nat.Prime 5 := by decide
  have db : d.Coprime b := Nat.Coprime.of_dvd_left
    (show d ∣ a^5 from ⟨q,hq.symm⟩) (cop.pow_left 5)
  by_cases ha : 5 ∣ a
  · have dd : 5 ∣ d := by
      have fa := (residues a).1
      have fb := (residues b).1
      rcases eq with e | ⟨c,rfl,e⟩
      · have := (residues (d+b)).1
        omega
      · have := (residues c).1
        omega
    have hb : ¬5 ∣ b^4 := p.coprime_iff_not_dvd.mp
      ((Nat.Coprime.of_dvd_left ha cop).pow_right 4)
    have h25 : (25:ℤ) ∣ (q:ℤ)-5*(b:ℤ)^4 := by
      obtain ⟨r,hr⟩ := dd
      rw [hk, hr]
      push_cast
      use (r:ℤ)*k + 25*(r:ℤ)^4
      ring
    have dq : 5 ∣ q := by omega
    obtain ⟨s,hs⟩ := dq
    have hbZ : ¬(5:ℤ) ∣ (b:ℤ)^4 := by exact_mod_cast hb
    have ns : ¬5 ∣ s := by omega
    have cs := p.coprime_iff_not_dvd.mpr ns
    have e : 5 * (d*s) = a^5 := by rw [← hq,hs]; ring
    have small : 625 ∣ d*s := by
      have w := pow_dvd_pow_of_dvd ha 5
      rw [← e] at w
      norm_num at w
      omega
    refine Or.inl ⟨ha,(cs.pow_left 4).dvd_of_dvd_mul_right small,?_⟩
    intro bad
    have w := pow_dvd_pow_of_dvd bad 5
    rw [← e] at w
    norm_num at w
    have big : 1953125 ∣ d*s := by omega
    have : 1953125 ∣ d := (cs.pow_left 9).dvd_of_dvd_mul_right big
    omega
  · have nd : ¬5 ∣ d := fun f => ha (p.dvd_of_dvd_pow (dvd_trans f ⟨q,hq.symm⟩))
    have cc := (p.coprime_iff_not_dvd.mpr nd).symm.mul_right (db.pow_right 4)
    have cq : d.Coprime q := by
      have gg : (d.gcd q : ℤ) ∣ 5*(b:ℤ)^4 := by
        obtain ⟨i,hi⟩ := Nat.gcd_dvd_left d q
        obtain ⟨j,hj⟩ := Nat.gcd_dvd_right d q
        zify at hi hj
        use (j:ℤ) - 5*i*k - i*(d:ℤ)^3
        linear_combination hj - hk - (5*k + (d:ℤ)^3)*hi
      have g : d.gcd q ∣ 5*b^4 := by exact_mod_cast gg
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one
        (by simpa [cc.gcd_eq_one] using Nat.dvd_gcd (Nat.gcd_dvd_left d q) g))
    have u : IsUnit (gcd d q) := by
      change IsUnit (Nat.gcd d q)
      rw [cq.gcd_eq_one]; exact isUnit_one
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow u hq
    exact Or.inr ⟨ha,t,ht⟩

private def small (d : ℕ) : Prop := ∃ t : ℕ, d = t^5

private lemma rem {a : ℕ} (ha : small a) :
    a % 25 = 0 ∨ a % 25 = 1 ∨ a % 25 = 24 ∨ a % 25 = 7 ∨ a % 25 = 18 := by
  obtain ⟨t,rfl⟩ := ha
  rcases (residues t).2 with h|h
  · have w := pow_dvd_pow_of_dvd h 5
    norm_num at w
    omega
  · exact .inr h

private lemma same {a b : ℕ} (ha : small a) (hb : small b)
    (h : a % 5 = b % 5) : a % 25 = b % 25 := by
  have := rem ha
  have r := rem hb
  omega

private lemma opposite {a b : ℕ} (ha : small a) (hb : small b)
    (h : 5 ∣ a+b) : 25 ∣ a+b := by
  have := rem ha
  have r := rem hb
  omega

/-- The elementary endgame, independent of the height theorem. -/
theorem bounded {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (bound : z ≤ 28526) (eq : x^5 + y^5 = z^5) : False := by
  have dx : x < z := (Nat.pow_left_strictMono (n:=5) (by decide)).lt_iff_lt.mp
    (show x^5 < z^5 by rw [← eq]; exact Nat.lt_add_of_pos_right (by positivity))
  have dy : y < z := (Nat.pow_left_strictMono (n:=5) (by decide)).lt_iff_lt.mp
    (show y^5 < z^5 by rw [← eq]; exact Nat.lt_add_of_pos_left (by positivity))
  have one : 5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z := by
    have a := (residues x).2
    have b := (residues y).2
    have c := (residues z).2
    omega
  have X := classify (d:=z-y) (by omega) (by omega) xy
    (.inl (by rw [Nat.sub_add_cancel dy.le, eq]))
  have Y := classify (d:=z-x) (by omega) (by omega) xy.symm
    (.inl (by rw [Nat.sub_add_cancel dx.le, add_comm (y^5), eq]))
  have Z := classify (d:=x+y) (by omega) (by omega) yz.symm
    (.inr ⟨x,rfl,eq.symm⟩)
  have excl {a b : ℕ} (c : a.Coprime b) (f : 5 ∣ a) : ¬5 ∣ b :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left f c)
  rcases one with f | f | f
  · obtain ⟨_,dd,nx⟩ := X.resolve_right (fun h => h.1 f)
    have s : small (z-x) := (Y.resolve_left (fun h => excl xy f h.1)).2
    have t : small (x+y) := (Z.resolve_left (fun h => excl xz f h.1)).2
    have e := same s t (by omega)
    omega
  · obtain ⟨_,dd,ny⟩ := Y.resolve_right (fun h => h.1 f)
    have s : small (z-y) := (X.resolve_left (fun h => excl xy.symm f h.1)).2
    have t : small (x+y) := (Z.resolve_left (fun h => excl yz f h.1)).2
    have e := same s t (by omega)
    omega
  · obtain ⟨_,dd,nz⟩ := Z.resolve_right (fun h => h.1 f)
    have s : small (z-y) := (X.resolve_left (fun h => excl xz.symm f h.1)).2
    have t : small (z-x) := (Y.resolve_left (fun h => excl yz.symm f h.1)).2
    have e := opposite s t (by omega)
    omega

open Cyclic

private lemma factor7 {a b d : ℕ} (hd : 0 < d)
    (eq : a^7 + b^7 = (d+b)^7 ∨ ∃ c : ℕ, d = c+b ∧ a^7 = c^7+b^7) :
    ∃ q : ℕ, d*q = a^7 ∧ ∃ k : ℤ,
      (q : ℤ) = 7*b^6 + 7*d*k + (d : ℤ)^6 := by
  have aux : ∃ k : ℤ, (a : ℤ)^7 = d * (7*(b : ℤ)^6 + 7*d*k + (d : ℤ)^6) := by
    rcases eq with h | ⟨c,rfl,h⟩
    · use 3*(b:ℤ)^5 + 5*d*b^4 + 5*(d:ℤ)^2*b^3 + 3*(d:ℤ)^3*b^2 + (d:ℤ)^4*b
      zify at h
      linear_combination h
    · let w : ℤ := (c:ℤ)+b
      use -3*(b:ℤ)^5 + 5*w*b^4 - 5*w^2*b^3 + 3*w^3*b^2 - w^4*b
      zify at h
      dsimp [w]
      linear_combination h
  obtain ⟨k,hk⟩ := aux
  have dvd : d ∣ a^7 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨_, hk⟩
  obtain ⟨q,hq⟩ := dvd
  refine ⟨q,hq.symm,k,?_⟩
  zify at hq
  exact mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) (hq.symm.trans hk)

private lemma classify7 {a b d : ℕ} (hd : 0 < d) (bound : d ≤ 3042)
    (cop : a.Coprime b)
    (eq : a^7 + b^7 = (d+b)^7 ∨ ∃ c : ℕ, d = c+b ∧ a^7 = c^7+b^7) :
    d = 1 ∨ d = 128 ∨ d = 2187 := by
  obtain ⟨q,hq,k,hk⟩ := factor7 hd eq
  have p : Nat.Prime 7 := by decide
  have db : d.Coprime b := Nat.Coprime.of_dvd_left
    (show d ∣ a^7 from ⟨q,hq.symm⟩) (cop.pow_left 7)
  by_cases dd : 7 ∣ d
  · have ha := p.dvd_of_dvd_pow (show 7 ∣ a^7 from dvd_trans dd ⟨q,hq.symm⟩)
    have hb : ¬7 ∣ b^6 := p.coprime_iff_not_dvd.mp
      ((Nat.Coprime.of_dvd_left ha cop).pow_right 6)
    have h49 : (49:ℤ) ∣ (q:ℤ)-7*(b:ℤ)^6 := by
      obtain ⟨r,hr⟩ := dd
      rw [hk, hr]
      push_cast
      use (r:ℤ)*k + 2401*(r:ℤ)^6
      ring
    have dq : 7 ∣ q := by omega
    obtain ⟨s,hs⟩ := dq
    have hbZ : ¬(7:ℤ) ∣ (b:ℤ)^6 := by exact_mod_cast hb
    have ns : ¬7 ∣ s := by omega
    have cs := p.coprime_iff_not_dvd.mpr ns
    have e : 7 * (d*s) = a^7 := by rw [← hq,hs]; ring
    have w := pow_dvd_pow_of_dvd ha 7
    rw [← e] at w
    norm_num at w
    have big : 117649 ∣ d*s := by omega
    have : 117649 ∣ d := (cs.pow_left 6).dvd_of_dvd_mul_right big
    omega
  · have nd := dd
    have cc := (p.coprime_iff_not_dvd.mpr nd).symm.mul_right (db.pow_right 6)
    have cq : d.Coprime q := by
      have gg : (d.gcd q : ℤ) ∣ 7*(b:ℤ)^6 := by
        obtain ⟨i,hi⟩ := Nat.gcd_dvd_left d q
        obtain ⟨j,hj⟩ := Nat.gcd_dvd_right d q
        zify at hi hj
        use (j:ℤ) - 7*i*k - i*(d:ℤ)^5
        linear_combination hj - hk - (7*k + (d:ℤ)^5)*hi
      have g : d.gcd q ∣ 7*b^6 := by exact_mod_cast gg
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one
        (by simpa [cc.gcd_eq_one] using Nat.dvd_gcd (Nat.gcd_dvd_left d q) g))
    have u : IsUnit (gcd d q) := by
      change IsUnit (Nat.gcd d q)
      rw [cq.gcd_eq_one]; exact isUnit_one
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow u hq
    have lt : t < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 7
      norm_num at this
      omega
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num at ht <;> omega

theorem bounded7 {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (bound : z ≤ 1521) (eq : x^7 + y^7 = z^7) : False := by
  have dx : x < z := (Nat.pow_left_strictMono (n:=7) (by decide)).lt_iff_lt.mp
    (show x^7 < z^7 by rw [← eq]; exact Nat.lt_add_of_pos_right (by positivity))
  have dy : y < z := (Nat.pow_left_strictMono (n:=7) (by decide)).lt_iff_lt.mp
    (show y^7 < z^7 by rw [← eq]; exact Nat.lt_add_of_pos_left (by positivity))
  have X := classify7 (d:=z-y) (by omega) (by omega) xy
    (.inl (by rw [Nat.sub_add_cancel dy.le, eq]))
  have Y := classify7 (d:=z-x) (by omega) (by omega) xy.symm
    (.inl (by rw [Nat.sub_add_cancel dx.le, add_comm (y^7), eq]))
  have Z := classify7 (d:=x+y) (by omega) (by omega) yz.symm
    (.inr ⟨x,rfl,eq.symm⟩)
  have ne : x ≠ y := by
    intro e
    subst y
    have t : x = 1 := by simpa using xy
    have w := Nat.pow_le_pow_left (show 2 ≤ z by omega) 7
    rw [t] at eq
    norm_num at w eq
    omega
  have ex : 2 ∣ z → ¬2 ∣ x := fun h =>
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h xz.symm)
  have ey : 2 ∣ z → ¬2 ∣ y := fun h =>
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h yz.symm)
  omega

#print axioms bounded
#print axioms bounded7

theorem ceiling (G : Global Shape.Local) {x y z p : ℕ} (hp : 4 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (xy : x.Coprime y) (xz : x.Coprime z)
    (yz : y.Coprime z) (eq : x^p + y^p = z^p) : z^p < 2^74 := by
  have hz : 0 < z := by
    by_contra! bad
    have := Nat.eq_zero_of_le_zero bad
    rw [this, zero_pow (by omega : p ≠ 0)] at eq
    exact (show 0 < x^p+y^p by positivity).ne' eq
  have h : PrimitiveSum (z^p) (x^p) (y^p) :=
    ⟨by positivity, by positivity, by positivity,
      (xz.symm.pow_left p).pow_right p, (xy.pow_left p).pow_right p,
      (yz.symm.pow_left p).pow_right p, .inl eq.symm⟩
  exact lt_of_le_of_lt (le_max_left _ _) ((rationalBounds G).c4_lt h
    ((Full.pow hz p).mono hp) ((Full.pow hx p).mono hp) ((Full.pow hy p).mono hp))

#print axioms ceiling

theorem exponent5 (G : Global Shape.Local) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (xy : x.Coprime y) (xz : x.Coprime z)
    (yz : y.Coprime z) (eq : x^5 + y^5 = z^5) : False := by
  have b := ceiling G (by decide) hx hy xy xz yz eq
  apply bounded hx hy xy xz yz _ eq
  by_contra! bad
  exact b.not_ge (le_trans (show (2:ℕ)^74 ≤ 28527^5 by decide)
    (Nat.pow_le_pow_left bad 5))

#print axioms exponent5

theorem exponent7 (G : Global Shape.Local) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (xy : x.Coprime y) (xz : x.Coprime z)
    (yz : y.Coprime z) (eq : x^7 + y^7 = z^7) : False := by
  have b := ceiling G (by decide) hx hy xy xz yz eq
  apply bounded7 hx hy xy xz yz _ eq
  by_contra! bad
  exact b.not_ge (le_trans (show (2:ℕ)^74 ≤ 1522^7 by decide)
    (Nat.pow_le_pow_left bad 7))

#print axioms exponent7
end OAI.NumberTheory.Beal.Direct74
