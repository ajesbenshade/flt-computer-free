/-
Parity lower bound (Lemma 2.2 of the note). Lean 4.34.1, `import Std` only.
If p ≥ 3 is prime and x, y, z are positive pairwise coprime integers with
x^p + y^p = z^p, then z > 2^{p-1}. The same comparison excludes every prime
p ≥ 7 once a height bound z^p < 2^{42} is assumed. This file does not prove
any upper height bound, and it does not prove FLT.
Run: lean ParityLemma.lean
-/
import Std

namespace ParityLemma

/-- Primality as used in the paper: `n ≥ 2` and the only positive divisors are `1` and `n`. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

def Odd (n : Nat) : Prop := n % 2 = 1
def Even (n : Nat) : Prop := n % 2 = 0

def oddInt (n : Int) : Prop := n % 2 = 1
def evenInt (n : Int) : Prop := n % 2 = 0

theorem odd_or_even (n : Nat) : Odd n ∨ Even n :=
  (Nat.mod_two_eq_zero_or_one n).symm

theorem odd_iff_not_even (n : Nat) : Odd n ↔ ¬ Even n := by
  cases Nat.mod_two_eq_zero_or_one n with
  | inl h => simp [Odd, Even, h]
  | inr h => simp [Odd, Even, h]

theorem even_iff_two_dvd (n : Nat) : Even n ↔ 2 ∣ n :=
  Nat.dvd_iff_mod_eq_zero.symm

theorem odd_mul {a b : Nat} (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  change (a * b) % 2 = 1
  rw [Nat.mul_mod, show a % 2 = 1 from ha, show b % 2 = 1 from hb]

theorem odd_pow {a : Nat} (ha : Odd a) : ∀ k, Odd (a ^ k)
  | 0 => by simp [Odd]
  | k + 1 => by
    simpa [Nat.pow_succ] using odd_mul (odd_pow ha k) ha

theorem odd_add_odd {a b : Nat} (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  change (a + b) % 2 = 0
  rw [Nat.add_mod, show a % 2 = 1 from ha, show b % 2 = 1 from hb]

theorem two_pow_dvd_pow {a k : Nat} (h : 2 ∣ a) : 2 ^ k ∣ a ^ k := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t ^ k, Nat.mul_pow 2 t k⟩

theorem coprime_two_of_odd {n : Nat} (h : Odd n) : Nat.Coprime 2 n := by
  have hgcd : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
  have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) hgcd
  have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by decide)
  have hcases : Nat.gcd 2 n = 1 ∨ Nat.gcd 2 n = 2 := by omega
  cases hcases with
  | inl h1 => exact h1
  | inr h2 =>
    have hdiv : 2 ∣ n := h2 ▸ Nat.gcd_dvd_right 2 n
    have he : Even n := (even_iff_two_dvd n).2 hdiv
    exact ((odd_iff_not_even n).1 h he).elim

theorem coprime_two_pow_of_odd {n k : Nat} (h : Odd n) : Nat.Coprime (2 ^ k) n :=
  (coprime_two_of_odd h).pow_left k

theorem dvd_of_dvd_mul_odd {k m n : Nat} (hn : Odd n) (h : 2 ^ k ∣ m * n) : 2 ^ k ∣ m :=
  (coprime_two_pow_of_odd (k := k) hn).dvd_of_dvd_mul_right h

theorem prime_ge_three_odd {p : Nat} (hp : Prime p) (h3 : 3 ≤ p) : Odd p := by
  cases odd_or_even p with
  | inl ho => exact ho
  | inr he =>
    have h2 : 2 ∣ p := (even_iff_two_dvd p).1 he
    rcases hp.2 2 h2 with h | h
    · cases h
    · omega

/-- `geom a b n = a^{n-1} + a^{n-2} b + ⋯ + b^{n-1}` for `n ≥ 1`, and `0` for `n = 0`. -/
def geom (a b : Int) : Nat → Int
  | 0 => 0
  | n + 1 => a * geom a b n + b ^ n

theorem geom_succ (a b : Int) (n : Nat) : geom a b (n + 1) = a * geom a b n + b ^ n :=
  rfl

theorem pow_sub_pow (a b : Int) : ∀ n, a ^ n - b ^ n = (a - b) * geom a b n
  | 0 => by simp [geom]
  | n + 1 => by
    have ih := pow_sub_pow a b n
    have hsplit :
        a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      grind
    have hdist :
        a * ((a - b) * geom a b n) + (a - b) * b ^ n =
          (a - b) * (a * geom a b n + b ^ n) := by
      grind
    calc
      a ^ (n + 1) - b ^ (n + 1)
          = a * (a ^ n - b ^ n) + (a - b) * b ^ n := hsplit
      _   = a * ((a - b) * geom a b n) + (a - b) * b ^ n := by rw [ih]
      _   = (a - b) * (a * geom a b n + b ^ n) := hdist
      _   = (a - b) * geom a b (n + 1) := by rw [geom_succ]

theorem oddInt_natCast {n : Nat} (h : Odd n) : oddInt n := by
  change (n : Int) % 2 = 1
  have hcast := Int.natCast_emod n 2
  rw [show n % 2 = 1 from h] at hcast
  simpa using hcast.symm

theorem oddInt_mul {a b : Int} (ha : oddInt a) (hb : oddInt b) : oddInt (a * b) := by
  change (a * b) % 2 = 1
  rw [Int.mul_emod, show a % 2 = 1 from ha, show b % 2 = 1 from hb]
  decide

theorem oddInt_pow {a : Int} (ha : oddInt a) : ∀ k, oddInt (a ^ k)
  | 0 => by simp [oddInt]
  | k + 1 => by
    simpa [Int.pow_succ] using oddInt_mul (oddInt_pow ha k) ha

theorem oddInt_neg {a : Int} (ha : oddInt a) : oddInt (-a) := by
  have ha' : a % 2 = 1 := ha
  have hsum : (a + -a) % 2 = 0 := by
    rw [Int.add_right_neg]
    simp
  have hadd : (a + -a) % 2 = (a % 2 + (-a) % 2) % 2 := Int.add_emod a (-a) 2
  have hneg : (-a) % 2 = 0 ∨ (-a) % 2 = 1 := Int.emod_two_eq (-a)
  cases hneg with
  | inl hz =>
    have hbad : (1 + 0) % 2 = 0 := by
      have htmp := hadd.symm.trans hsum
      simp [ha', hz] at htmp
    cases hbad
  | inr ho => exact ho

theorem oddInt_add_odd {a b : Int} (ha : oddInt a) (hb : oddInt b) : evenInt (a + b) := by
  change (a + b) % 2 = 0
  rw [Int.add_emod, show a % 2 = 1 from ha, show b % 2 = 1 from hb]
  decide

theorem evenInt_add_odd {a b : Int} (ha : evenInt a) (hb : oddInt b) : oddInt (a + b) := by
  change (a + b) % 2 = 1
  rw [Int.add_emod, show a % 2 = 0 from ha, show b % 2 = 1 from hb]
  decide

theorem oddInt_natAbs {n : Int} (h : oddInt n) : Odd n.natAbs := by
  have hn : n % 2 = 1 := h
  have hrepr := Int.natAbs_emod n (by decide : (2 : Int) ≠ 0)
  simp [hn] at hrepr
  -- hrepr : 1 = if 0 ≤ n ∨ 2 ∣ n then n.natAbs % 2 else 2 - n.natAbs % 2
  change n.natAbs % 2 = 1
  split at hrepr
  · exact hrepr.symm
  · have hlt : n.natAbs % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

theorem geom_parity (a b : Int) (ha : oddInt a) (hb : oddInt b) :
    ∀ n, (n % 2 = 0 → evenInt (geom a b n)) ∧ (n % 2 = 1 → oddInt (geom a b n))
  | 0 => by
    constructor
    · intro; simp [geom, evenInt]
    · intro h; cases h
  | n + 1 => by
    have ih := geom_parity a b ha hb n
    have hbpow : oddInt (b ^ n) := oddInt_pow hb n
    constructor
    · intro he
      have hn : n % 2 = 1 := by omega
      have hg : oddInt (geom a b n) := ih.2 hn
      have hmul : oddInt (a * geom a b n) := oddInt_mul ha hg
      simpa [geom_succ] using oddInt_add_odd hmul hbpow
    · intro ho
      have hn : n % 2 = 0 := by omega
      have hg : evenInt (geom a b n) := ih.1 hn
      have hmul : evenInt (a * geom a b n) := by
        change (a * geom a b n) % 2 = 0
        rw [Int.mul_emod, show geom a b n % 2 = 0 from hg]
        simp
      simpa [geom_succ] using evenInt_add_odd hmul hbpow

theorem two_pow_dvd_of_odd_cofactor {k : Nat} {m ψ : Int}
    (hψ : oddInt ψ) (h : (2 ^ k : Int) ∣ m * ψ) : (2 ^ k : Int) ∣ m := by
  have hnat : 2 ^ k ∣ m.natAbs * ψ.natAbs := by
    have := Int.ofNat_dvd_left.1 h
    simpa [Int.natAbs_mul] using this
  have hodd : Odd ψ.natAbs := oddInt_natAbs hψ
  have : 2 ^ k ∣ m.natAbs := dvd_of_dvd_mul_odd hodd hnat
  exact Int.ofNat_dvd_left.2 this

theorem pos_of_pow_eq_add {x y z p : Nat} (hx : 0 < x) (_hy : 0 < y)
    (hp : 0 < p) (eq : x ^ p + y ^ p = z ^ p) : 0 < z := by
  cases z with
  | zero =>
    have hz0 : (0 : Nat) ^ p = 0 := Nat.zero_pow hp
    have hxpow : 0 < x ^ p := Nat.pow_pos hx
    have : 0 < x ^ p + y ^ p := Nat.add_pos_left hxpow _
    omega
  | succ _ => exact Nat.succ_pos _

theorem lt_of_pow_add {x y z p : Nat} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (eq : x ^ p + y ^ p = z ^ p) : x < z ∧ y < z := by
  have hxpow : x ^ p < z ^ p := by
    have : 0 < y ^ p := Nat.pow_pos hy
    omega
  have hypow : y ^ p < z ^ p := by
    have : 0 < x ^ p := Nat.pow_pos hx
    omega
  have hp0 : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  exact ⟨(Nat.pow_lt_pow_iff_left hp0).1 hxpow,
         (Nat.pow_lt_pow_iff_left hp0).1 hypow⟩

theorem not_both_even_of_coprime {a b : Nat} (hcop : a.Coprime b)
    (ha : Even a) (hb : Even b) : False := by
  have h2a : 2 ∣ a := (even_iff_two_dvd a).1 ha
  have h2b : 2 ∣ b := (even_iff_two_dvd b).1 hb
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) h2a h2b hcop

theorem exactly_one_even {x y z p : Nat}
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (eq : x ^ p + y ^ p = z ^ p) :
    (Even x ∧ Odd y ∧ Odd z) ∨ (Odd x ∧ Even y ∧ Odd z) ∨ (Odd x ∧ Odd y ∧ Even z) := by
  cases odd_or_even x with
  | inl hxo =>
    cases odd_or_even y with
    | inl hyo =>
      cases odd_or_even z with
      | inl hzo =>
        have hsum : Even (x ^ p + y ^ p) := odd_add_odd (odd_pow hxo p) (odd_pow hyo p)
        have hzp : Odd (z ^ p) := odd_pow hzo p
        have : Even (z ^ p) := eq ▸ hsum
        exact ((odd_iff_not_even _).1 hzp this).elim
      | inr hze => exact Or.inr (Or.inr ⟨hxo, hyo, hze⟩)
    | inr hye =>
      cases odd_or_even z with
      | inl hzo => exact Or.inr (Or.inl ⟨hxo, hye, hzo⟩)
      | inr hze => exact (not_both_even_of_coprime yz hye hze).elim
  | inr hxe =>
    cases odd_or_even y with
    | inl hyo =>
      cases odd_or_even z with
      | inl hzo => exact Or.inl ⟨hxe, hyo, hzo⟩
      | inr hze => exact (not_both_even_of_coprime xz hxe hze).elim
    | inr hye => exact (not_both_even_of_coprime xy hxe hye).elim

theorem natAbs_sub_of_le {a b : Nat} (h : b ≤ a) : ((a : Int) - b).natAbs = a - b := by
  have hcast : (a : Int) - b = ↑(a - b) := (Int.ofNat_sub h).symm
  rw [hcast, Int.natAbs_natCast]

theorem dvd_nat_sub_of_dvd_int {k a b : Nat} (h : b ≤ a)
    (hd : (2 ^ k : Int) ∣ (a : Int) - b) : 2 ^ k ∣ a - b := by
  have := Int.ofNat_dvd_left.1 hd
  rwa [natAbs_sub_of_le h] at this

/-- Core form of the parity bound: only oddness of `p ≥ 3` is used. -/
theorem parity_bound_of_odd {p x y z : Nat}
    (hpodd : Odd p) (hp3 : 3 ≤ p)
    (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (eq : x ^ p + y ^ p = z ^ p) : 2 ^ (p - 1) < z := by
  have hp0 : 0 < p := by omega
  have hlt := lt_of_pow_add hx hy hp0 eq
  have hpar := exactly_one_even xy xz yz eq
  rcases hpar with ⟨hxe, hyo, hzo⟩ | ⟨hxo, hye, hzo⟩ | ⟨hxo, hyo, hze⟩
  · -- x even, y and z odd: 2^p ∣ (z - y)
    have hyz : y < z := hlt.2
    have hyle : y ≤ z := Nat.le_of_lt hyz
    have hdiff : (z : Int) ^ p - (y : Int) ^ p = ((z : Int) - y) * geom z y p :=
      pow_sub_pow z y p
    have hxpow : (x : Int) ^ p = (z : Int) ^ p - (y : Int) ^ p := by
      have hcast := congrArg (fun n : Nat => (n : Int)) eq
      simp [Int.natCast_add, Int.natCast_pow] at hcast
      omega
    have hgeom_odd : oddInt (geom z y p) :=
      (geom_parity z y (oddInt_natCast hzo) (oddInt_natCast hyo) p).2 hpodd
    have h2p : 2 ^ p ∣ x ^ p := two_pow_dvd_pow ((even_iff_two_dvd x).1 hxe)
    have h2pInt : (2 ^ p : Int) ∣ (x : Int) ^ p :=
      Int.ofNat_dvd_left.2 (by simpa using h2p)
    have hprod : (2 ^ p : Int) ∣ ((z : Int) - y) * geom z y p := by
      rwa [← hdiff, ← hxpow]
    have hdiv : (2 ^ p : Int) ∣ ((z : Int) - y) :=
      two_pow_dvd_of_odd_cofactor hgeom_odd hprod
    have hdivNat : 2 ^ p ∣ (z - y) := dvd_nat_sub_of_dvd_int hyle hdiv
    have hle : 2 ^ p ≤ z - y := Nat.le_of_dvd (Nat.sub_pos_of_lt hyz) hdivNat
    have hzgt : 2 ^ p < z := by omega
    have hpow : 2 ^ (p - 1) < 2 ^ p := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    exact Nat.lt_trans hpow hzgt
  · -- y even, x and z odd
    have hxz : x < z := hlt.1
    have hxle : x ≤ z := Nat.le_of_lt hxz
    have hdiff : (z : Int) ^ p - (x : Int) ^ p = ((z : Int) - x) * geom z x p :=
      pow_sub_pow z x p
    have hypow : (y : Int) ^ p = (z : Int) ^ p - (x : Int) ^ p := by
      have hcast := congrArg (fun n : Nat => (n : Int)) eq
      simp [Int.natCast_add, Int.natCast_pow] at hcast
      omega
    have hgeom_odd : oddInt (geom z x p) :=
      (geom_parity z x (oddInt_natCast hzo) (oddInt_natCast hxo) p).2 hpodd
    have h2p : 2 ^ p ∣ y ^ p := two_pow_dvd_pow ((even_iff_two_dvd y).1 hye)
    have h2pInt : (2 ^ p : Int) ∣ (y : Int) ^ p :=
      Int.ofNat_dvd_left.2 (by simpa using h2p)
    have hprod : (2 ^ p : Int) ∣ ((z : Int) - x) * geom z x p := by
      rwa [← hdiff, ← hypow]
    have hdiv : (2 ^ p : Int) ∣ ((z : Int) - x) :=
      two_pow_dvd_of_odd_cofactor hgeom_odd hprod
    have hdivNat : 2 ^ p ∣ (z - x) := dvd_nat_sub_of_dvd_int hxle hdiv
    have hle : 2 ^ p ≤ z - x := Nat.le_of_dvd (Nat.sub_pos_of_lt hxz) hdivNat
    have hzgt : 2 ^ p < z := by omega
    have hpow : 2 ^ (p - 1) < 2 ^ p := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    exact Nat.lt_trans hpow hzgt
  · -- z even, x and y odd: 2^p ∣ (x + y) and x + y < 2z
    have hxz : x < z := hlt.1
    have hyz : y < z := hlt.2
    have hpmod : p % 2 = 1 := hpodd
    have hneg : ((-(y : Int)) ^ p) = -((y : Int) ^ p) := by
      rw [Int.neg_pow, hpmod]
      simp
    have hsum : (z : Int) ^ p = ((x : Int) + y) * geom x (-(y : Int)) p := by
      have hfact := pow_sub_pow (x : Int) (-(y : Int)) p
      have hxpow : (x : Int) ^ p - (-(y : Int)) ^ p = (x : Int) ^ p + (y : Int) ^ p := by
        rw [hneg]; omega
      have hxy : (x : Int) - (-(y : Int)) = (x : Int) + y := by omega
      have heq : (x : Int) ^ p + (y : Int) ^ p = (z : Int) ^ p := by
        have hcast := congrArg (fun n : Nat => (n : Int)) eq
        simpa [Int.natCast_add, Int.natCast_pow] using hcast
      calc
        (z : Int) ^ p = (x : Int) ^ p + (y : Int) ^ p := heq.symm
        _ = (x : Int) ^ p - (-(y : Int)) ^ p := hxpow.symm
        _ = ((x : Int) - (-(y : Int))) * geom x (-(y : Int)) p := hfact
        _ = ((x : Int) + y) * geom x (-(y : Int)) p := by rw [hxy]
    have hgeom_odd : oddInt (geom x (-(y : Int)) p) :=
      (geom_parity x (-(y : Int)) (oddInt_natCast hxo)
        (oddInt_neg (oddInt_natCast hyo)) p).2 hpodd
    have h2p : 2 ^ p ∣ z ^ p := two_pow_dvd_pow ((even_iff_two_dvd z).1 hze)
    have h2pInt : (2 ^ p : Int) ∣ (z : Int) ^ p :=
      Int.ofNat_dvd_left.2 (by simpa using h2p)
    have hprod : (2 ^ p : Int) ∣ ((x : Int) + y) * geom x (-(y : Int)) p := by
      rwa [← hsum]
    have hdiv : (2 ^ p : Int) ∣ ((x : Int) + y) :=
      two_pow_dvd_of_odd_cofactor hgeom_odd hprod
    have hdivNat : 2 ^ p ∣ (x + y) := by
      have hnat := Int.ofNat_dvd_left.1 hdiv
      have habs : ((x : Int) + y).natAbs = x + y := by
        rw [← Int.natCast_add, Int.natAbs_natCast]
      rwa [habs] at hnat
    have hle : 2 ^ p ≤ x + y := Nat.le_of_dvd (Nat.add_pos_left hx y) hdivNat
    have hsumlt : x + y < 2 * z := by omega
    have hmul : 2 ^ p < 2 * z := Nat.lt_of_le_of_lt hle hsumlt
    have htwo : 2 * 2 ^ (p - 1) = 2 ^ p := by
      calc
        2 * 2 ^ (p - 1) = 2 ^ (p - 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ ((p - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = 2 ^ p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have : 2 * 2 ^ (p - 1) < 2 * z := by rwa [htwo]
    exact Nat.lt_of_mul_lt_mul_left this

/-- Lemma 2.2. If `p ≥ 3` is prime and `x,y,z` are positive pairwise coprime
integers with `x^p + y^p = z^p`, then `z > 2^{p-1}`. -/
theorem parity_bound {p x y z : Nat}
    (hp : Prime p) (hp3 : 3 ≤ p)
    (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (eq : x ^ p + y ^ p = z ^ p) : 2 ^ (p - 1) < z :=
  parity_bound_of_odd (prime_ge_three_odd hp hp3) hp3 hx hy xy xz yz eq

/-- If a positive pairwise coprime solution exists for an odd exponent `p ≥ 3`
and `z^p < 2^K`, then `p(p-1) < K`. -/
theorem mul_pred_lt_of_pow_lt {p x y z K : Nat}
    (hpodd : Odd p) (hp3 : 3 ≤ p)
    (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (eq : x ^ p + y ^ p = z ^ p)
    (hK : z ^ p < 2 ^ K) : p * (p - 1) < K := by
  have hzgt : 2 ^ (p - 1) < z :=
    parity_bound_of_odd hpodd hp3 hx hy xy xz yz eq
  have hp0 : p ≠ 0 := by omega
  have hpow : (2 ^ (p - 1)) ^ p < z ^ p :=
    Nat.pow_lt_pow_left hzgt hp0
  have hident : (2 ^ (p - 1)) ^ p = 2 ^ ((p - 1) * p) :=
    (Nat.pow_mul 2 (p - 1) p).symm
  have hlt : 2 ^ ((p - 1) * p) < 2 ^ K := by
    rw [← hident]
    exact Nat.lt_trans hpow hK
  have : (p - 1) * p < K := (Nat.pow_lt_pow_iff_right (by decide)).1 hlt
  simpa [Nat.mul_comm] using this

/-- Corollary used in Section 2: under the height bound `z^p < 2^{42}`,
there is no positive pairwise coprime solution for any prime `p ≥ 7`. -/
theorem no_solution_of_prime_ge_seven {p x y z : Nat}
    (hp : Prime p) (hp7 : 7 ≤ p)
    (hx : 0 < x) (hy : 0 < y)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (eq : x ^ p + y ^ p = z ^ p)
    (hceil : z ^ p < 2 ^ 42) : False := by
  have hp3 : 3 ≤ p := by omega
  have hpodd : Odd p := prime_ge_three_odd hp hp3
  have hlt : p * (p - 1) < 42 :=
    mul_pred_lt_of_pow_lt hpodd hp3 hx hy xy xz yz eq hceil
  have hge : 42 ≤ p * (p - 1) := by
    have := Nat.mul_le_mul hp7 (show 6 ≤ p - 1 by omega)
    simpa using this
  omega

#print axioms parity_bound_of_odd
#print axioms parity_bound
#print axioms mul_pred_lt_of_pow_lt
#print axioms no_solution_of_prime_ge_seven

end ParityLemma
