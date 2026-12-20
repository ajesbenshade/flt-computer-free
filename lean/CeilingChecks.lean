/-
Finite certificates for the height threshold note. Lean 4.34.1, no external imports.
Run lean CeilingChecks.lean. This checks the modular and integer computations,
not the surrounding mathematical reduction or an upper height estimate.
-/
import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace CeilingChecks

def powers (p q : Nat) := ((List.range q).map fun a => a ^ p % q).eraseDups

-- The two first-case tests: p is not a pth power, no two nonzero
-- pth powers are consecutive, and powering permutes the unit subgroup.
def firstTest (p q : Nat) : Bool :=
  let s := (powers p q).filter (· != 0)
  !(s.contains p) && s.all (fun a => !(s.contains ((a+1)%q))) &&
    s.all (fun a => s.all fun b => a == b || a^p % q != b^p % q)

-- d is the inverse of p, and e and f are normalized pth powers.
-- The shift by q keeps all three subtractions in the natural numbers.
def secondTest (p q d : Nat) : Bool :=
  let s := powers p q
  (p*d%q == 1) && (d < q) &&
    s.all fun e => s.all fun f =>
      ((q+e+f-d)^p + (q+d+f-e)^p + (q+d+e-f)^p) % q != 0

theorem first : firstTest 5 11 = true ∧ firstTest 7 29 = true := by decide +kernel
theorem five : secondTest 5 11 9 = true ∧ secondTest 5 61 49 = true ∧
    secondTest 5 71 57 = true ∧ secondTest 5 101 81 = true := by decide +kernel
theorem seven : secondTest 7 29 25 = true ∧ secondTest 7 71 61 = true := by decide +kernel

def D (p Q : Nat) := p^(2*p-1) * Q^p
def L (p Q : Nat) := (D p Q)^p / 2^(p-1)

theorem sizes :
    2^100 < L 5 1 ∧ L 5 1 < 2^101 ∧
    2^186 < L 5 11 ∧ L 5 11 < 2^187 ∧
    2^655 < L 5 (11*61*71*101) ∧ L 5 (11*61*71*101) < 2^656 ∧
    2^788 < L 7 (29*71) ∧
    2^723 < 67^121 / 2^10 ∧ 2^789 < L 11 1 := by decide +kernel
#print axioms first
#print axioms five
#print axioms seven
#print axioms sizes
end CeilingChecks
