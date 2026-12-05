import Mathlib

namespace InverseThueMorse

open Finset

/- The coefficient of `D(-x)`, where `D(x)` starts with the first
   nonzero-index term of the Thue–Morse sequence. -/
def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + digitSum ((n + 1) / 2)
termination_by n => n
decreasing_by omega

def signedBit (n : ℕ) : ℤ := (-1 : ℤ)^n * (digitSum (n+1) % 2 : ℕ)

def left : ℚ := 71165 / 100000
def right : ℚ := 71166 / 100000
def rootLeft : ℚ := 10^12 / 1405177106053
def rootRight : ℚ := 10^12 / 1405177106052
def weight : ℚ := 101/100

def prefixAt (r : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ range N, (signedBit i : ℚ) * r^i

def multiplier (j : ℕ) : ℚ :=
  match j with
  | 0 => 1
  | 1 | 2 => -2/5
  | 3 => 3/5
  | _ => 0

def productCoeff (i : ℕ) : ℚ :=
  ∑ j ∈ range (min 3 i + 1), multiplier j * signedBit (i-j)

def lower (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), min (productCoeff i * left^i) (productCoeff i * right^i)

def upper (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), max (productCoeff i * left^i) (productCoeff i * right^i)

theorem endpoints :
    0 < left ∧ left < rootLeft ∧ rootLeft < rootRight ∧ rootRight < right ∧ right < 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem signs :
    prefixAt rootLeft 128 > rootLeft^128 / (1-rootLeft) ∧
    prefixAt rootRight 128 < -(rootRight^128 / (1-rootRight)) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem finiteNorm :
    (∑ n ∈ Icc 1 15, max |lower n| |upper n| * weight^n) < (1/3 : ℚ) := by
  decide +kernel

theorem tailNorm :
    ((∑ j ∈ range 4, |multiplier j|) * right * (right*weight)^16 /
        ((1-right)*(1-right*weight))) < (1/9 : ℚ) := by
  decide +kernel

#print axioms endpoints
#print axioms signs
#print axioms finiteNorm
#print axioms tailNorm

end InverseThueMorse
