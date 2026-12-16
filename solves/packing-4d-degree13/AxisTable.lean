import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! At level 13 use the thirteen squared radii 2 through 14. -/
namespace LatticeBound
abbrev Node := Fin 13

def shell (i : Node) : ℕ := i.val+2

def coefficient : Node → ℤ :=
  ![91,-728,3003,-8008,15015,-20592,21021,-16016,9009,-3640,1001,-168,13]

def multiplicity : Node → ℕ :=
  ![24,96,24,144,96,192,24,312,144,288,96,336,192]

def den : Node → ℕ :=
  ![12,33,2030,5898,164539,1593963,254123239,397678433,17807156480,
    186307374669,11813581257364,71936271585017,2701760353952650]

def mass (i : Node) : ℕ := 2 * multiplicity i * (shell i - 1)
def cap : ℕ := 18452926500469370242

lemma scaled (i : Node) :
    0 < den i ∧ 93 ^ shell i ≤ 4 ^ shell i * (mass i * den i) := by
  revert i
  decide +kernel

lemma size : (∑ i : Node, coefficient i ^ 2 * (den i:ℤ)) = (cap:ℤ) := by
  norm_num [Fin.sum_univ_succ, coefficient, den, cap]

lemma moments (j : Node) :
    (∑ i : Node, coefficient i * (shell i:ℤ) ^ j.val) = (0:ℤ) ^ j.val := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ, coefficient, shell]

#print axioms size
#print axioms scaled
#print axioms moments
end LatticeBound
