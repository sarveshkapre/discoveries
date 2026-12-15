import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace RiffleSix

/-- Read nodes on a rational conic. -/
def t : Fin 6 → ℚ := ![0, 1/4, 1/3, 2/5, 1/2, 1]

def row : Fin 3 → Fin 3 → ℚ :=
  ![![26,8,2], ![22,10,4], ![28,10,4]]

def left : Fin 3 → Fin 3 → Fin 6 :=
  ![![0,2,3], ![0,1,4], ![0,1,2]]

def right : Fin 3 → Fin 3 → Fin 6 :=
  ![![1,5,4], ![3,2,5], ![3,4,5]]

def a : Fin 3 → Fin 3 → ℚ :=
  ![![-6,27,50], ![-3,-32,24], ![3,16,27]]

def b : Fin 3 → Fin 3 → ℚ :=
  ![![32,-1,-24], ![25,54,-2], ![25,12,1]]

/-- Each target row is recovered in three ways from the six nodes. -/
theorem separate (i j k : Fin 3) :
    a i j * (t (left i j)) ^ k.val +
    b i j * (t (right i j)) ^ k.val = row i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [a,b,left,right,row,t,Matrix.cons_val_succ]

#print axioms separate

theorem disjoint (i j l : Fin 3) (different : j ≠ l) :
    left i j ≠ left i l ∧ right i j ≠ right i l ∧ left i j ≠ right i l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first | exact (different rfl).elim | decide

#print axioms disjoint

theorem distinct (i j : Fin 3) : left i j ≠ right i j := by
  fin_cases i <;> fin_cases j <;> decide

#print axioms distinct

/-- The three rows separate coefficient triples. -/
theorem basis_test (x y z : ℚ)
    (h : ∀ i, row i 0 * x + row i 1 * y + row i 2 * z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have u := h 0
  have v := h 1
  have w := h 2
  norm_num [row, Matrix.cons_val_succ] at u v w
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms basis_test
end RiffleSix
