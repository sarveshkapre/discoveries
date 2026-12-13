module

public import SumLayers

@[expose] public section

/-! Each letter is a uniform 24-bit integer. Adjacent outputs use overlapping
triples, so the total number of equally likely samples is 2^96. -/

namespace NestedCut
open Finset

def size : List ℕ → ℕ
  | [] => 0
  | l :: ls => 2*l + size ls

def build : List ℕ → Rule
  | [] => fun _ _ _ => false
  | l :: ls => layer l (size ls) (build ls)

def evaluate3 : List ℕ → ℤ
  | [] => 0
  | l :: ls => gain3 l (size ls) + evaluate3 ls

theorem eval_correct (ls : List ℕ) :
    3 * literal (build ls) (size ls) = evaluate3 ls := by
  rw [count_formula]
  induction ls with
  | nil => simp [size, cuts, evaluate3]
  | cons l ls ih =>
    rw [build, size, show 2*l + size ls = l + size ls + l by omega,
      layer_formula, ih, evaluate3]

def split24 : List ℕ :=
  [6265648, 1585689, 401300, 101560, 25702, 6505, 1646, 417, 105, 27, 7, 1, 1]

theorem alphabet24 : size split24 = 2^24 := by decide +kernel

theorem cuts24 :
    literal (build split24) (2^24) = 60120261186351127714530146680 := by
  have hv : evaluate3 split24 = 3 * 60120261186351127714530146680 := by
    decide +kernel
  have hc := eval_correct split24
  rw [alphabet24, hv] at hc
  exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) hc

/-- The cut probability exceeds both 0.75882437858541 and the exact
published value (393216 - 94835) / 393216. -/
theorem bits24_benchmark :
    10^14 * literal (build split24) (2^24) > 75882437858541 * ((2:ℤ)^24)^4 ∧
    393216 * literal (build split24) (2^24) > (393216 - 94835) * ((2:ℤ)^24)^4 := by
  rw [cuts24]
  decide +kernel
end NestedCut

#print axioms NestedCut.cuts24
#print axioms NestedCut.bits24_benchmark
