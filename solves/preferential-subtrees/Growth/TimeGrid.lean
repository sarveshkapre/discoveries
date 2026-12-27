import Growth.BlockPrice
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Rounding the times of a collection of endpoints

Put each time in the first grid cell whose right endpoint covers it.
For a fixed step the cost of rounding is one exponential factor,
irrespective of the number of coordinates.
-/

open Finset MeasureTheory Real Filter
open scoped NNReal
noncomputable section
namespace PA.Frontier

namespace Grid
variable {k n : ℕ} {δ : ℝ≥0}

/-- An upper bound of at most n steps per coordinate. -/
abbrev Cells (k n : ℕ) := Fin k → Fin n

def top (δ : ℝ≥0) (i : Cells k n) : Budget k := fun j => (i j : ℕ) * δ

def indices (δ : ℝ≥0) (t : Budget k) : Fin k → ℕ := fun j => ⌈t j / δ⌉₊

def cell (δ : ℝ≥0) (i : Cells k n) : Set (Budget k) :=
  {t | indices δ t = fun j => (i j : ℕ)}

theorem measurable (δ : ℝ≥0) (i : Cells k n) : MeasurableSet (cell δ i) :=
  measurableSet_eq_fun (f := @indices k δ) (g := fun _ j => (i j : ℕ))
    (measurable_pi_lambda _ fun j => by
      have h : Measurable (fun x : Budget k => x j / δ) := by
        simp only [div_eq_mul_inv]
        exact ((continuous_apply j).mul continuous_const).measurable
      exact Nat.measurable_ceil.comp h) measurable_const

theorem unique {i l : Cells k n} {t : Budget k}
    (hi : t ∈ cell δ i) (hl : t ∈ cell δ l) : i = l := by
  have eq : (fun j => (i j : ℕ)) = (fun j => (l j : ℕ)) := Eq.trans (Eq.symm hi) hl
  exact funext fun j => Fin.ext (congrFun eq j)

theorem covers (δ : ℝ≥0) (t : Budget k) :
    ∀ᶠ n : ℕ in atTop, ∃ i : Cells k n, t ∈ cell δ i := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ j, indices δ t j < n :=
    eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [ev] with n hn
  exact ⟨fun j => ⟨_, hn j⟩, rfl⟩

theorem le_top (hd : 0 < δ) {i : Cells k n} {t : Budget k} (h : t ∈ cell δ i) :
    t ≤ top δ i := by
  intro j
  have eq : indices δ t = fun j => (i j : ℕ) := h
  have l : ⌈t j / δ⌉₊ = (i j : ℕ) := congrFun eq j
  exact (div_le_iff₀ hd).mp (Nat.ceil_le.mp l.le)

theorem cost [NeZero k] (hd : 0 < δ) {i : Cells k n} {t : Budget k}
    (h : t ∈ cell δ i) : average (top δ i) ≤ average t + δ := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  have eq : indices δ t = fun j => (i j : ℕ) := h
  have l (j : Fin k) : (top δ i j : ℝ) ≤ (t j : ℝ) + δ := by
    rw [← NNReal.coe_add]
    apply NNReal.coe_le_coe.mpr
    have e : ⌈t j / δ⌉₊ = (i j : ℕ) := congrFun eq j
    have u := Nat.ceil_lt_add_one (show 0 ≤ t j / δ by positivity)
    rw [e] at u
    have a := mul_le_mul_of_nonneg_right u.le hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at a
    exact a
  have H := sum_le_sum (s := univ) fun j _ => l j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  exact (div_le_div_of_nonneg_right H kp.le).trans (by
    rw [add_div, mul_div_cancel_left₀ _ kp.ne']; exact le_rfl)

end Grid
end PA.Frontier
