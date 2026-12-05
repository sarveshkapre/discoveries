import Mathlib

namespace ParityGateChecks

open scoped BigOperators

/-- The affine wire predictor pulls a whole batch back to the same number
of input/output parities. Its affine constants are simulator state. -/
theorem pullback {Z W T : Type*} [Fintype Z] [Fintype W]
    (A : Matrix W Z (ZMod 2)) (M : Matrix T W (ZMod 2))
    (z : Z → ZMod 2) (b : W → ZMod 2) :
    M.mulVec (A.mulVec z + b) = (M * A).mulVec z + M.mulVec b := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]

def character (x : Bool) : ℤ := if x then -1 else 1

def coefficient (g : Bool → Bool → Bool) (i j : Bool) : ℤ :=
  ∑ a : Bool, ∑ b : Bool, character (g a b) * character (xor (i && a) (j && b))

/-- Signed expansion of a local gate consistency check. Each summand
observes one parity of its input and output wires. -/
theorem gateParityExpansion :
    ∀ (g : Bool → Bool → Bool) (a b c : Bool),
      4 * character (xor c (g a b)) =
        ∑ i : Bool, ∑ j : Bool,
          coefficient g i j * character (xor c (xor (i && a) (j && b))) := by
  decide +kernel

theorem coefficientBudget :
    ∀ g : Bool → Bool → Bool, (∑ i : Bool, ∑ j : Bool, |coefficient g i j|) ≤ 8 := by
  decide +kernel

/-- If each single parity has statistical error at most e, its signed
expectation differs by at most 2e. The local failure probability then
differs by at most 2e as well. -/
theorem gateErrorBudget (g : Bool → Bool → Bool) (e : ℝ) (he : 0 ≤ e)
    (delta : Bool → Bool → ℝ) (h : ∀ i j, |delta i j| ≤ 2 * e) :
    |(∑ i : Bool, ∑ j : Bool, (coefficient g i j : ℝ) * delta i j) / 8| ≤ 2 * e := by
  have hcoeff : (∑ i : Bool, ∑ j : Bool, |(coefficient g i j : ℝ)|) ≤ 8 := by
    exact_mod_cast coefficientBudget g
  have hmul :
      |∑ i : Bool, ∑ j : Bool, (coefficient g i j : ℝ) * delta i j| ≤ 8 * (2 * e) := by
    calc
      _ ≤ ∑ i : Bool, |∑ j : Bool, (coefficient g i j : ℝ) * delta i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Bool, ∑ j : Bool, |(coefficient g i j : ℝ)| * (2 * e) := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
      _ = (∑ i : Bool, ∑ j : Bool, |(coefficient g i j : ℝ)|) * (2 * e) := by
        simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
  linarith

def flipBit {ι : Type*} [DecidableEq ι] (i : ι)
    (x : ι → ZMod 2) (j : ι) : ZMod 2 :=
  x j + if j = i then 1 else 0

theorem flipOutside {ι : Type*} [DecidableEq ι] (i j : ι)
    (x : ι → ZMod 2) (h : j ≠ i) : flipBit i x j = x j := by
  simp [flipBit, h]

theorem flipChangesParity {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : ι → ZMod 2) : (∑ j, flipBit i x j) = (∑ j, x j) + 1 := by
  simp [flipBit, Finset.sum_add_distrib]

theorem flipIsInvolution {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j = i
  · simp [flipBit, h, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [flipBit, h]

#print axioms pullback
#print axioms gateParityExpansion
#print axioms gateErrorBudget
#print axioms flipChangesParity
#print axioms flipIsInvolution

end ParityGateChecks
