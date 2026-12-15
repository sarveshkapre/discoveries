import Feasible
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


/-- A quadratic test on a vector assignment, summed coordinate by coordinate. -/
def delta (k : α → α → α) (f : Word α → ℝ) (i j : α) : ℝ :=
  (f (i,j,k i j) - f (j,i,k i j)) / 2

def net (d : α → α → ℝ) (r i j : α) : ℝ :=
  d i j ^ 2 - (d i j - d i r + d j r)^2

def signSum [Fintype α] (k : α → α → α) (r : α) (f : Word α → ℝ) :=
  ∑ i, ∑ j, net (delta k f) r i j

omit [DecidableEq α] in
lemma ternary (a b : Bool) :
    (spin a - spin b) / 2 = -1 ∨ (spin a - spin b) / 2 = 0 ∨ (spin a - spin b) / 2 = 1 := by
  cases a <;> cases b <;> norm_num [spin]

omit [DecidableEq α] in
lemma discrete (k : α → α → α) (f : Word α → Bool) (r i j : α) :
    let d := delta k (spin ∘ f)
    net d r i j ≤ d i r ^ 2 + d j r ^ 2 - 2 * (d i r ^ 2 * d j r ^ 2) := by
  let d := delta k (spin ∘ f)
  have h (u v : α) : d u v = -1 ∨ d u v = 0 ∨ d u v = 1 := ternary _ _
  change net d r i j ≤ d i r ^ 2 + d j r ^ 2 - 2 * (d i r ^ 2 * d j r ^ 2)
  unfold net
  rcases h i j with a|a|a <;> rcases h i r with b|b|b <;>
    rcases h j r with c|c|c <;> rw [a,b,c] <;> norm_num

variable [Fintype α]
omit [DecidableEq α] in
theorem sign_test (k : α → α → α) (r : α) (f : Word α → Bool) :
    signSum k r (spin ∘ f) ≤ (Fintype.card α : ℝ)^2 / 2 := by
  let b := fun i => delta k (spin ∘ f) i r ^ 2
  have h : signSum k r (spin ∘ f) ≤ ∑ i, ∑ j, (b i + b j - 2 * (b i * b j)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => discrete k f r i j
  apply h.trans
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul]
  nlinarith only [sq_nonneg ((Fintype.card α : ℝ) - 2 * ∑ i, b i)]

#print axioms sign_test

end SDP

end
end NestedCut.Four
