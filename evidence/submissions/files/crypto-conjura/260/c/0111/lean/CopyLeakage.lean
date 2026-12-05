import CircleInformation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CircleCopyLeakage

open CircleInformation
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]
variable (h : Finset ι → ℝ)

/-- Re-dealing the share from its conditional law over the two anchors
converts the five-variable information deficit into secret leakage. -/
theorem leakage_identity (a b c d s t u : Finset ι)
    (marginal : cmi h u d t - cmi h u d (a ∪ t) =
      cmi h b d t - cmi h b d (a ∪ t))
    (copy : cmi h u (c ∪ s) (a ∪ d ∪ t) = 0) :
    cmi h u s (c ∪ t) =
      cmi h b d t - cmi h b d (a ∪ t) - cmi h d c t -
      cmi h a d (c ∪ s ∪ t) +
      cmi h d c (u ∪ t) + cmi h u s (c ∪ d ∪ t) +
      cmi h u (c ∪ s) (a ∪ t) + cmi h a d (c ∪ s ∪ u ∪ t) := by
  have identity :
      cmi h u s (c ∪ t) =
        cmi h u d t - cmi h u d (a ∪ t) - cmi h d c t -
        cmi h a d (c ∪ s ∪ t) +
        cmi h d c (u ∪ t) + cmi h u s (c ∪ d ∪ t) +
        cmi h u (c ∪ s) (a ∪ t) + cmi h a d (c ∪ s ∪ u ∪ t) -
        cmi h u (c ∪ s) (a ∪ d ∪ t) := by
    simp only [cmi, Finset.union_left_comm, Finset.union_comm]
    ring
  rw [marginal, copy, sub_zero] at identity
  exact identity

theorem leakage_bound (hh : IsShannon h) (a b c d s t u : Finset ι)
    (marginal : cmi h u d t - cmi h u d (a ∪ t) =
      cmi h b d t - cmi h b d (a ∪ t))
    (copy : cmi h u (c ∪ s) (a ∪ d ∪ t) = 0) :
    cmi h b d t - cmi h b d (a ∪ t) - cmi h d c t -
      cmi h a d (c ∪ s ∪ t) ≤ cmi h u s (c ∪ t) := by
  have h₁ := mutual_nonneg h hh d c (u ∪ t)
  have h₂ := mutual_nonneg h hh u s (c ∪ d ∪ t)
  have h₃ := mutual_nonneg h hh u (c ∪ s) (a ∪ t)
  have h₄ := mutual_nonneg h hh a d (c ∪ s ∪ u ∪ t)
  linarith [leakage_identity h a b c d s t u marginal copy]

/-- The copy-slack interval keeps coefficients independent of the alphabets. -/
theorem prefix_interval (base slack secretLeak recoverCost spent skipped : ℝ)
    (hslack : spent ≤ slack)
    (hskipped : 0 ≤ skipped) (hcontrolled : skipped ≤ spent)
    (hcost : 0 ≤ recoverCost)
    (heq : secretLeak = base + spent - skipped - recoverCost) :
    base - recoverCost ≤ secretLeak ∧ secretLeak ≤ base + slack := by
  constructor <;> linarith

/-- With a fresh copy, the change in the correlation of the anchors
accounts for the gap between joint and separate conditional entropies. -/
theorem copy_interaction (a b d t u : Finset ι)
    (copy : cmi h b u (a ∪ d ∪ t) = 0) :
    cmi h b u t =
      cmi h b a t - cmi h b a (d ∪ t) +
      cmi h b u (a ∪ t) + cmi h b u (d ∪ t) +
      cmi h a d (b ∪ u ∪ t) - cmi h a d (u ∪ t) := by
  have identity :
      cmi h b u t =
        cmi h b a t - cmi h b a (d ∪ t) +
        cmi h b u (a ∪ t) + cmi h b u (d ∪ t) +
        cmi h a d (b ∪ u ∪ t) - cmi h a d (u ∪ t) -
        cmi h b u (a ∪ d ∪ t) := by
    simp only [cmi, Finset.union_left_comm, Finset.union_comm]
    ring
  rw [copy, sub_zero] at identity
  exact identity

/-- The fourth draw's correlation and the three earlier deficits spend
at most the four-sample slack. -/
theorem fourth_draw_budget (leak joint budget interaction slack spent change penalty : ℝ)
    (hleak : leak ≤ 4 * joint - budget + spent - (interaction + penalty - change))
    (hslack : spent + change ≤ slack) :
    leak + penalty ≤ 4 * joint - budget - interaction + slack := by
  linarith

/-- Summing successive interaction identities cancels the intermediate
conditional correlations between the two anchors. -/
theorem interaction_sum (correlation penalty anchor : ℕ → ℝ) (base : ℝ)
    (step : ∀ i, correlation i = base + penalty i + anchor (i + 1) - anchor i)
    (draws : ℕ) :
    (∑ i ∈ Finset.range draws, correlation i) =
      (draws : ℝ) * base + (∑ i ∈ Finset.range draws, penalty i) +
        anchor draws - anchor 0 := by
  induction draws with
  | zero => simp
  | succ draws ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    rw [ih, step draws]
    ring

/-- The circle coefficient bounds give the total budget as a function of
the number of draws beyond the first four. -/
theorem all_draw_budget (secret slack first extra leakage spent : ℝ) (draws : ℕ)
    (first_bound : first ≤ 17 * secret / 33 + 169 * slack / 132)
    (extra_bound : extra ≤ 2 * secret / 33 + 4 * slack / 33)
    (budget : leakage + spent ≤ first + (draws : ℝ) * extra) :
    leakage + spent ≤ (2 * (draws : ℝ) + 17) * secret / 33 +
      (16 * (draws : ℝ) + 169) * slack / 132 := by
  have hm : 0 ≤ (draws : ℝ) := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left extra_bound hm
  linarith

#print axioms leakage_identity
#print axioms leakage_bound
#print axioms prefix_interval
#print axioms copy_interaction
#print axioms fourth_draw_budget
#print axioms interaction_sum
#print axioms all_draw_budget

end CircleCopyLeakage
