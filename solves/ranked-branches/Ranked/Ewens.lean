import Ranked.AddLabel

/-!
# Derive the Ewens formula

Adding a block of size k costs a beta integral with parameters k
and one more than the number of observations already allocated.
The product of these factors does not depend on the order of the blocks.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace Ranked

def Formula (α : Type) [Fintype α] : Prop :=
  ∀ b : α → ℕ, (∀ i, 0 < b i) →
    (∑' a, ENNReal.ofReal (paint_mean gem b a)) = ENNReal.ofReal (partitionWeight b)

theorem transport_formula (α γ : Type) [Fintype γ] (e : α ≃ γ)
    (h : @Formula α (Fintype.ofEquiv γ e.symm)) : Formula γ := by
  let _ := Fintype.ofEquiv γ e.symm
  intro b hb
  have t := h (b ∘ e) fun i => hb (e i)
  have w : partitionWeight (b ∘ e) = partitionWeight b := by
    simp only [partitionWeight, Function.comp_apply]
    rw [e.prod_comp (fun i => ((b i-1).factorial:ℝ)),
      e.sum_comp b]
  rw [w] at t
  rw [← t, ← (e.embeddingCongr (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun a => congrArg _ (integral_congr_ae (ae_of_all _ fun v => ?_))
  unfold paint
  symm
  apply Fintype.prod_equiv e
  intro x
  simp [Function.Embedding.congr]

theorem empty_formula : Formula PEmpty.{1} := by
  intro b _
  rw [tsum_eq_single (Function.Embedding.ofIsEmpty)]
  · simp [paint_mean, paint, partitionWeight]
  · intro a h
    exact (h (by ext i; exact isEmptyElim i)).elim

theorem beta_weight {α : Type} [Fintype α] (b : Option α → ℕ) (h : 0 < b none) :
    beta (b none-1) (∑ i, b (some i))*partitionWeight (b ∘ some) = partitionWeight b := by
  have e : b none - 1 + (∑ i, b (some i)) + 1 = b none + ∑ i, b (some i) := by omega
  rw [beta_eq, e, partitionWeight, partitionWeight, Fintype.prod_option, Fintype.sum_option]
  simp only [Function.comp_apply]
  have d : (((∑ i, b (some i)).factorial):ℝ) ≠ 0 := by positivity
  field_simp

theorem step_formula (α : Type) [Fintype α] (h : Formula α) : Formula (Option α) := by
  intro b hb
  rw [← (addEquiv α).tsum_eq, ENNReal.tsum_prod']
  change (∑' a : α ↪ ℕ, ∑' j, ENNReal.ofReal (paint_mean gem b (addLabel a j))) = _
  simp_rw [fun a => add_sum b a (hb none)]
  rw [ENNReal.tsum_mul_left, h (b ∘ some) (fun i => hb (some i)),
    ← ENNReal.ofReal_mul (by rw [beta_eq]; positivity), beta_weight b (hb none)]

theorem gem_ewens : Ewens gem := by
  intro α _
  exact Fintype.induction_empty_option (P := Formula) transport_formula empty_formula
    step_formula α

section
variable {α : Type} [Fintype α]

theorem embedding_countable (α : Type) [Fintype α] : Countable (α ↪ ℕ) :=
  Function.Injective.countable (f := fun e : α ↪ ℕ => e.toFun)
    (by intro x y h; exact Function.Embedding.ext (congrFun h))

def assignment (b : α → ℕ) (w : Row) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (paint b a w)

theorem assignment_meas (b : α → ℕ) : Measurable (assignment b) := by
  have := embedding_countable α
  exact Measurable.tsum fun a => (paint_meas b a).ennreal_ofReal

theorem integrate_assignment {ν : Measure Row} [IsProbabilityMeasure ν]
    (s : ∀ᵐ w ∂ν, Valid w) (b : α → ℕ) :
    (∑' a, ENNReal.ofReal (paint_mean ν b a)) = ∫⁻ w, assignment b w ∂ν := by
  have := embedding_countable α
  unfold assignment
  rw [lintegral_tsum]
  · refine tsum_congr fun a => ?_
    have i := bounded (paint_meas b a) 1 (s.mono fun _ h => paint_bound b a h.mem)
    exact ofReal_integral_eq_lintegral_ofReal i (s.mono fun _ h => (paint_bound b a h.mem).1)
  · exact fun a => (paint_meas b a).ennreal_ofReal.aemeasurable

theorem Regular.assignment_sort {w : Row} (r : Regular w) (b : α → ℕ) :
    assignment b (sorted w) = assignment b w := by
  rw [r.perm]
  exact ((Equiv.refl α).embeddingCongr r.orderEquiv).tsum_eq
    (fun a => ENNReal.ofReal (paint b a w))

theorem pd_ewens : Ewens pd := by
  intro ι inst b hb
  rw [integrate_assignment pd_valid, ← gem_ewens b hb, integrate_assignment gem_valid, pd,
    lintegral_map (assignment_meas b) sorted_meas]
  exact lintegral_congr_ae (gem_regular.mono fun _ r => r.assignment_sort b)

end
end Ranked
