import SchemeEntropy

/-! An entropy lower bound for coarse-graining by finite random labels. -/
namespace CsirmazAudit
open Real

theorem entropy_ge_neg_log_collision {A : Type} [Fintype A] (p : FiniteLaw A) :
    -log (∑ a, p.prob a ^ 2) ≤ entropy p.prob := by
  classical
  let c : ℝ := ∑ a, p.prob a ^ 2
  have positive : 0 < c := by
    have ex : ∃ a, 0 < p.prob a := by
      by_contra! h
      have zero : ∀ a, p.prob a = 0 := fun a ↦ le_antisymm (h a) (p.nonneg a)
      have total := p.total
      simp [zero] at total
    obtain ⟨a, ha⟩ := ex
    exact (pow_pos ha 2).trans_le (Finset.single_le_sum (fun b _ ↦ sq_nonneg (p.prob b))
      (Finset.mem_univ a))
  have piece (a : A) : p.prob a * log (p.prob a / c) ≤ p.prob a ^ 2 / c - p.prob a := by
    rcases eq_or_lt_of_le (p.nonneg a) with eq | pa
    · simp [← eq]
    · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos pa positive))
        (p.nonneg a)
      exact h.trans_eq (by ring)
  have totals := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ piece a
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, p.total] at totals
  change (∑ a, p.prob a * log (p.prob a / c)) ≤ c / c - 1 at totals
  rw [div_self positive.ne', sub_self] at totals
  have expansion (a : A) : p.prob a * log (p.prob a / c) =
      p.prob a * log (p.prob a) - p.prob a * log c := by
    rcases eq_or_lt_of_le (p.nonneg a) with eq | pa
    · simp [← eq]
    · rw [Real.log_div pa.ne' positive.ne']
      ring
  simp only [expansion, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total, one_mul] at totals
  unfold entropy
  simp only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
  linarith

#print axioms entropy_ge_neg_log_collision
end CsirmazAudit
