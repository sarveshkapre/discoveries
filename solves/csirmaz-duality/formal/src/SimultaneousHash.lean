import CollisionEntropy

/-! A common deterministic hash can satisfy finitely many collision estimates
once the corresponding random-hash expectations are bounded. -/
namespace CsirmazAudit

theorem choose_hash {H Q : Type} [Fintype H] [Nonempty H] [Fintype Q]
    (collision : Q → H → ℝ) (target : Q → ℝ)
    (nonneg : ∀ q h, 0 ≤ collision q h) (positive : ∀ q, 0 < target q)
    (average : ∀ q, (∑ h, collision q h) ≤ (Fintype.card H : ℝ) * target q) :
    ∃ h, ∀ q, collision q h ≤ (Fintype.card Q : ℝ) * target q := by
  classical
  let score (h : H) := ∑ q, collision q h / target q
  have expectation : (∑ h, score h) ≤ (Fintype.card H : ℝ) * Fintype.card Q := by
    unfold score
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Q, (Fintype.card H : ℝ) := by
        apply Finset.sum_le_sum
        intro q _
        rw [← Finset.sum_div]
        exact (div_le_iff₀ (positive q)).2 (average q)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  obtain ⟨h, hle⟩ : ∃ h, score h ≤ Fintype.card Q := by
    by_contra! none
    have lt : (∑ _ : H, (Fintype.card Q : ℝ)) < ∑ h, score h :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ ↦ none h)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lt
    exact (not_lt_of_ge expectation) lt
  refine ⟨h, fun q ↦ (div_le_iff₀ (positive q)).1 ?_⟩
  exact (Finset.single_le_sum (fun q _ ↦ div_nonneg (nonneg q h) (positive q).le)
    (Finset.mem_univ q)).trans hle

#print axioms choose_hash
end CsirmazAudit
