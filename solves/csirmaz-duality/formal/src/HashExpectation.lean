import HashFamily

/-! Expected collisions of a coalition view extended by a hashed coordinate. -/
namespace CsirmazAudit

noncomputable def collisionPairs {T V : Type} [Fintype T] [DecidableEq V] (view : T → V) : ℝ :=
  ∑ x : T, ∑ y : T, if view x = view y then (1 : ℝ) else 0

theorem expected_extension_collision {T A U G : Type} [Fintype T] [Fintype A] [DecidableEq A]
    [DecidableEq U] [Fintype G] [DecidableEq G] [AddGroup G] (view : T → U) (coord : T → A) :
    (∑ f : A → G, collisionPairs (fun x ↦ (view x, f (coord x)))) / Fintype.card (A → G) ≤
      collisionPairs (fun x ↦ (view x, coord x)) + collisionPairs view / Fintype.card G := by
  classical
  unfold collisionPairs
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.sum_div]
  by_cases eq : view x = view y
  · by_cases matchCoord : coord x = coord y
    · simp only [Prod.mk.injEq, eq, matchCoord, and_self, if_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [div_self (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (A → G) ≠ 0))]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [Prod.mk.injEq, eq, matchCoord, true_and, if_false, if_true, zero_add]
      exact (expected_hash_collision (G := G) matchCoord).le
  · simp [eq]

#print axioms expected_extension_collision
end CsirmazAudit
