import Mathlib

namespace MirrorAdmissibility

/-- Both edges have the same label. The equations themselves are consistent. -/
theorem repeatedLabelHasSolution {G : Type*} [AddCommGroup G] (a : G) :
    ∃ p : Fin 3 → G, p 0 + p 1 = a ∧ p 1 + p 2 = a := by
  refine ⟨![0, a, 0], ?_⟩
  simp

/-- In every assignment on the path, the two outer vertices agree. This
applies to word XOR by taking the additive group of a binary vector space. -/
theorem repeatedLabelForcesCollision {G : Type*} [AddCommGroup G]
    (a : G) (p : Fin 3 → G) (left : p 0 + p 1 = a) (right : p 1 + p 2 = a) :
    ¬ Function.Injective p := by
  intro injective
  have equal : p 0 = p 2 := add_right_cancel (by rw [left, add_comm, right])
  exact (by decide : (0 : Fin 3) ≠ 2) (injective equal)

/-- The claimed right side at q = ξ = 3 and m = 2 is eventually positive for
every fixed multiplier of qξ/N in the relative error. -/
theorem positiveThreeVertexBound {N K : ℝ} (hN : 2 < N) (hK : 9 * K < N) :
    0 < N * (N - 1) * (N - 2) / N ^ 2 * (1 - K * 9 / N) := by
  have hp : 0 < N := by linarith
  refine mul_pos (div_pos ?_ (sq_pos_of_pos hp)) (sub_pos.mpr ?_)
  · exact mul_pos (mul_pos hp (by linarith)) (by linarith)
  · exact (div_lt_one hp).mpr (by linarith)

/-- The numerical step in the subbirthday product estimate of Cogliati et al. -/
theorem extensionStep {N a r : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (ha : a * (a + r) ≤ N) :
    (1 - a * r / N) * (1 - (a + r) / N) ≤ 1 - a * (r + 1) / N := by
  have h : 0 ≤ (r / N) * (1 - a * (a + r) / N) :=
    mul_nonneg (div_nonneg hr hN.le) (sub_nonneg.mpr ((div_le_one hN).mpr ha))
  have identity : (1 - a * (r + 1) / N) - (1 - a * r / N) * (1 - (a + r) / N)
      = (r / N) * (1 - a * (a + r) / N) := by
    field_simp
    ring
  exact sub_nonneg.mp (identity.symm ▸ h)

#print axioms repeatedLabelForcesCollision
#print axioms positiveThreeVertexBound
#print axioms extensionStep

end MirrorAdmissibility
