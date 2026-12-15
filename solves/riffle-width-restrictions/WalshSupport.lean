import Mathlib.LinearAlgebra.Matrix.Rank

namespace RiffleDictionary

/-- After rescaling a nonzero requested coordinate to one, a decoder needs at
least as many active first forms as there are rows of the identity. -/
theorem identity_needs_support {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}
    (C : Matrix (Fin n) (Fin r) F) (D : Matrix (Fin r) (Fin n) F)
    (w : Fin r → F) (decode : C * Matrix.diagonal w * D = 1) :
    n ≤ Fintype.card {i // w i ≠ 0} := by
  calc
    n = (1 : Matrix (Fin n) (Fin n) F).rank := by simp
    _ = (C * Matrix.diagonal w * D).rank := by rw [decode]
    _ ≤ (C * Matrix.diagonal w).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (Matrix.diagonal w).rank := Matrix.rank_mul_le_right _ _
    _ = _ := Matrix.rank_diagonal _

#print axioms identity_needs_support

/-- Two encodings into the surviving positions, one fully detected and one
injective but annihilated, require two copies of the output dimension. -/
theorem shortened_width {F : Type*} [Field F] {n r : ℕ}
    (A B : (Fin n → F) →ₗ[F] (Fin r → F)) (C : (Fin r → F) →ₗ[F] (Fin n → F))
    (detect : ∀ u, C (A u) = u) (kill : ∀ u, C (B u) = 0)
    (inject : Function.Injective B) : 2*n ≤ r := by
  let T := A.coprod B
  have independent : Function.Injective T := by
    intro x y h
    change A x.1 + B x.2 = A y.1 + B y.2 at h
    have first : x.1 = y.1 := by
      simpa only [map_add, detect, kill, add_zero] using congrArg C h
    rw [first] at h
    exact Prod.ext first (inject (add_left_cancel h))
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, two_mul] using LinearMap.finrank_le_finrank_of_injective independent

#print axioms shortened_width

theorem quotient_count {n s t m edges alpha : ℕ}
    (vertices : m + t + 1 = n) (singletons : t ≤ s + 2)
    (edge_budget : edges ≤ m + s + 2) (independent_bound : alpha ≤ s)
    (graph_bound : 3*m ≤ edges + 6*alpha) : 2*n ≤ 9*s + 8 := by
  omega

#print axioms quotient_count

end RiffleDictionary
