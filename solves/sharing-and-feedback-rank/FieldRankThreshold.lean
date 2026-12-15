import TernaryFibers
import OneShortMask

namespace OrientationRectangles.Deletion.Expansion

/-- On any choice of rows and columns, rank within three of the full ternary
    count forces one of two explicitly acyclic functions on *all* raw inputs. -/
theorem high_restriction_rank_form {k : ℕ} (D : Diagram (Fin k))
    (K : Type*) [Field K] {X Y : Type*} [Fintype Y]
    (row : X → Finset (Fin k × Bool)) (col : Y → Finset (Fin k × Bool))
    (high : 3^k ≤ ((zeroMatrix D K).submatrix row col).rank + 3) :
    (∀ raw, accepts D raw ↔ ∃ i, ∀ b, (i,b) ∈ raw) ∨
    ∃ (g : Fin k) (o : Fin k → Bool), ∀ raw, accepts D raw ↔
      ∃ i, i ≠ g ∧ (i,o i) ∈ raw ∧ ((i,!(o i)) ∈ raw ∨ ∀ b, (g,b) ∈ raw) := by
  have restricted := Matrix.rank_submatrix_le (zeroMatrix D K) row col
  have defect := rank_defect D K
  apply near_full_form D
  omega

#print axioms high_restriction_rank_form
end OrientationRectangles.Deletion.Expansion
