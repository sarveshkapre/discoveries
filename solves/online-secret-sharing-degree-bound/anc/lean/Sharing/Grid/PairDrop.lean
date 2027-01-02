import Sharing.Copy.AccessEntropy

/-! # Charging one secret to a matched pair

The edge ab can be read with either a or a different witness u on
the left. The charge is split between the two conditioning sets.
-/
namespace Layered
open Finset CsirmazAudit
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P} {auth : Finset P → Prop}

/-- Conditional entropy of one share, in unnormalized units. -/
def residual (D : FiniteScheme P) (a : P) (B : Finset P) : ℝ :=
  D.jointH (insert a B) - D.jointH B

theorem pay (ok : D.perfect auth) {a b u : P} {A B A' B' : Finset P}
    (no : ¬auth (insert b A)) (ab : auth (insert a (insert b A)))
    (ub : auth (insert u (insert b A))) (m : u ∈ B)
    (l : A ∪ B ⊆ A') (r : insert a (A ∪ B) ⊆ B') :
    residual D a A' + residual D b B' + D.secretEntropy ≤
    residual D a A + residual D b B := by
  have z := FiniteScheme.shared ok no ab ub
  have y := D.increment_le a
    (insert_subset_insert b (insert_subset (mem_union_right A m) (subset_union_left (s₁:=A) (s₂:=B))))
  have v := D.increment_le a l
  have w := D.increment_le b r
  have t := D.increment_le b (subset_union_right (s₁:=A) (s₂:=B))
  have s := D.increment_le a (subset_insert b A)
  unfold residual FiniteScheme.info at *
  simp only [insert_comm] at *
  linarith only [z,y,v,w,t,s]

theorem remains (ok : D.perfect auth) {a : P} {A B : Finset P}
    (sub : A ⊆ B) (no : ¬auth B) (yes : auth (insert a B)) :
    D.secretEntropy ≤ residual D a A := by
  have x := FiniteScheme.need ok (subset_insert _ _) no yes
  exact (le_sub_iff_add_le'.mpr x).trans (D.increment_le a sub)

end
end Layered
