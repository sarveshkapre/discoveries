import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # When are projected row sums prescribed consistently?

Put a vector in each column. A row asks for a projection of the
sum of its columns. In a dependence, each row has a linear weight.
If two rows of nonzero weight share a column, it will suffice that
they have identical columns and identical unprojected targets.
-/
namespace Projected
open Finset
noncomputable section
open scoped Classical

variable {F V R X : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype R] [DecidableEq R] [DecidableEq X]

structure Relation (B : R → Finset X) (P : R → V →ₗ[F] V) where
  w : R → V →ₗ[F] F
  through : ∀ i z, P i z = 0 → w i z = 0
  cancel : ∀ x, ∑ i ∈ univ.filter (fun i ↦ x ∈ B i), w i = 0

def observe (B : R → Finset X) (P : R → V →ₗ[F] V) : (X → V) →ₗ[F] (R → V) where
  toFun r i := P i (∑ x ∈ B i, r x)
  map_add' a b := by ext i; simp [sum_add_distrib]
  map_smul' c a := by ext i; simp [smul_sum]

/-- It is enough to satisfy all rows carrying nonzero weight, separately
for each dependence. A separating functional would contradict this. -/
theorem solve (B : R → Finset X) (P : R → V →ₗ[F] V) (t : R → V)
    (ok : ∀ a : Relation B P, ∃ r : X → V,
      ∀ i, a.w i ≠ 0 → (∑ x ∈ B i, r x) = t i) :
    ∃ r : X → V, ∀ i, P i (∑ x ∈ B i, r x) = P i (t i) := by
  let y (i : R) := P i (t i)
  suffices h : y ∈ LinearMap.range (observe B P) by
    obtain ⟨r,eq⟩ := h
    exact ⟨r, fun i ↦ congrFun eq i⟩
  by_contra outside
  obtain ⟨f,ne,ann⟩ := Submodule.exists_le_ker_of_notMem outside
  let w (i : R) := (f.comp (LinearMap.single F (fun _ : R ↦ V) i)).comp (P i)
  have apply (v : R → V) : f (fun i ↦ P i (v i)) = ∑ i, w i (v i) := by
    have eq : (fun i ↦ P i (v i)) = ∑ i, Pi.single i (P i (v i)) := by
      funext i
      rw [Finset.sum_apply]
      exact (Fintype.sum_pi_single i (fun i ↦ P i (v i))).symm
    rw [eq,map_sum]
    rfl
  have killed (r : X → V) : ∑ i, w i (∑ x ∈ B i, r x) = 0 := by
    rw [←apply (fun i ↦ ∑ x ∈ B i, r x)]
    exact ann (LinearMap.mem_range_self (observe B P) r)
  have cancel (x : X) : ∑ i ∈ univ.filter (fun i ↦ x ∈ B i), w i = 0 := by
    ext z
    rw [LinearMap.sum_apply,LinearMap.zero_apply,sum_filter]
    have h := killed (Pi.single x z)
    simpa only [sum_pi_single',apply_ite (w _),map_zero] using h
  have through (i : R) (z : V) (h : P i z = 0) : w i z = 0 := by
    simp [w,h]
  obtain ⟨r,hr⟩ := ok ⟨w,through,cancel⟩
  apply ne
  unfold y
  rw [apply t,←killed r]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : w i = 0
  · simp [h]
  rw [hr i h]

/-- Rows of nonzero weight fall into classes with a common support and
target. Choose one column per class. -/
theorem compatible (B : R → Finset X) (P : R → V →ₗ[F] V) (t : R → V)
    (empty : ∀ i, ¬(B i).Nonempty → t i = 0)
    (share : ∀ a : Relation B P, ∀ i j x, a.w i ≠ 0 → a.w j ≠ 0 →
      x ∈ B i → x ∈ B j → B i = B j ∧ t i = t j) :
    ∃ r : X → V, ∀ i, P i (∑ x ∈ B i, r x) = P i (t i) := by
  apply solve
  intro a
  let use (x : X) := ∃ i, a.w i ≠ 0 ∧ x ∈ B i
  let pick (A : Finset X) (v : V) (x : X) :=
    if h : A.Nonempty then (if x = h.choose then v else 0) else 0
  let r (x : X) := if h : use x then pick (B h.choose) (t h.choose) x else 0
  refine ⟨r,fun i hi ↦ ?_⟩
  by_cases h : (B i).Nonempty
  · have same (x : X) (hx : x ∈ B i) : r x = pick (B i) (t i) x := by
      have u : use x := ⟨i,hi,hx⟩
      obtain ⟨e,g⟩ := share a u.choose i x u.choose_spec.1 hi u.choose_spec.2 hx
      simp only [r,dif_pos u,e,g]
    rw [sum_congr rfl same]
    simp [pick,h,h.choose_spec]
  rw [empty i h,not_nonempty_iff_eq_empty.mp h,sum_empty]

end
end Projected
