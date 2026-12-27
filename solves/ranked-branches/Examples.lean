import Ranked

/-!
# Small callers of the public theorem

The square of 2! is four. On three vertices, the two differently
rooted paths are isomorphic after forgetting the roots, but their
largest common rooted subtree has only two vertices. The distinction
matters here and for interpreting the lower bound.
-/

noncomputable section
open Ranked Finset Filter
open scoped Topology
namespace Checks

example : Tendsto (fun n : ℕ => below n (9/10)) atTop (𝓝 0) :=
  uniform_tree_lower (by norm_num)

example : Tendsto (fun n : ℕ => below n (23/25)) atTop (𝓝 0) :=
  uniform_tree_lower le_rfl

example : Fintype.card (Pair 2) = 4 := by
  rw [Fintype.card_prod, parents_card]
  decide

def star : Parents 2 := fun _ => 0

def path : Parents 2 := fun i => Fin.last i.val

example : maximumRooted star star = 3 := maximum_self _

theorem star_path : maximumRooted star path = 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨f,h⟩ := (mem_filter.mp hA).2
    have p : A.image f ⊆ ({0,1} : Finset (Vertex 2)) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have e := h.commutes i hi
      have z : parent star i = 0 := by fin_cases i <;> rfl
      rw [z,h.fixed] at e
      have q : ∀ j : Vertex 2, 0 = parent path j → j ∈ ({0,1} : Finset (Vertex 2)) := by
        decide
      exact q _ e
    rw [← card_image_iff.mpr h.inj]
    exact (card_le_card p).trans (by decide)
  · have h : Embeds star path {0,1} id := by
      refine ⟨by simp,rfl,Function.injective_id.injOn,?_,?_⟩
      · decide
      · decide
    exact le_trans (by decide) h.le

example : ¬ Match star path 3 := by
  intro h
  have e := h.le (by norm_num)
  rw [star_path] at e
  norm_num at e

end Checks
