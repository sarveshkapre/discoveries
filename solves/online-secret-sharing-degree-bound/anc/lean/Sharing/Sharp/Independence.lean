import Sharing.Sharp.Second

/-! # Every nonzero weight sees exactly one missing contributor
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {ω : Weight F n}

theorem inside_data (a : p ∈ inside T I e) :
    (Short T (last e) ∧ Thin T (last e)) ∧ p ∈ Extra.cross (singles T e) (singles T e) ∧
      ∀ i ∈ p, i ∉ I := by
  obtain ⟨m,h⟩ := mem_filter.mp a
  unfold internal at m
  split at m
  · exact ⟨by assumption,m,h⟩
  simp at m

theorem only_inside (hf : f ∈ T) (a : p ∈ inside T I e) (c : p ∈ inside T I f) :
    f = e := by
  have m := inside_data a
  have h := inside_data c
  have eq := end_eq h.1.1.1 m.1.1.1
  obtain ⟨i,hi,j,_,_,rfl⟩ := Extra.crossing.mp m.2.1
  have sy := (mem_filter.mp hi).2
  have q := Extra.opposite h.2.1
  have t : i ∈ singles T f := (q.elim And.left And.left)
  exact sy f hf (in_prev.mp (mem_filter.mp t).1).1 eq

namespace Relation
variable (b : Relation z T I ω)
include b

theorem incompatible (a : EndRow T I ω i e f) (d : EndRow T I ω j e f)
    (ne : i ≠ j) : False := by
  obtain ⟨he,sh,thin,hi,ni,nw,_⟩ := a
  obtain ⟨_,_,_,hj,nj,_⟩ := d
  have m : ({i,j} : Edge n) ∈ inside T I f := by
    refine mem_filter.mpr ⟨?_,by simp [ni,nj]⟩
    rw [internal,if_pos ⟨sh,thin⟩]
    exact Extra.member hi hj ne
  have t := b.row {i,j}
  rw [sum_eq_single_of_mem f (by simpa using m)] at t
  · exact nw (vertical (b.blind f thin) t)
  intro q hq qf
  by_cases a : ω q = 0
  · simp [a]
  exact (qf (only_inside (b.present a) m (mem_filter.mp hq).2)).elim

theorem identical (g : Valid T 2) (good : Labels z) (a : ω e ≠ 0)
    (mi : i ∈ hidden T I e) (mj : j ∈ hidden T I e) : i = j := by
  rcases b.direction g a mi with x|⟨f,x⟩ <;> rcases b.direction g a mj with y|⟨q,y⟩
  · exact good.distinct (difference x y a)
  · exact (good.avoids T i q (difference x (b.end_direction y) a)).elim
  · exact (good.avoids T j f (difference y (b.end_direction x) a)).elim
  have eq := end_eq x.2.1.1 y.2.1.1
  have same : f = q := by
    by_contra ne
    exact directions g x.1 y.1 ne eq (difference (b.end_direction x) (b.end_direction y) a)
  subst q
  exact by_contradiction (b.incompatible x y)

end Relation

theorem vector_solution (g : Valid T 2) (good : Labels z) (no : ¬wins T I) (β : Plane F) :
    ∃ x : Changes F n, ∀ e, observe T I e F (total z T I e x) = observe T I e F β := by
  apply solve
  intro w rel e a
  obtain ⟨i,hi⟩ := missing no (rel.active e a)
  refine ⟨i,Finset.ext fun j ↦ ?_⟩
  rw [mem_singleton]
  exact ⟨fun hj ↦ rel.identical g good a hj hi,fun eq ↦ eq.symm ▸ hi⟩

end
end Incidence
