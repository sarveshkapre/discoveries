import Sharing.Vector.Classification

/-! # A simple pair has at most one channel per date -/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {x y : Cell n} {F : Type} [Field F] {a : Law T I d F}

open Extra (cross opposite member)

theorem Simple.full (h : Simple T I e c) :
    hole T I e c = cross (L T e c \ I) (R T e c \ I) := by
  ext p
  rw [in_hole]
  refine and_iff_left_of_imp ?_
  intro z
  obtain ⟨i,u,j,_,_,rfl⟩ := Extra.crossing.mp z
  exact fun all ↦ (h i (mem_union_left _ u) (all _ (by simp))).elim

theorem Simple.disjoint (h : Simple T I e c) (u : Active T I e c) (q : e.Joint) :
    Disjoint (L T e c \ I) (R T e c \ I) := by
  apply disjoint_left.mpr
  intro i x y
  exact h i (mem_union_left _ x) (common_of_joint u.1 q u.2.1
    (mem_inter.mpr ⟨(mem_sdiff.mp x).1,(mem_sdiff.mp y).1⟩))

theorem Simple.only (h : Simple T I e c) (m : x ∈ entries T I d (e,c)) (v : i ∈ x.1)
    (s : A ∈ e.members) (t : B ∈ e.members) (u : i ∈ side T e A) (r : i ∈ side T e B) :
    A = B := by
  obtain ⟨i',xi,j,yj,_,b⟩ := pair_exists m
  have l : i ∈ L T e c \ I ∪ (R T e c \ I) := by
    rw [b] at v
    rcases mem_insert.mp v with rfl|v
    · exact mem_union_left _ xi
    rw [mem_singleton.mp v]
    exact mem_union_right _ yj
  exact by_contra (fun ne ↦ h _ l ⟨A,s,B,t,ne,u,r⟩)

theorem unique_channel (h : Simple T I e c) (m : x ∈ entries T I d (e,c))
    (z : x ∈ entries T I d (e,l)) : c = l := by
  by_contra ne
  obtain ⟨tr,nc,nl⟩ := different m z ne
  have jt := (entry.mp m).1.1.proper.resolve_left tr
  obtain ⟨i,u,j,v,_,b⟩ := pair_exists m
  have qi {B : Edge n} := h.only (B:=B) m (i:=i) (by rw [b]; simp) (e.left_mem c)
  have qj {B : Edge n} := h.only (B:=B) m (i:=j) (by rw [b]; simp) (e.right_mem c)
  have w := (in_hole.mp (entry.mp z).2.1).1
  rw [b] at w
  have eq : e.left c = e.left l ∧ e.right c = e.right l ∨
      e.left c = e.right l ∧ e.right c = e.left l := by
    rcases opposite w with ⟨r,s⟩|⟨r,s⟩
    · exact .inl ⟨qi (e.left_mem l) (mem_sdiff.mp u).1 (mem_sdiff.mp r).1,
        qj (e.right_mem l) (mem_sdiff.mp v).1 (mem_sdiff.mp s).1⟩
    exact .inr ⟨qi (e.right_mem l) (mem_sdiff.mp u).1 (mem_sdiff.mp r).1,
        qj (e.left_mem l) (mem_sdiff.mp v).1 (mem_sdiff.mp s).1⟩
  unfold Block.Triple at tr
  unfold Block.left Block.right at eq
  cases c <;> cases l <;> grind

theorem simple_at_both (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (w : x ∈ entries T I d (f,l)) (ne : e ≠ f) :
    Simple T I e c := by
  by_contra h
  obtain ⟨i,u,_,_,_,b⟩ := pair_exists m
  have long := (repeat_dates g hd m w ne (i:=i) (by rw [b]; simp)).2.1
  have mu := solid g hd nz m h _ (mem_union_left _ u)
  exact (short g (entry.mp m).1.1 (joint_of_multiple (entry.mp m).1.1 mu) mu).ne long

theorem same_at_one (g : Valid T d) (hd : 2 ≤ d)
    (nz : a.w (e,c) ≠ 0) (nz' : a.w (e,l) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (z : x ∈ entries T I d (e,l)) (β : Vec F) :
    entries T I d (e,c) = entries T I d (e,l) ∧ target T I β (e,c) = target T I β (e,l) := by
  by_cases ne : c = l
  · simp [ne]
  have h := fun r ↦ ne (unique_channel r m z)
  have h' := fun r ↦ ne (unique_channel r z m).symm
  simp only [entries,target,(entry.mp m).1,(entry.mp z).1,if_true,
    core_hole g hd nz m h,core_hole g hd nz' z h',demand,core_sides g hd nz m h,
    core_sides g hd nz' z h',and_self]

end
end VectorSharing
