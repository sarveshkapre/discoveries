import Sharing.Vector.Channels
import Sharing.Vector.Slots
import Sharing.Scalar.CrossPairs

/-! # Which pads enter a projection?

All the unordered cross pairs are available. Omit a pair when both
endpoints occur repeatedly in the block and exactly one is common to
the two sides of the projection. Thus only a pair in the triple
intersection can be used in all three projections.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}

open Extra (cross member crossing opposite)

def L (T : Family n) (e : Day n) (c : Channel) := side T e (e.left c)
def R (T : Family n) (e : Day n) (c : Channel) := side T e (e.right c)

def Allowed (T : Family n) (e : Day n) (c : Channel) (p : Edge n) : Prop :=
  (∀ u ∈ p, Multiple T e u) →
    p ⊆ L T e c ∩ R T e c ∨ Disjoint p (L T e c ∩ R T e c)

def pairs (T : Family n) (e : Day n) (c : Channel) :=
  (cross (L T e c) (R T e c)).filter (Allowed T e c)

def AllThree (T : Family n) (e : Day n) (i : Fin n) : Prop :=
  ∀ A ∈ e.members, i ∈ side T e A

theorem both (u : i ∈ L T e c ∩ R T e c) (w : j ∈ L T e c ∩ R T e c) (ne : i ≠ j) :
    {i,j} ∈ pairs T e c := by
  refine mem_filter.mpr ⟨member (mem_inter.mp u).1 (mem_inter.mp w).2 ne,fun _ ↦ .inl ?_⟩
  exact insert_subset u (singleton_subset_iff.mpr w)

theorem AllThree.both (h : AllThree T e i) (c : Channel) : i ∈ L T e c ∩ R T e c :=
  mem_inter.mpr ⟨h _ (e.left_mem c),h _ (e.right_mem c)⟩

theorem common_of_joint (a : Occurs T e) (q : e.Joint) (u : e.uses c)
    (r : i ∈ L T e c ∩ R T e c) : Multiple T e i :=
  ⟨_,e.left_mem c,_,e.right_mem c,Block.two a.proper q u,(mem_inter.mp r).1,(mem_inter.mp r).2⟩

theorem at_date (a : Occurs T e) (m : p ∈ pairs T e c) : e ∈ common T p := by
  obtain ⟨i,u,j,v,_,rfl⟩ := crossing.mp (mem_filter.mp m).1
  rw [mem_common,forall_mem_insert]
  refine ⟨on_date.mpr ⟨a,_,e.left_mem c,u⟩,?_⟩
  intro k h
  rw [mem_singleton.mp h]
  exact on_date.mpr ⟨a,_,e.right_mem c,v⟩

theorem on_all_sides (a : Occurs T e) (t : e.Triple)
    (h : ∀ c : Channel, c ≠ .both → p ∈ pairs T e c) :
    ∀ i ∈ p, AllThree T e i := by
  have neg := a.proper.resolve_left t
  have ab := h .ab (by decide)
  have ac := h .ac (by decide)
  have bc := h .bc (by decide)
  obtain ⟨i,u,j,v,_,rfl⟩ := crossing.mp (mem_filter.mp ab).1
  change i ∈ side T e e.a at u
  change j ∈ side T e e.b at v
  have x := opposite (mem_filter.mp ac).1
  have y := opposite (mem_filter.mp bc).1
  simp only [L,R,Block.left,Block.right,reduceCtorEq,if_true,if_false] at x y
  have mi : Multiple T e i := by
    rcases y with ⟨r,_⟩|⟨r,_⟩
    · exact ⟨e.a,by simp,e.b,by simp,t,u,r⟩
    exact ⟨e.a,by simp,e.c,by simp,neg.1,u,r⟩
  have mj : Multiple T e j := by
    rcases x with ⟨_,r⟩|⟨_,r⟩
    · exact ⟨e.b,by simp,e.c,by simp,neg.2,v,r⟩
    exact ⟨e.a,by simp,e.b,by simp,t,r,v⟩
  have same (c) (ne : c ≠ Channel.both) :
      i ∈ L T e c ∩ R T e c ↔ j ∈ L T e c ∩ R T e c := by
    rcases (mem_filter.mp (h c ne)).2 (by simp [mi,mj]) with z|z
    · exact iff_of_true (z (by simp)) (z (by simp))
    exact iff_of_false (disjoint_left.mp z (by simp)) (disjoint_left.mp z (by simp))
  have s := same .ab (by decide)
  have s' := same .ac (by decide)
  have s'' := same .bc (by decide)
  simp [L,R,Block.left,Block.right,u,v] at s s' s''
  intro k hk A m
  simp [Block.members] at m
  simp at hk
  grind

end
end VectorSharing
