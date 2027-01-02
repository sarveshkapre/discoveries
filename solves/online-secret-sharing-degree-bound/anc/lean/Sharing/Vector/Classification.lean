import Sharing.Vector.Repeated

/-! # The two kinds of rows with nonzero weight

A simple vertex cannot share an included pair with a multiple vertex.
If the row contains only multiple vertices, its only possible edges are
in the triple intersection.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {x y : Cell n} {F : Type} [Field F] {a : Law T I d F}

open Extra (cross member crossing)

def Simple (T : Family n) (I : Edge n) (e : Day n) (c : Channel) :=
  ∀ i ∈ (L T e c \ I) ∪ (R T e c \ I), ¬Multiple T e i

theorem simple_edge (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (ac : Active T I e c) (u : i ∈ L T e c \ I) (v : j ∈ R T e c \ I) :
    Multiple T e i ↔ Multiple T e j := by
  by_cases ne : i = j
  · rw [ne]
  by_cases all : ∀ k ∈ ({i,j} : Edge n), Multiple T e k
  · exact iff_of_true (all i (by simp)) (all j (by simp))
  have m : cell T d e {i,j} ∈ entries T I d (e,c) :=
    entry.mpr ⟨ac,in_hole.mpr ⟨member u v ne,fun h ↦ (all h).elim⟩,rfl⟩
  have key (k : Fin n) (hk : k ∈ ({i,j} : Edge n)) (z : Multiple T e k) : False := by
    obtain ⟨tr,s⟩ := heavy g hd nz m hk z
    have q := joint_of_multiple ac.1 z
    apply all
    intro x hx
    exact common_of_joint ac.1 q ac.2.1 ((s x hx).both c)
  exact iff_of_false (key i (by simp)) (key j (by simp))

theorem solid (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (h : ¬Simple T I e c) :
    ∀ i ∈ (L T e c \ I) ∪ (R T e c \ I), Multiple T e i := by
  obtain ⟨r,u,s,v,_,_⟩ := pair_exists m
  have join := fun {i j} (l : i ∈ L T e c \ I) (b : j ∈ R T e c \ I) ↦
    simple_edge g hd nz (entry.mp m).1 l b
  have flip (k) (z : k ∈ (L T e c \ I) ∪ (R T e c \ I)) :
      Multiple T e k ↔ Multiple T e s := by
    rcases mem_union.mp z with l|b
    · exact join l v
    exact (join u b).symm.trans (join u v)
  intro i hi
  by_contra noti
  exact h (fun k z h' ↦ noti ((flip _ hi).mpr ((flip _ z).mp h')))

theorem heavy_edge (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (h : ¬Simple T I e c) :
    e.Triple ∧ ∀ i ∈ x.1, AllThree T e i := by
  obtain ⟨i,u,_,_,_,r⟩ := pair_exists m
  exact heavy g hd nz m (i:=i) (by rw [r]; simp)
    (solid g hd nz m h i (mem_union_left _ u))

def core (T : Family n) (I : Edge n) (e : Day n) :=
  univ.filter fun i ↦ AllThree T e i ∧ i ∉ I

theorem core_sides (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (h : ¬Simple T I e c) :
    sides T I e c = core T I e := by
  obtain ⟨_,both⟩ := heavy_edge g hd nz m h
  obtain ⟨j,hj⟩ := holds m
  have jj := both j hj
  have jn := (mem_filter.mp (entry.mp m).2.1).2 j hj
  have js : j ∈ sides T I e c := mem_sdiff.mpr ⟨jj.both c,jn⟩
  ext i
  simp only [core,mem_filter,mem_univ,true_and]
  constructor
  · intro u
    refine ⟨?_,(mem_sdiff.mp u).2⟩
    by_cases eq : i = j
    · exact eq.symm ▸ jj
    have z : cell T d e {i,j} ∈ entries T I d (e,c) :=
      entry.mpr ⟨(entry.mp m).1,shared_edge u js eq,rfl⟩
    exact (heavy_edge g hd nz z h).2 i (by simp [cell])
  exact fun k ↦ mem_sdiff.mpr ⟨k.1.both c,k.2⟩

theorem core_hole (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (h : ¬Simple T I e c) :
    hole T I e c = cross (core T I e) (core T I e) := by
  ext p
  constructor
  · intro hp
    have w : cell T d e p ∈ entries T I d (e,c) := entry.mpr ⟨(entry.mp m).1,hp,rfl⟩
    have incl : p ⊆ core T I e := fun i hi ↦
      mem_filter.mpr ⟨mem_univ _,(heavy_edge g hd nz w h).2 i hi,(mem_filter.mp hp).2 i hi⟩
    obtain ⟨i,_,j,_,ne,rfl⟩ := crossing.mp (in_hole.mp hp).1
    exact member (incl (by simp : i ∈ ({i,j}:Edge n))) (incl (by simp)) ne
  rw [←core_sides g hd nz m h]
  intro hp
  obtain ⟨i,u,j,v,ne,rfl⟩ := crossing.mp hp
  exact shared_edge u v ne

end
end VectorSharing
