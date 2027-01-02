import Sharing.Sharp.Diagonal
import Sharing.Sharp.Patch

/-! # Solving all joint coordinates at once
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def due (T : Family n) (I : Edge n) (β : Plane F) (x : Changes F n) (v : Fin n) :=
  if v ∈ I ∧ Thin T v then β.1 - ∑ i ∈ common T v \ I, (x.1 i).1 else 0

theorem pay_all {x : Changes F n} {z : Fin n → F} {β : Plane F}
    (h : Valid T 2) (no : ¬wins T I) (ok : Fits T I z β x) :
    ∃ R : Edge n → F, (∀ v, ∑ p ∈ bill T I v, R p = due T I β x v) ∧
        (∀ p, (∀ v, p ∉ bill T I v) → R p = 0) := by
  apply Extra.balance_rows _ (bills_rigid h I)
  · intro v a
    unfold due
    split
    · next b =>
      apply sub_eq_zero.mpr
      exact (b.2.elim (fun s ↦ sink_paid h no ok s b.1 a)
        (fun s ↦ patch_paid h no ok s b.1 a)).symm
    rfl
  intro v w d d' p a b
  simp [due,(charged.mp a).1,(charged.mp b).1,no_common h d a,no_common h d' b]

theorem short_unique (a : Short T v) (b : Thin T w) : v = w := by
  apply end_eq a.1
  rcases b with r|r
  · exact fun y ↦ a.2 ⟨_,mem_filter.mpr ⟨mem_univ _,y,r⟩⟩
  exact r.1.1

theorem patch_disjoint (s : Patch T v) (m : p ∈ grid T v) (he : e ∈ back T v)
    (a : p ∈ Extra.cross (singles T e) (singles T e)) : False := by
  rw [s.single he] at a
  rw [grid,across,if_neg s.not_sink] at m
  obtain ⟨i,_,j,hj,_,rfl⟩ := Extra.crossing.mp m
  have f := (Extra.opposite a).elim id id
  exact (mem_sdiff.mp hj).2 (mem_filter.mp f.2).1

theorem sink_disjoint (s : Sink T v) (m : p ∈ grid T v) (he : e ∈ back T v)
    (a : p ∈ Extra.cross (singles T e) (singles T e)) : False := by
  obtain ⟨l,r,ne⟩ := two le_rfl s
  rw [grid,across,if_pos s,right,if_pos s] at m
  obtain ⟨i,hi,j,hj,_,rfl⟩ := Extra.crossing.mp m
  have f := (Extra.opposite a).elim id id
  have q := (mem_filter.mp f.1).2 _ (in_back.mp l).1 (in_prev.mp hi).1
    ((advancing l).trans (advancing he).symm)
  have q' := (mem_filter.mp f.2).2 _ (in_back.mp r).1 (in_prev.mp hj).1
    ((advancing r).trans (advancing he).symm)
  exact ne (q.trans q'.symm)

theorem disjoint_columns (he : e ∈ T) (m : p ∈ inside T I e) :
    ∀ v, p ∉ bill T I v := by
  intro v a
  obtain ⟨⟨_,hv⟩,b,_⟩ := charged.mp a
  have t := (mem_filter.mp m).1
  unfold internal at t
  split at t
  · next k =>
    have u := in_back.mpr ⟨he,short_unique k.1 hv⟩
    exact hv.elim (fun s ↦ sink_disjoint s b u t) (fun s ↦ patch_disjoint s b u t)
  exact notMem_empty _ t

end
end Incidence
