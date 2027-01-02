import Sharing.Sharp.Empty

/-! # Empty cross grids already have the correct first coordinate
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {x : Changes F n} {z : Fin n → F} {β : Plane F}

omit [NeZero n] in
theorem same_singletons {A B : Edge n} (m : A.Nonempty) (t : B.Nonempty)
    (h : ¬(Extra.cross A B).Nonempty) : ∃ i, A = {i} ∧ B = {i} := by
  have eq (i) (hi : i ∈ A) (j) (hj : j ∈ B) : i = j :=
    by_contradiction fun ne ↦ h ⟨_,Extra.member hi hj ne⟩
  obtain ⟨i,hi⟩ := m
  obtain ⟨j,hj⟩ := t
  obtain rfl := eq i hi j hj
  exact ⟨i,eq_singleton_iff_unique_mem.mpr ⟨hi,fun k hk ↦ eq k hk i hj⟩,
    eq_singleton_iff_unique_mem.mpr ⟨hj,fun k hk ↦ (eq i hi k hk).symm⟩⟩

theorem sink_paid (h : Valid T 2) (no : ¬wins T I) (ok : Fits T I z β x)
    (s : Sink T v) (hv : v ∈ I) (a : ¬(bill T I v).Nonempty) :
    ∑ i ∈ common T v \ I, (x.1 i).1 = β.1 := by
  have t : Thin T v := .inl s
  obtain ⟨u,w,ne⟩ := two le_rfl s
  rw [bill,if_pos ⟨hv,t⟩,across,if_pos s,left,right,if_pos s] at a
  obtain ⟨i,l,r⟩ := same_singletons (left_missing no u hv) (left_missing no w hv) a
  have il := (mem_sdiff.mp (show i ∈ prev (first T v) \ I by rw [l]; simp))
  have ir := (mem_sdiff.mp (show i ∈ prev (second T v) \ I by rw [r]; simp))
  have mem : common T v \ I = {i} := by
    ext j
    rw [common,left,right,if_pos s,mem_sdiff,mem_inter]
    have a1 := Finset.ext_iff.mp l j
    have a2 := Finset.ext_iff.mp r j
    rw [mem_sdiff] at a1 a2
    exact ⟨fun ⟨⟨m,_⟩,n⟩ ↦ a1.mp ⟨m,n⟩,
      fun q ↦ ⟨⟨(a1.mpr q).1,(a2.mpr q).1⟩,(a1.mpr q).2⟩⟩
  have hu := (in_back.mp u).1
  have hw := (in_back.mp w).1
  have tu := (advancing u).trans (advancing w).symm
  have pu := (in_prev.mp il.1).1
  have pw := (in_prev.mp ir.1).1
  have c := ok.charge t u hv (no_old h hu hw ne pu pw tu.le) l
  have d := ok.charge t w hv (no_old h hw hu ne.symm pw pu tu.ge) r
  simp only [slope,advancing u,advancing w,if_pos,if_neg ne.symm,along,zero_mul,
    sub_zero,one_mul] at c d
  rw [mem,sum_singleton]
  rw [c] at d
  exact sub_right_inj.mp d

end
end Incidence
