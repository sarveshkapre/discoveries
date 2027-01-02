import Sharing.Sharp.Grids

/-! # A repeated grid without a private pair has no common vertex
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem bills_touch (h : Valid T 2) (d : ¬Extra.Single (bill T I) v)
    (a : p ∈ bill T I v) (b : g ∈ bill T I v) (ip : i ∈ p) (ig : i ∈ g)
    (u : p ∈ bill T I w) : g ∈ bill T I w := by
  by_cases r : v = w
  · rwa [←r]
  obtain ⟨j,s,t⟩ := again d b
  rwa [same_date h a b ip ig r s u t]

theorem bills_sync (h : Valid T 2) (d : ¬Extra.Single (bill T I) v)
    (a : p ∈ bill T I v) (b : g ∈ bill T I v)
    (u : p ∈ bill T I w) : g ∈ bill T I w := by
  have hv := (charged.mp a).1
  have m : bill T I v = Extra.cross (left T v \ I) (across T v \ I) := if_pos hv
  obtain ⟨i,hi,_,_,_,eq⟩ := Extra.crossing.mp (m ▸ a)
  obtain ⟨_,_,j,hj,_,eq'⟩ := Extra.crossing.mp (m ▸ b)
  have ip : i ∈ p := by rw [eq]; simp
  have jg : j ∈ g := by rw [eq']; simp
  by_cases ne : i = j
  · subst j
    exact bills_touch h d a b ip jg u
  have k : ({i,j} : Edge n) ∈ bill T I v := m.symm ▸ Extra.member hi hj ne
  exact bills_touch h d k b (by simp) jg (bills_touch h d a k ip (by simp) u)

theorem bills_rigid (h : Valid T 2) (I : Edge n) : Extra.Rigid (bill T I) := by
  intro v d p a g b
  ext w
  rw [Extra.sees,Extra.sees]
  exact ⟨bills_sync h d a b,bills_sync h d b a⟩

theorem no_common (h : Valid T 2) (d : ¬Extra.Single (bill T I) v)
    (a : p ∈ bill T I v) : common T v \ I = ∅ := by
  obtain ⟨w,r,b⟩ := again d a
  obtain ⟨sv,_⟩ := both_sinks (charged.mp a).1.2 (charged.mp b).1.2 r
  have hv := (charged.mp a).1
  have m : bill T I v = Extra.cross (left T v \ I) (right T v \ I) := by
    rw [bill,if_pos hv,across,if_pos sv]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨l,t⟩ := mem_sdiff.mp hi
  obtain ⟨lf,rt⟩ := mem_inter.mp l
  have mem : i ∈ (bill T I v).biUnion id := by
    rw [m,Extra.support ⟨p,m ▸ a⟩]
    exact mem_union_left _ (mem_sdiff.mpr ⟨lf,t⟩)
  obtain ⟨g,mg,ig⟩ := mem_biUnion.mp mem
  obtain ⟨k,ne,c⟩ := again d mg
  have sk := (both_sinks hv.2 (charged.mp c).1.2 ne).2
  obtain ⟨e,he,ie⟩ := at_sink sk (charged.mp c).2.1 ig
  obtain ⟨x,y,q⟩ := two le_rfl sv
  rw [right,if_pos sv] at rt
  have z := only_two h (in_back.mp x).1 (in_back.mp y).1 q
    (in_prev.mp lf).1 (in_prev.mp rt).1 (in_back.mp he).1 (in_prev.mp ie).1
  have ev : last e = v := z.elim (fun e ↦ e.symm ▸ advancing x) (fun e ↦ e.symm ▸ advancing y)
  exact ne (ev.symm.trans (advancing he))

end
end Incidence
