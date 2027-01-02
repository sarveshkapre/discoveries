import Sharing.Sharp.Targets

/-! # A nonzero row forces an opposite row at every missing participant
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {ω : Weight F n}

namespace Relation
variable (b : Relation z T I ω)
include b

theorem primary (i : Fin n) (x : Plane F) :
    (∑ e ∈ univ.filter fun e ↦ i ∈ hidden T I e, ω e x) = 0 := by
  have h := b.vanishes (Pi.single i x,0,0)
  simpa [total,sum_pi_single',apply_ite (ω _),sum_filter] using h

theorem pay (i : Fin n) :
    (∑ e ∈ univ.filter fun e ↦ i ∈ spenders T I e, ω e (ray (z i))) = 0 := by
  have h := b.vanishes (0,Pi.single i 1,0)
  simpa [total,Pi.single_apply,ite_smul,sum_ite_eq',apply_ite (ω _),sum_filter] using h

theorem row (p : Edge n) :
    (∑ e ∈ univ.filter fun e ↦ p ∈ inside T I e, ω e (up F)) = 0 := by
  have h := b.vanishes (0,0,Pi.single p 1)
  simpa [total,Pi.single_apply,ite_smul,sum_ite_eq',apply_ite (ω _),sum_filter] using h

theorem present (a : ω e ≠ 0) : e ∈ T := (b.active e a).1

theorem other (a : ω e ≠ 0) (mi : i ∈ hidden T I e) :
    ∃ f, e ≠ f ∧ i ∈ hidden T I f ∧ ω f ≠ 0 := by
  by_contra! alone
  apply a
  apply LinearMap.ext
  intro x
  have t := b.primary i x
  rw [sum_eq_single_of_mem e (by simpa using mi)] at t
  · exact t
  intro f hf fe
  rw [alone f fe.symm (mem_filter.mp hf).2,LinearMap.zero_apply]

theorem opposite (g : Valid T 2) (a : ω e ≠ 0) (mi : i ∈ hidden T I e)
    (ne : e ≠ f) (mj : i ∈ hidden T I f) (c : ω f ≠ 0) (x : Plane F) :
    ω e x + ω f x = 0 := by
  have t := b.primary i x
  have sub : ({e,f} : Family n) ⊆ univ.filter fun t ↦ i ∈ hidden T I t := by
    simp [insert_subset_iff,mi,mj]
  rw [←sum_subset sub] at t
  · simpa [ne] using t
  intro q hq outside
  by_cases h : ω q = 0
  · simp [h]
  have eq := only_two g (b.present a) (b.present c) ne (in_points (mem_sdiff.mp mi).1)
    (in_points (mem_sdiff.mp mj).1) (b.present h) (in_points (mem_sdiff.mp (mem_filter.mp hq).2).1)
  exact (outside (by simpa using eq)).elim

theorem spare (g : Valid T 2) (a : ω e ≠ 0) (mi : i ∈ hidden T I e)
    (hit : Uses T i e) : ω e (ray (z i)) = 0 := by
  have t := b.pay i
  have yi : i ∈ spenders T I e := mem_filter.mpr ⟨mi,hit⟩
  rw [sum_eq_single_of_mem e (by simpa using yi)] at t
  · exact t
  intro f hf fe
  by_cases q : ω f = 0
  · simp [q]
  have other := (mem_filter.mp ((mem_filter.mp hf).2 : i ∈ spenders T I f)).2
  have ie := (in_prev.mp hit.1).1
  have jf := (in_prev.mp other.1).1
  obtain ⟨l,hl,il,ll⟩ := hit.2.1
  obtain ⟨m,hm,im,mm⟩ := other.2.1
  have aa := only_two g (b.present a) (b.present q) fe.symm ie jf hl il
  have bb := only_two g (b.present a) (b.present q) fe.symm ie jf hm im
  rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> omega

end Relation

end
end Incidence
