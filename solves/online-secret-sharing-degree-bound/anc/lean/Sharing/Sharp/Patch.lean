import Sharing.Sharp.Empty

/-! # Charging a single terminal group to an earlier completed group
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem Patch.not_sink (s : Patch T v) : ¬Sink T v := by
  unfold Sink
  rw [s.2.1]
  decide

theorem Patch.prior_group (s : Patch T v) : right T v ∈ T ∧ Early (last (right T v)) := by
  rw [right,if_neg s.not_sink]
  exact mem_filter.mp (selected s.2.2)

theorem Patch.earlier (s : Patch T v) : last (right T v) < v := by
  have a := s.prior_group.2
  have t := s.1.1
  unfold Early at a t
  omega

theorem Patch.links (h : Valid T 2) (s : Patch T v) : Links T (last (right T v)) := by
  have x := s.prior_group
  have p := card_pos.mpr ⟨_,back_mem x.1⟩
  have q := back_size h (last (right T v))
  have a : ¬Sink T (last (right T v)) := fun k ↦
    s.1.2 ⟨_,mem_filter.mpr ⟨mem_univ _,x.2,k⟩⟩
  unfold Sink at a
  exact ⟨by omega,x.2⟩

theorem patch_paid {x : Changes F n} {z : Fin n → F} {β : Plane F}
    (h : Valid T 2) (no : ¬wins T I) (ok : Fits T I z β x)
    (s : Patch T v) (hv : v ∈ I) (a : ¬(bill T I v).Nonempty) :
    ∑ i ∈ common T v \ I, (x.1 i).1 = β.1 := by
  have t : Thin T v := .inr s
  rw [bill,if_pos ⟨hv,t⟩,across,if_neg s.not_sink] at a
  obtain ⟨j,m⟩ := left_missing no t.head hv
  have eq : common T v \ I = right T v \ I := by
    apply Subset.antisymm
    · exact fun i hi ↦ mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).2,(mem_sdiff.mp hi).2⟩
    intro i hi
    obtain ⟨l,w⟩ := mem_sdiff.mp hi
    have y : i ∈ left T v := by
      by_contra k
      have q := (mem_sdiff.mp m).1
      exact a ⟨_,Extra.member m (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨l,k⟩,w⟩)
        (fun r ↦ k (r ▸ q))⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨y,l⟩,w⟩
  have b := s.links h
  have r := s.prior_group
  have act : Active T I (right T v) := ⟨r.1,Or.inl b⟩
  have data := ok (right T v)
  have hidden_eq : hidden T I (right T v) = right T v \ I := by rw [hidden,points,if_pos b]
  have sp : spenders T I (right T v) = ∅ := by
    rw [spenders,hidden_eq,←eq]
    apply eq_empty_of_forall_notMem
    intro i y
    obtain ⟨inb,use⟩ := mem_filter.mp y
    obtain ⟨a1,a2⟩ := mem_inter.mp (mem_sdiff.mp inb).1
    have lt : last (right T v) < last (first T v) := by rw [advancing t.head]; exact s.earlier
    exact no_old h r.1 (in_back.mp t.head).1 (fun q ↦ lt.ne (congrArg last q)) a2
      (in_prev.mp a1).1 lt.le use.2.1
  have pad : inside T I (right T v) = ∅ := by
    simp [inside,internal,not_both b]
  rw [observe,if_pos act,if_neg (not_both b),total,sp,pad,hidden_eq,sum_empty,sum_empty,
    add_zero,add_zero,LinearMap.id_apply,LinearMap.id_apply] at data
  rw [eq,←data,Prod.fst_sum]

end
end Incidence
