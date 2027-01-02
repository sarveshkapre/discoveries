import Sharing.Sharp.Bills

/-! # A simultaneous change that costs the observing team nothing
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

structure Adjustment (T : Family n) (I : Edge n) (z : Fin n → F)
    (β : Plane F) (x : Changes F n) : Prop where
  fits : Fits T I z β x
  primary : ∀ i ∈ I, x.1 i = 0
  reserve : ∀ i ∈ I, x.2.1 i = 0
  pair : ∀ i ∈ I, ∀ p : Edge n, i ∈ p → x.2.2 p = 0
  joint : ∀ v ∈ I, Thin T v →
    (∑ i ∈ common T v, (x.1 i).1) + ∑ p ∈ grid T v, x.2.2 p = β.1

theorem adjust {z : Fin n → F} (h : Valid T 2) (good : Labels z)
    (no : ¬wins T I) (β : Plane F) : ∃ x, Adjustment T I z β x := by
  obtain ⟨x,ok⟩ := vector_solution h good no β
  obtain ⟨R,pay,_⟩ := pay_all h no ok
  let y : Changes F n :=
    (fun i ↦ if i ∈ I then 0 else x.1 i,
     fun i ↦ if i ∈ I then 0 else x.2.1 i,
     fun p ↦ if ∀ i ∈ p, i ∉ I then if ∃ v, p ∈ bill T I v then R p else x.2.2 p else 0)
  refine ⟨y,?_,fun _ m ↦ if_pos m,fun _ m ↦ if_pos m,?_,?_⟩
  · intro e
    by_cases a : Active T I e
    case neg => simp [observe,a]
    refine Eq.trans ?_ (ok e)
    congr 1
    unfold total
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · exact sum_congr rfl fun i m ↦ if_neg (mem_sdiff.mp m).2
      exact sum_congr rfl fun i m ↦ congrArg (· • ray (z i))
        (show y.2.1 i = x.2.1 i from if_neg (mem_sdiff.mp (mem_filter.mp m).1).2)
    refine sum_congr rfl fun p m ↦ ?_
    have k : ¬∃ v, p ∈ bill T I v := fun ⟨v,hv⟩ ↦ disjoint_columns a.1 m v hv
    simp only [y,if_pos (mem_filter.mp m).2,if_neg k]
  · intro i hi p m
    exact if_neg fun z ↦ z i m hi
  intro v hv t
  have a : (∑ i ∈ common T v, (y.1 i).1) = ∑ i ∈ common T v \ I, (x.1 i).1 := by
    rw [←filter_notMem_eq_sdiff, sum_filter]
    exact sum_congr rfl fun i _ ↦ by by_cases c : i ∈ I <;> simp [y,c]
  have b : ∑ p ∈ grid T v, y.2.2 p = ∑ p ∈ bill T I v, R p := by
    rw [bill,if_pos ⟨hv,t⟩,Extra.remaining,sum_filter]
    refine sum_congr rfl fun p m ↦ ?_
    by_cases k : ∀ i ∈ p, i ∉ I
    · have l : ∃ w, p ∈ bill T I w := ⟨v,charged.mpr ⟨⟨hv,t⟩,m,k⟩⟩
      simp only [y,if_pos k,if_pos l]
    simp only [y,if_neg k]
  rw [a,b,pay,due,if_pos ⟨hv,t⟩,add_sub_cancel]

end
end Incidence
