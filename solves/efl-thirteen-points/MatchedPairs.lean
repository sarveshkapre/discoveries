import Mathlib

/-! A signed count of ordered pairs with no common member. -/
namespace PointExtension
open Finset

variable {α : Type} [DecidableEq α]

theorem cancel_subsets (A : Finset α) :
    (∑ R ∈ A.powerset, (-1:ℤ)^R.card) = if A = ∅ then 1 else 0 := by
  have h := prod_one_add (f:=fun _ : α => (-1:ℤ)) A
  simp only [prod_const,add_neg_cancel] at h
  rw [← h]
  split
  · rename_i he
    simp [he]
  · rename_i he
    exact zero_pow (by simpa using he : A.card ≠ 0)

def pairs (D : Finset (Finset α)) := (D ×ˢ D).filter fun e => e.1 ∩ e.2 = ∅

theorem signed_pairs (D : Finset (Finset α))
    (down : ∀ A ∈ D, ∀ R ⊆ A, R ∈ D) :
    ((pairs D).card : ℤ) =
      ∑ R ∈ D, (-1:ℤ)^R.card * ((D.filter fun A => R ⊆ A).card:ℤ)^2 := by
  have sign (e : Finset α × Finset α) (he : e ∈ D ×ˢ D) :
      (if e.1 ∩ e.2 = ∅ then (1:ℤ) else 0) =
      ∑ R ∈ D, if R ⊆ e.1 ∧ R ⊆ e.2 then (-1:ℤ)^R.card else 0 := by
    rw [← cancel_subsets,← sum_filter]
    have hu : (e.1 ∩ e.2).powerset = D.filter (fun R => R ⊆ e.1 ∧ R ⊆ e.2) := by
      ext R
      simp only [mem_powerset,mem_filter,subset_inter_iff]
      exact ⟨fun h => ⟨down e.1 (mem_product.mp he).1 R h.1,h⟩,fun h => h.2⟩
    rw [hu]
  unfold pairs
  rw [← sum_boole,sum_congr rfl sign,sum_comm]
  apply sum_congr rfl
  intro R _
  rw [← sum_filter,filter_product (fun A => R ⊆ A) (fun A => R ⊆ A),
    sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq,mul_comm]

end PointExtension
#print axioms PointExtension.signed_pairs
