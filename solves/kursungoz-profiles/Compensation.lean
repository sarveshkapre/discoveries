import Mathlib

/-! M is the threshold function of the nested symmetric intervals.
A drop that has no matching gain uses one distinct unit of endpoint mass. -/
namespace RankBox
open Finset

def deficit (M : ℕ → ℤ) (D : ℤ) (n i : ℕ) : ℤ := D+i-M (n-i)

theorem charge (M : ℕ → ℤ) (D : ℤ) (L S n i : ℕ)
    (hsub : ∀ x y, M (x+y) ≤ M x + M y + 1)
    (hL : n < L) (hS : n < S) (hi : i < n)
    (loss : D+S-n+(i+1:ℕ) ≤ M (L-1-i)) (miss : M (n-i) < D+i+1) :
    0 ≤ deficit M D n i ∧ deficit M D n i < M (L-(n+1)) := by
  have h := hsub (L-(n+1)) (n-i)
  rw [show L-(n+1)+(n-i) = L-1-i by omega] at h
  unfold deficit
  omega

theorem charge_strict (M : ℕ → ℤ) (D : ℤ) (n : ℕ) (hm : Monotone M) :
    StrictMono (deficit M D n) := by
  intro i j h
  have h' := hm (show n-j ≤ n-i by omega)
  unfold deficit
  omega

theorem paid (M : ℕ → ℤ) (D : ℤ) (L S n : ℕ) (hd : 0 ≤ D)
    (hm : Monotone M) (hn : ∀ i, 0 ≤ M i)
    (hsub : ∀ x y, M (x+y) ≤ M x + M y + 1)
    (hL : n < L) (hS : n < S)
    (U : Finset ℕ) (bad : ∀ i ∈ U, i < n ∧ D+S-n+(i+1:ℕ) ≤ M (L-1-i) ∧ M (n-i) < D+i+1) :
    (U.card : ℤ) ≤ min (M (L-(n+1))) (D+S) := by
  apply le_min
  · have hs : U.image (deficit M D n) ⊆ Ico (0:ℤ) (M (L-(n+1))) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi',h₁,h₂⟩ := bad i hi
      exact mem_Ico.mpr (charge M D L S n i hsub hL hS hi' h₁ h₂)
    have h := card_le_card hs
    rw [card_image_of_injective _ (charge_strict M D n hm).injective,Int.card_Ico,sub_zero] at h
    have := hn (L-(n+1))
    omega
  · have hs : U ⊆ range n := fun i hi => mem_range.mpr (bad i hi).1
    have he := card_le_card hs
    rw [card_range] at he
    omega

lemma far (d K S i j b : ℕ) (h : 2 ≤ d) (hs : K ≤ d*S)
    (hb : i+j = 2*b+K) (ht : (d-1)*i ≤ j) : i ≤ b+S := by
  by_contra! ha
  have h₁ := Nat.mul_le_mul_left d (show b+S+1 ≤ i by omega)
  have h₂ := Nat.mul_le_mul_right b h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₁
  rw [Nat.sub_mul,one_mul,Nat.sub_le_iff_le_add] at ht
  omega

#print axioms paid
#print axioms far
end RankBox
