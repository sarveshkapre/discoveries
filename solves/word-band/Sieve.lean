import Mathlib

namespace FactorPoset.Bounds
open Finset

/-- A lower bound on the prime in position n+1. -/
def threshold (n : ℕ) : ℕ :=
  if n < 11 then [2,3,5,7,11,13,17,19,23,29,31][n]?.getD 0 else 3*(n+1)

def floorProd (n : ℕ) := ∏ i ∈ range n, threshold i

lemma small_primes : ((range 37).filter Nat.Prime).card = 11 := by decide +kernel

lemma residue {a : ℕ} (ha : 37≤a) (hp : a.Prime) : a%2 = 1 ∧ a%3 ≠ 0 := by
  have n : ¬2 ∣ a := fun h => by rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have m : ¬3 ∣ a := fun h => by rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  omega

lemma threshold_count (n : ℕ) :
    ((range (threshold n)).filter Nat.Prime).card ≤ n := by
  by_cases h : n < 11
  · interval_cases n <;> decide +kernel
  rw [threshold,if_neg h]
  let T := (range (3*(n+1))).filter Nat.Prime
  let S := T.filter fun a => 37 ≤ a
  have hi : Set.InjOn (fun a : ℕ => a/3) ↑S := by
    intro a ha b hb eq
    obtain ⟨u,va⟩ := mem_filter.mp ha
    obtain ⟨v,vb⟩ := mem_filter.mp hb
    have m := residue va (mem_filter.mp u).2
    have k := residue vb (mem_filter.mp v).2
    dsimp at eq
    omega
  have b : S.card ≤ n-11 := by
    rw [←card_image_of_injOn hi]
    have sub : S.image (fun a => a/3) ⊆ Icc 12 n := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨u,v⟩ := mem_filter.mp ha
      have := mem_range.mp (mem_filter.mp u).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
  have sub : T ⊆ ((range 37).filter Nat.Prime) ∪ S := by
    intro a ha
    by_cases u : 37 ≤ a
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,u⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp ha).2⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [small_primes];omega))

lemma max_bound {s : Finset ℕ} {p : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (hi : ∀ a ∈ s, a < p) : threshold s.card ≤ p := by
  by_contra! h
  have hn : p ∉ s := fun e => lt_irrefl _ (hi _ e)
  have sub : insert p s ⊆ (range (threshold s.card)).filter Nat.Prime := by
    intro a ha
    rcases mem_insert.mp ha with rfl|m
    · exact mem_filter.mpr ⟨mem_range.mpr h,hp⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((hi _ m).trans h),hs _ m⟩
  have := (card_le_card sub).trans (threshold_count _)
  rw [card_insert_of_notMem hn] at this
  omega

theorem min_product (s : Finset ℕ) (hs : ∀ a ∈ s, Nat.Prime a) :
    floorProd s.card ≤ ∏ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp [floorProd]
  | @insert p s h ih =>
    have hn : p ∉ s := fun e => lt_irrefl _ (h _ e)
    have s' : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    rw [card_insert_of_notMem hn,prod_insert hn,floorProd,prod_range_succ,mul_comm]
    exact Nat.mul_le_mul (max_bound s' (hs p (mem_insert_self ..)) h) (ih s')

#print axioms min_product
end FactorPoset.Bounds
