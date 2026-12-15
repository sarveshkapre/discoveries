import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
Fix the apex to color zero. S contains the old vertices of color one,
p takes each old vertex to its successor. The cost below counts old edges
by their heads, and shadows by the successors of their indices.
-/
namespace ShadowCost
open Finset
variable {A : Type} [DecidableEq A] [Fintype A]

def cost (p : A → A) (S : Finset A) : ℕ :=
  (S ∩ S.image p).card + (Fintype.card A - (S ∪ S.image p).card)
    + (S ∪ (S.image p).image p).card

theorem majority (b c : Bool) :
    min (1 + (!b).toNat + (!c).toNat) (b.toNat + c.toNat)
      = (b || c).toNat := by
  cases b <;> cases c <;> decide

variable {p : A → A} (inj : Function.Injective p)
include inj

omit [Fintype A] inj in
theorem two_steps (S : Finset A) (r : ℕ)
    (period : ∀ a, p^[2*r+1] a = a)
    (same : (S.image p).image p = S) : S.image p = S := by
  have even : ∀ k, S.image (p^[2*k]) = S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add,← image_image,ih]
      simpa [Function.iterate_succ,image_image] using same
  calc
    S.image p = (S.image (p^[2*r])).image p := by rw [even]
    _ = S.image (p^[2*r+1]) := by
      rw [image_image,Nat.add_comm,Function.iterate_add]
      rfl
    _ = S := by rw [show p^[2*r+1] = id from funext period,image_id]

theorem even_cost (S : Finset A) (r : ℕ) (order : Fintype.card A = 2*r) :
    r ≤ cost p S ∧ (cost p S = r → S.card = r ∧ (S ∩ S.image p).card = 0) := by
  have len := card_union_add_card_inter S (S.image p)
  rw [card_image_of_injective _ inj] at len
  have := card_le_univ (S ∪ S.image p)
  have := card_le_card (subset_union_left (s₁ := S) (s₂ := (S.image p).image p))
  unfold cost
  omega

theorem odd_cost (S : Finset A) (r : ℕ) (pos : 1 ≤ r)
    (order : Fintype.card A = 2*r+1)
    (period : ∀ a, p^[2*r+1] a = a) :
    r + 2 ≤ cost p S ∧
      (cost p S = r+2 → 2 ≤ r → S.card = r ∧ (S ∩ S.image p).card = 0) := by
  have len := card_union_add_card_inter S (S.image p)
  rw [card_image_of_injective _ inj] at len
  have := card_le_univ (S ∪ S.image p)
  have sub : S ⊆ S ∪ (S.image p).image p := subset_union_left
  have lower := card_le_card sub
  unfold cost
  by_cases e : (S ∪ (S.image p).image p).card ≤ S.card
  · have eq := eq_of_subset_of_card_le sub e
    have sub' : (S.image p).image p ⊆ S := by
      exact subset_union_right.trans (le_of_eq eq.symm)
    have same : (S.image p).image p = S := by
      apply eq_of_subset_of_card_le sub'
      rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    have fixed := two_steps S r period same
    have un : (S ∪ S.image p).card = S.card := by rw [fixed,union_idempotent]
    omega
  · omega

#print axioms majority
#print axioms two_steps
#print axioms even_cost
#print axioms odd_cost
end ShadowCost
