/- Counting ordered non-rainbow pairs of differences for a ternary linear map. -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators

namespace TernaryBlocks
open Module
noncomputable section
abbrev F := ZMod 3
abbrev Msg (k : ℕ) := Fin k → F
variable {k n : ℕ} (G : Msg k →ₗ[F] Msg n)

def Bad (a b : Msg k) : Prop :=
  ∀ i, G a i = 0 ∨ G b i = 0 ∨ G a i = G b i

def restrictAt (c : Msg k) : Msg k →ₗ[F] Msg n where
  toFun a i := if G c i = 0 then G a i else 0
  map_add' a b := by
    funext i
    by_cases h : G c i = 0 <;> simp [h]
  map_smul' t a := by
    funext i
    by_cases h : G c i = 0 <;> simp [h]

theorem scalar : ∀ a b : F, (a = 0 ∨ b = 0 ∨ a = b) ↔ (a+b = 0 → a = 0) := by
  decide

theorem bad_iff (a b : Msg k) :
    Bad G a b ↔ a ∈ LinearMap.ker (restrictAt G (a+b)) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    change (if G (a+b) i = 0 then G a i else 0) = 0
    split
    · apply (scalar _ _).mp (h i)
      simpa using ‹G (a+b) i = 0›
    · rfl
  · intro h i
    apply (scalar _ _).mpr
    intro he
    have e := congrFun h i
    change (if G (a+b) i = 0 then G a i else 0) = 0 at e
    simpa [he] using e

private theorem same_point {c d a : Msg k} (h : c = d)
    {u : a ∈ LinearMap.ker (restrictAt G c)}
    {v : a ∈ LinearMap.ker (restrictAt G d)} :
    HEq (⟨a,u⟩ : LinearMap.ker (restrictAt G c)) (⟨a,v⟩ : LinearMap.ker (restrictAt G d)) := by
  cases h
  exact HEq.rfl

def separate :
    {q : Msg k × Msg k // Bad G q.1 q.2} ≃
    (Σ c, LinearMap.ker (restrictAt G c)) where
  toFun q := ⟨q.val.1 + q.val.2, q.val.1, (bad_iff G _ _).mp q.property⟩
  invFun z := ⟨(z.2.val, z.1 - z.2.val), by
    dsimp
    apply (bad_iff G _ _).mpr
    rw [add_sub_cancel]
    exact z.2.property⟩
  left_inv q := by
    apply Subtype.ext
    simp
  right_inv z := by
    rcases z with ⟨c,⟨a,ha⟩⟩
    simp
    apply same_point
    simp

def hyperplaneRank (c : Msg k) := finrank F (LinearMap.range (restrictAt G c))

theorem bad_count :
    Nat.card {q : Msg k × Msg k // Bad G q.1 q.2} =
    ∑ c : Msg k, 3^(k - hyperplaneRank G c) := by
  classical
  rw [Nat.card_congr (separate G), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  have e := LinearMap.finrank_range_add_finrank_ker (restrictAt G c)
  rw [finrank_pi, Fintype.card_fin] at e
  have h : finrank F (LinearMap.ker (restrictAt G c)) = k - hyperplaneRank G c := by
    unfold hyperplaneRank
    omega
  rw [Module.natCard_eq_pow_finrank (K := F), h, Nat.card_eq_fintype_card, ZMod.card]

#print axioms bad_count
end
end TernaryBlocks
