import SimultaneousHash
import Mathlib.Data.ZMod.Basic

/-! Counting random-function collisions exactly. For distinct inputs, a
uniformly chosen function to an additive alphabet agrees with probability
one over the alphabet size. -/
namespace CsirmazAudit

private def hashDistanceEquiv {A G : Type} [DecidableEq A] [AddGroup G]
    {x y : A} (different : x ≠ y) :
    G × {f : A → G // f x = f y} ≃ (A → G) where
  toFun z a := if a = x then z.2.val a + z.1 else z.2.val a
  invFun f := ⟨-f y + f x, ⟨fun a ↦ if a = x then f y else f a, by simp [different.symm]⟩⟩
  left_inv z := by
    rcases z with ⟨r, ⟨f, eq⟩⟩
    apply Prod.ext
    · simp [different.symm, eq]
    · apply Subtype.ext
      funext a
      by_cases h : a = x
      · subst a
        simp [different.symm, eq]
      · simp [h]
  right_inv f := by
    funext a
    by_cases h : a = x
    · subst a
      simp
    · simp [h]

theorem hash_collision_count {A G : Type} [Fintype A] [DecidableEq A] [Fintype G]
    [DecidableEq G] [AddGroup G] {x y : A} (different : x ≠ y) :
    Fintype.card G * Fintype.card {f : A → G // f x = f y} = Fintype.card (A → G) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (hashDistanceEquiv different)

theorem expected_hash_collision {A G : Type} [Fintype A] [DecidableEq A] [Fintype G]
    [DecidableEq G] [AddGroup G] {x y : A} (different : x ≠ y) :
    (∑ f : A → G, if f x = f y then (1 : ℝ) else 0) / Fintype.card (A → G) =
      1 / Fintype.card G := by
  classical
  have c := hash_collision_count (G := G) different
  have domain : 0 < Fintype.card (A → G) := Fintype.card_pos
  have codomain : 0 < Fintype.card G := Fintype.card_pos
  have filtered : (∑ f : A → G, if f x = f y then (1 : ℝ) else 0) =
      Fintype.card {f : A → G // f x = f y} := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact (Fintype.card_subtype _).symm
  rw [filtered]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt domain))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt codomain))).2
  rw [one_mul, mul_comm]
  exact_mod_cast c

#print axioms expected_hash_collision
end CsirmazAudit
