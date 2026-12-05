import HashExpectation
import TypeClass

/-! Uniform finite laws on type classes and collision counts of their
marginal views. -/
namespace CsirmazAudit
open Real

noncomputable def uniformLaw (A : Type) [Fintype A] [Nonempty A] : FiniteLaw A where
  prob _ := 1 / Fintype.card A
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero)

theorem uniform_entropy (A : Type) [Fintype A] [Nonempty A] :
    entropy (uniformLaw A).prob = log (Fintype.card A) := by
  have hk : 0 < Fintype.card A := Fintype.card_pos
  simpa [uniformLaw, entropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (entropy_uniform (Fintype.card A) hk)

private theorem indicator_sum {T : Type} [Fintype T] (predicate : T → Prop)
    [DecidablePred predicate] :
    (∑ y, if predicate y then (1 : ℝ) else 0) = Nat.card {y // predicate y} := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_typeclass_projection {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {n : ℕ}
    (word : Fin n → A) (f : A → B) :
    letI : Nonempty (TypeClass word) := ⟨⟨word, Equiv.refl _, rfl⟩⟩
    letI : Nonempty (TypeClass (f ∘ word)) := ⟨⟨f ∘ word, Equiv.refl _, rfl⟩⟩
    ∀ v, margin (TypeClass.project word f) (uniformLaw (TypeClass word)).prob v =
      (uniformLaw (TypeClass (f ∘ word))).prob v := by
  classical
  intro v
  obtain ⟨x, hx⟩ := TypeClass.project_surjective word f v
  have pos : 0 < Fintype.card (TypeClass.Fibre f v) := Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have dim := TypeClass.card_project_fibre f v
  unfold margin
  simp only [uniformLaw]
  rw [show (∑ x : TypeClass word,
      if TypeClass.project word f x = v then 1 / (Fintype.card (TypeClass word) : ℝ) else 0) =
        (∑ x : TypeClass word, if TypeClass.project word f x = v then (1 : ℝ) else 0) /
          Fintype.card (TypeClass word) from
    by rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; split <;> simp_all]
  rw [indicator_sum, @Nat.card_eq_fintype_card (TypeClass.Fibre f v) (TypeClass.instFintypeFibre f v),
    dim, Nat.cast_mul]
  have nz : (Fintype.card (TypeClass.Fibre f v) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp [nz]

theorem typeclass_collisionPairs {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {n : ℕ}
    (word : Fin n → A) (f : A → B) :
    collisionPairs (TypeClass.project word f) =
      (Fintype.card (TypeClass word) : ℝ)^2 / Fintype.card (TypeClass (f ∘ word)) := by
  classical
  let v : TypeClass (f ∘ word) := ⟨f ∘ word, Equiv.refl _, rfl⟩
  have pos : 0 < Fintype.card (TypeClass (f ∘ word)) := Fintype.card_pos_iff.mpr ⟨v⟩
  unfold collisionPairs
  have eq (x : TypeClass word) : (∑ y : TypeClass word,
      if TypeClass.project word f x = TypeClass.project word f y then (1 : ℝ) else 0) =
        Fintype.card (TypeClass.Fibre f (TypeClass.project word f x)) := by
    calc
      _ = ∑ y : TypeClass word, if TypeClass.project word f y = TypeClass.project word f x then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases a : TypeClass.project word f x = TypeClass.project word f y <;> simp [a, eq_comm]
      _ = (Nat.card (TypeClass.Fibre f (TypeClass.project word f x)) : ℝ) := indicator_sum _
      _ = _ := by
        rw [@Nat.card_eq_fintype_card (TypeClass.Fibre f (TypeClass.project word f x))
          (TypeClass.instFintypeFibre f (TypeClass.project word f x))]
  have count (x : TypeClass word) :
      Fintype.card (TypeClass.Fibre f (TypeClass.project word f x)) =
      Fintype.card (TypeClass.Fibre f v) :=
    Fintype.card_congr (TypeClass.equivFibre f _ _)
  simp only [eq, count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [TypeClass.card_project_fibre f v, Nat.cast_mul]
  field_simp

#print axioms uniform_typeclass_projection
#print axioms typeclass_collisionPairs
end CsirmazAudit
