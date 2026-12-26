module

public import Mathlib.Tactic

@[expose] public section

namespace PaidSeparator

abbrev Node (s m b : Nat) := Fin s ⊕ (Fin m × Fin b)

def Here (z : Fin m) : Node s m b → Prop :=
  Sum.elim (fun _ => True) (fun p => p.1 = z)

end PaidSeparator

open PaidSeparator

/-- The separator condition gives an exact rectangular description of rejection at every row and column. -/
theorem PEqualNP.PaidDepth.SeparatorComplement :
    ∀ (r c s m b : Nat) (_hm : 0 < m)
      (seed : Node s m b → Prop) (dep : Node s m b → Bool → Node s m b → Prop)
      (level : Node s m b → Nat)
      (A : Node s m b → Bool → Set (Fin r)) (B : Node s m b → Bool → Set (Fin c))
      (outR : Set (Fin r)) (outC : Set (Fin c)) (v : Node s m b → Fin r → Fin c → Prop),
    (∀ i e j, dep i e j → level j < level i) →
    (∀ i e j, dep i e j → ∃ z, Here z i ∧ Here z j) →
    (∀ i x y, v i x y ↔ ∀ e, x ∈ A i e ∨ y ∈ B i e ∨ ∃ j, dep i e j ∧ v j x y) →
    ∃ L : (Fin s → Option Bool) → Fin m → (Fin b → Bool) → Set (Fin r),
    ∃ R : (Fin s → Option Bool) → Fin m → (Fin b → Bool) → Set (Fin c),
    ∀ x y, (¬ (x ∈ outR ∨ y ∈ outC ∨ ∃ i, seed i ∧ v i x y)) ↔
      ∃ σ, ∀ z, ∃ β, x ∈ L σ z β ∧ y ∈ R σ z β := by
  sorry

/-- Every forest in the stated inductive class satisfies n times 4^t at most 2^k times 3^t. -/
theorem PEqualNP.PaidDepth.FormulaTraceBound :
    ∀ k t n : Nat,
    (∀ P : Nat → Nat → Nat → Prop, P 0 0 1 →
      (∀ a i u b j v, P a i u → P b j v → P (a+b) (i+j) (u*v)) →
      (∀ a i u b j v, P a i u → P b j v →
        P (a+b+1) (i+j+(if a+b=0 then 0 else 1)) (u+v)) →
      P k t n) →
    n * 4^t ≤ 2^k * 3^t := by
  sorry

/-- The specified prefix and suffix assignments give the equivalent local rejection condition with shared gates. -/
theorem PEqualNP.PaidDepth.MatchedPrefix :
    ∀ (s n : Nat) (I : Type) (raw : (Fin s ⊕ Fin n) → Bool → I → Prop)
      (dep : (Fin s ⊕ Fin n) → Bool → (Fin s ⊕ Fin n) → Prop)
      (level : (Fin s ⊕ Fin n) → Nat) (wire : (Fin s ⊕ Fin n) → I → Prop),
    (∀ i e j, dep i e j → level j < level i) →
    (∀ i e j, ¬dep (.inr i) e (.inr j)) →
    (∀ i x, wire i x ↔ ∀ e, raw i e x ∨ ∃ j, dep i e j ∧ wire j x) →
    ∀ (need : Fin s → Prop) (keep extra : Fin n → Prop) (x : I),
      ((∀ i, need i → ¬wire (.inl i) x) ∧
       (∀ j, keep j ∨ extra j → ¬wire (.inr j) x)) ↔
      ∃ right : Fin n → Bool,
        (∀ j, extra j → ¬raw (.inr j) (right j) x) ∧
        ∃ σ : Fin s → Option Bool,
          (∀ i, need i → (σ i).isSome = true) ∧
          (∀ j, extra j → ∀ i, dep (.inr j) (right j) (.inl i) → (σ i).isSome = true) ∧
          (∀ i e, σ i = some e → ¬raw (.inl i) e x ∧
             ∀ j, dep (.inl i) e (.inl j) → (σ j).isSome = true) ∧
          ∃ left : Fin n → Bool, ∀ j,
            (keep j ∨ ∃ i e, σ i = some e ∧ dep (.inl i) e (.inr j)) →
            ¬raw (.inr j) (left j) x ∧
             ∀ i, dep (.inr j) (left j) (.inl i) → (σ i).isSome = true := by
  sorry
