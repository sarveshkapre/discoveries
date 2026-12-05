import TypeClass
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! The multinomial count follows by counting coordinate permutations and their
fibres. The stabilizer of a word is a product of symmetric groups on its
individual symbol positions. -/
namespace CsirmazAudit

private def preserveEquiv {I A : Type} (f : I → A) :
    {e : Equiv.Perm I // f ∘ e = f} ≃ ((a : A) → Equiv.Perm {i // f i = a}) where
  toFun e a := e.val.subtypeEquiv fun i ↦ by
    change (f i = a) ↔ (f (e.val i) = a)
    rw [show f (e.val i) = f i from congrFun e.property i]
  invFun es :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)),
      funext fun i ↦ (es (f i) ⟨i, rfl⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv es := by
    funext a
    ext i
    obtain ⟨i, hi⟩ := i
    change (es (f i) ⟨i, rfl⟩).val = (es a ⟨i, hi⟩).val
    cases hi
    rfl

private noncomputable def idOrbitEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ TypeClass (id : Fin n → Fin n) :=
  Equiv.ofBijective (fun e ↦ ⟨e, e, rfl⟩) ⟨fun e s eq ↦ Equiv.ext (congrFun (congrArg Subtype.val eq)),
    fun ⟨_, e, eq⟩ ↦ ⟨e, Subtype.ext eq.symm⟩⟩

theorem typeclass_multinomial_product {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (seed : Fin n → A) :
    Fintype.card (TypeClass seed) *
      (∏ a : A, (Fintype.card {i : Fin n // seed i = a}).factorial) = n.factorial := by
  classical
  let i : Fin n → Fin n := id
  let v : TypeClass (seed ∘ i) := ⟨seed, Equiv.refl _, rfl⟩
  let e : {p : Equiv.Perm (Fin n) // seed ∘ p = seed} ≃ TypeClass.Fibre seed v :=
    (idOrbitEquiv n).subtypeEquiv fun p ↦ by
      change (seed ∘ ⇑p = seed) ↔ (TypeClass.project i seed ((idOrbitEquiv n) p) = v)
      constructor
      · intro eq
        apply Subtype.ext
        exact eq
      · intro eq
        exact congrArg Subtype.val eq
  have fibres : Fintype.card (TypeClass.Fibre seed v) =
      ∏ a : A, (Fintype.card {i : Fin n // seed i = a}).factorial := by
    rw [← Fintype.card_congr e, Fintype.card_congr (preserveEquiv seed), Fintype.card_pi]
    simp only [Fintype.card_perm]
  have total : Fintype.card (TypeClass i) = n.factorial := by
    rw [← Fintype.card_congr (idOrbitEquiv n), Fintype.card_perm, Fintype.card_fin]
  rw [← fibres, ← total]
  exact (TypeClass.card_project_fibre seed v).symm

#print axioms typeclass_multinomial_product
end CsirmazAudit
