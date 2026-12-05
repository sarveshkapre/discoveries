import TypePacking

/-! Finite primal theorem from a joint type. It derives the dealer from the
cardinalities of the basis and unauthorized marginal type classes. -/
namespace CsirmazAudit

theorem typeclass_primal
    {A Basis Query Auth Unauth : Type}
    [Fintype A] [Fintype Basis] [Nonempty Basis] [Fintype Query]
    {B : Basis → Type} [∀ b, Fintype (B b)]
    {U : Query → Type} [∀ u, Fintype (U u)]
    {Av : Auth → Type} {Uv : Unauth → Type} [∀ u, DecidableEq (Uv u)]
    (f : (b : Basis) → A → B b)
    (g : (q : Query) → A → U q)
    (authorized : (a : Auth) → A → Av a)
    (unauthorized : (u : Unauth) → A → Uv u)
    (basis_le : ∀ a, ∃ (b : Basis) (pr : Av a → B b), f b = pr ∘ authorized a)
    (unauth_le : ∀ u, ∃ (q : Query) (pr : U q → Uv u), unauthorized u = pr ∘ g q)
    {n : ℕ} (seed : Fin n → A) (k : ℕ) (hk : 0 < k)
    (large : ∀ b,
      ((Fintype.card (Σ q, TypeClass (g q ∘ seed)) + 1) * (k - 1) + 1) *
        Fintype.card Basis ≤ Fintype.card (TypeClass (f b ∘ seed))) :
    ∃ (C : Finset (TypeClass seed)) (D : Fin k → Dealer ↥C),
      (∀ u s t v, (D s).mass (fun x : ↥C ↦ unauthorized u ∘ x.val.val) v =
        (D t).mass (fun x : ↥C ↦ unauthorized u ∘ x.val.val) v) ∧
      (∀ a, ∃ decode : (Fin n → Av a) → Fin k,
        ∀ s i, decode (authorized a ∘ ((D s).row i).val.val) = s) := by
  classical
  let need := (Fintype.card (Σ q, TypeClass (g q ∘ seed)) + 1) * (k - 1) + 1
  obtain ⟨C, sep, enough⟩ := typeclass_pack seed f (need * Fintype.card Basis) large
  have hC : need ≤ Fintype.card ↥C := by
    rw [Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_right enough Fintype.card_pos
  let view (q : Query) (x : ↥C) := TypeClass.project seed (g q) x.val
  let authView (a : Auth) (x : ↥C) := authorized a ∘ x.val.val
  let unauthView (u : Unauth) (x : ↥C) := unauthorized u ∘ x.val.val
  have inj (a : Auth) : Function.Injective (authView a) := by
    obtain ⟨b, map, eq⟩ := basis_le a
    intro x y observed
    apply Subtype.ext
    apply sep b x.property y.property
    apply Subtype.ext
    change f b ∘ x.val.val = f b ∘ y.val.val
    rw [eq]
    exact congrArg (map ∘ ·) observed
  have factor (u : Unauth) : ∃ (q : Query) (map : TypeClass (g q ∘ seed) → Fin n → Uv u),
      unauthView u = map ∘ view q := by
    obtain ⟨q, map, eq⟩ := unauth_le u
    refine ⟨q, fun row ↦ map ∘ row.val, ?_⟩
    funext x
    change unauthorized u ∘ x.val.val = map ∘ g q ∘ x.val.val
    rw [eq]
    rfl
  obtain ⟨D, priv, decode⟩ := from_packed_rows view authView unauthView inj factor k hk hC
  exact ⟨C, D, priv, decode⟩

#print axioms typeclass_primal
end CsirmazAudit
