import BasisPacking
import DealerViews
import FinitePrimal
import Mathlib.Tactic

/-! From basis-projection fibre bounds to an explicit finite perfect dealer.
All coalitions are represented by a finite query type; the user supplies a
decoder to pass from each smaller unauthorized view to its ambient private view. -/
namespace CsirmazAudit

/-- Basis views can have distinct alphabets. The packed set separates all of them. -/
theorem pack_dependent_views
    {Row Basis : Type} [Fintype Row] [Fintype Basis] [Nonempty Basis]
    {BView : Basis → Type} [∀ b, Fintype (BView b)]
    (basisView : (b : Basis) → Row → BView b) (L : ℕ)
    (fibres : ∀ b x, Nat.card {y : Row // basisView b y = basisView b x} ≤ L) :
    ∃ C : Finset Row, (∀ b, Set.InjOn (basisView b) ↑C) ∧
      Fintype.card Row ≤ C.card * (Fintype.card Basis * L) := by
  classical
  let proj (b : Basis) (x : Row) : Σ b, BView b := ⟨b, basisView b x⟩
  have iff_eq (b : Basis) (x y : Row) : proj b x = proj b y ↔ basisView b x = basisView b y := by
    change (Sigma.mk b (basisView b x) = Sigma.mk b (basisView b y)) ↔ _
    exact sigma_mk_injective.eq_iff
  have bounds (b : Basis) (x : Row) : (Finset.univ.filter (fun y => proj b y = proj b x)).card ≤ L := by
    let source := Finset.univ.filter (fun y => proj b y = proj b x)
    let e : ↥source ≃ {y : Row // basisView b y = basisView b x} :=
      Equiv.subtypeEquivRight (fun y ↦ by
        simp only [source, Finset.mem_filter, Finset.mem_univ, true_and, iff_eq])
    have count := Nat.card_congr e
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at count
    exact count.le.trans (fibres b x)
  obtain ⟨C, separate, size⟩ := pack_bases proj L bounds
  exact ⟨C, fun b _ hx _ hy h ↦ separate b hx hy ((iff_eq _ _ _).mpr h), size⟩

/-- A supply of rows with small basis fibres yields perfect schemes for any
authorized view which contains a basis and any forbidden view covered by the
maximal unauthorized views. The hypothesis on `large` is entirely about
cardinalities. -/
theorem from_packed_rows
    {Row Query Auth Unauth : Type} [Fintype Row] [Fintype Query]
    {View : Query → Type} [∀ q, Fintype (View q)] [∀ q, DecidableEq (View q)]
    {AuthorizedView : Auth → Type}
    {UnauthorizedView : Unauth → Type} [∀ u, DecidableEq (UnauthorizedView u)]
    (obs : (q : Query) → Row → View q)
    (authorizedObs : (a : Auth) → Row → AuthorizedView a)
    (unauthorizedObs : (u : Unauth) → Row → UnauthorizedView u)
    (authInj : ∀ a, Function.Injective (authorizedObs a))
    (projection : ∀ u, ∃ (q : Query) (f : View q → UnauthorizedView u), unauthorizedObs u = f ∘ obs q)
    (k : ℕ) (hk : 0 < k)
    (large : (Fintype.card (Σ q, View q) + 1) * (k - 1) + 1 ≤ Fintype.card Row) :
    ∃ D : Fin k → Dealer Row,
      (∀ u s t v, (D s).mass (unauthorizedObs u) v = (D t).mass (unauthorizedObs u) v) ∧
      (∀ a, ∃ decode : AuthorizedView a → Fin k,
        ∀ s i, decode (authorizedObs a ((D s).row i)) = s) := by
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨D, separates, private_max⟩ := finite_primal obs k hk large
  refine ⟨D, ?_, fun a ↦ Dealer.recover D (authorizedObs a) (authInj a) separates⟩
  intro u s t
  obtain ⟨q, f, eq⟩ := projection u
  rw [eq]
  exact Dealer.privacy_pushforward (D s) (D t) (obs q) f (private_max s t q)

#print axioms pack_dependent_views
#print axioms from_packed_rows
end CsirmazAudit
