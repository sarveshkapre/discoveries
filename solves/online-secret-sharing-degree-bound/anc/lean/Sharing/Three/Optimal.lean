import Sharing.Three.Policy
import Sharing.Middle.Limit
import Sharing.Middle.FourPrice

/-! # The middle price, including an exact whole-symbol threshold
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

open Module OnlineLinear

/-- Matching linear bounds. Even a dealer told the four-person pattern
with n−4 isolates has to pay the price on the right. -/
theorem optimal (n : ℕ) [NeZero n] (hn : 4 ≤ n)
    (F : Type) [Field F] [Fintype F] (q : n ≤ Fintype.card F) (odd : (2:F) ≠ 0) :
    (∃ D : Scheme F n (Key F (n-4) × Seed F n (n-4)) (Fin (2*(2*n-5)-1) → F)
        (Key F (n-4)), finrank F (Key F (n-4)) = 2*n-5 ∧
        ∀ T, Shape T → D.Works T (2*(2*n-5)-1)) ∧
    (∀ {U V K : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
        [AddCommGroup K] [Module F K] [FiniteDimensional F V] [FiniteDimensional F K]
        (D : Scheme F n U V K) (b p : ℕ),
        Middle.Works D b → b+p ≤ 2*finrank F K → (2*n-5)*p ≤ finrank F K) := by
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card F by rwa [Fintype.card_fin])
  exact ⟨⟨scheme z,dimension F hn,correct hn z.injective odd⟩,
    fun D _ _ work cap ↦ Middle.linear_limit hn work cap⟩

/-- The least key length that permits a saving of a whole symbol.
The converse allows every finite alphabet and nonlinear sharing. -/
theorem threshold (n : ℕ) [NeZero n] (hn : 4 ≤ n)
    (F : Type) [Field F] [Fintype F] (q : n ≤ Fintype.card F) (odd : (2:F) ≠ 0) :
    SymbolBound (n:=n) Shape 2 (Fintype.card F) (2*n-5) 1 ∧
    ∀ K q : ℕ, 0 < K → 2 ≤ q → SymbolBound (n:=n) Shape 2 q K 1 → 2*n-5 ≤ K := by
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card F by rwa [Fintype.card_fin])
  refine ⟨symbols hn z.injective odd,?_⟩
  intro K q hk hq claim
  rcases hn.eq_or_lt with eq|gt
  case inr => exact OnlineSharing.length_needed gt hk hq claim
  subst n
  obtain ⟨D,size,uniform,all⟩ := claim
  exact Four.needed hk hq ⟨D,size,uniform,fun T h ↦ all T (Middle.pattern_shape h)⟩

end
end Three
