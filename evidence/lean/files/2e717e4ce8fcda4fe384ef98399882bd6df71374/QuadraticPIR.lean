import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace QuadraticPIR

section Counting

variable {F ι Q₁ Q₂ : Type*} [Fintype F] [Nontrivial F] [Fintype ι]

private theorem coordinates_le_of_recovery {a b : ℕ}
    (encode : (ι → F) → (Fin a → F) × (Fin b → F))
    (decode : ι → (Fin a → F) × (Fin b → F) → F)
    (correct : ∀ x i, decode i (encode x) = x i) :
    Fintype.card ι ≤ a + b := by
  classical
  have inj : Function.Injective encode := by
    intro x y same
    funext i
    rw [← correct x i, ← correct y i, same]
  have size := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ← pow_add] at size
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card_iff_nontrivial.mpr
    (inferInstance : Nontrivial F))).mp size

/-- Fix one supported query and store its reply. For the other server,
store a common representation that evaluates all of its replies. -/
theorem fixed_query_bound {a b k : ℕ} {Coin : ι → Type*}
    (q₁ : ∀ i, Coin i → Q₁) (q₂ : ∀ i, Coin i → Q₂)
    (ans₁ : Q₁ → (ι → F) → Fin a → F)
    (encode₂ : (ι → F) → Fin k → F)
    (eval₂ : Q₂ → (Fin k → F) → Fin b → F)
    (dec : ∀ i, Coin i → (Fin a → F) → (Fin b → F) → F)
    (q : Q₁) (support : ∀ i, ∃ r, q₁ i r = q)
    (perfect : ∀ x i (r : Coin i),
      dec i r (ans₁ (q₁ i r) x) (eval₂ (q₂ i r) (encode₂ x)) = x i) :
    Fintype.card ι ≤ a + k := by
  classical
  choose coins equal using support
  apply coordinates_le_of_recovery (fun x => (ans₁ q x, encode₂ x))
    (fun i v => dec i (coins i) v.1 (eval₂ (q₂ i (coins i)) v.2))
  intro x i
  simpa only [equal i] using perfect x i (coins i)

end Counting

section Interpolation

variable {R : Type*} [CommRing R]

/-- The two query multipliers 1 and t are units in every characteristic. -/
theorem multiplier_inverse (t : R) (relation : t ^ 2 = t + 1) :
    t * (t - 1) = 1 := by
  linear_combination relation

/-- Hermite evaluation at zero over any commutative ring with the displayed
quadratic relation. No inverses of integer constants are used. -/
theorem cubic_at_zero (t a b c d : R) (relation : t ^ 2 = t + 1) :
    let f := fun z : R => a + b*z + c*z^2 + d*z^3
    let f' := fun z : R => b + 2*c*z + 3*d*z^2
    (-7*t-4)*f 1 + (-3*t-2)*f' 1 +
      (7*t+5)*f t + (-2*t-1)*f' t = a := by
  dsimp only
  linear_combination (7*b + (7*t+8)*c + (7*t^2+6*t+10)*d) * relation

end Interpolation

#print axioms fixed_query_bound
#print axioms multiplier_inverse
#print axioms cubic_at_zero

end QuadraticPIR
