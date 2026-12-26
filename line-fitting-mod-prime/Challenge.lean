module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace LineFitting

/-- Number of points in {(0,1), (2,2)} hit by a signed integer line. -/
def integerHits (a b : ℤ) : ℕ :=
  (if b = 1 then 1 else 0) + (if 2 * a + b = 2 then 1 else 0)

/-- Number of hits after reduction modulo p. -/
def modularHits (p a b : ℤ) : ℕ :=
  (if b ≡ 1 [ZMOD p] then 1 else 0) +
    (if 2 * a + b ≡ 2 [ZMOD p] then 1 else 0)

/-- The weighted agreement of a line with a finite family. -/
noncomputable def score {ι K W : Type*} [Field K] [AddCommMonoid W]
    (s : Finset ι) (x y : ι → ℤ) (w : ι → W) (a b : K) : W := by
  classical
  exact ∑ i ∈ s, if (y i : K) = a * (x i : K) + b then w i else 0

/-- Unnormalized agreement. For randomized outputs w x y is the probability
of output y at x, extended by zero outside the grid. -/
def hits (s : Finset ℕ) (w : ℕ → ℕ → ℚ) (line : ℕ → ℕ) : ℚ :=
  ∑ x ∈ s, w x (line x)

/-- The two-point example separates signed integer fitting from fitting modulo any odd modulus at least three. -/
theorem two_point_gap (p : ℤ) (hp : Odd p) (_ : 3 ≤ p) :
    (∀ a b, integerHits a b ≤ 1) ∧ integerHits 0 1 = 1 ∧
    ∃ a b, modularHits p a b = 2 := by
  sorry

/-- Above the squared grid bound, prime fields and the rationals agree on existence of an affine fit. -/
theorem affine_fit_iff {ι : Type*} {n : ℤ} (hn : 1 ≤ n) (p : ℕ) [Fact p.Prime]
    (hp : n^2 < (p : ℤ)) (x y : ι → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ n) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n) :
    (∃ a b : ℚ, ∀ i, (y i : ℚ) = a * (x i : ℚ) + b) ↔
    (∃ a b : ZMod p, ∀ i, (y i : ZMod p) = a * (x i : ZMod p) + b) := by
  sorry

/-- The same comparison holds for every threshold on nonnegative weighted agreement. -/
theorem weighted_agreement_iff {ι W : Type*}
    [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]
    {n : ℤ} (hn : 1 ≤ n) (p : ℕ) [Fact p.Prime] (hp : n^2 < (p : ℤ))
    (s : Finset ι) (x y : ι → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ n)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n) (w : ι → W) (hw : ∀ i, 0 ≤ w i) (t : W) :
    (∃ a b : ℚ, t ≤ score s x y w a b) ↔
    (∃ c d : ZMod p, t ≤ score s x y w c d) := by
  sorry

/-- A constant line gives the stated universal normalized loss bound on every nonempty subgrid. -/
theorem normalized_gap_le (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty)
    (hgrid : s ⊆ Finset.range (n+1)) (w : ℕ → ℕ → ℚ)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) (line : ℕ → ℕ) :
    ∃ c, (hits s w line - hits s w (fun _ => c)) / s.card ≤ 1 - 1 / (n+1 : ℚ) := by
  sorry

/-- The decreasing example attains that gap for nonnegative integer coefficients. -/
theorem decreasing_attains (n p : ℕ) (hp : n < p) :
    let s := Finset.range (n+1)
    let w := fun x y : ℕ => if x+y = n then (1 : ℚ) else 0
    (∀ a b : ℕ, hits s w (fun x => a*x+b) ≤ 1) ∧
    hits s w (fun _ => n) = 1 ∧
    hits s w (fun x => ((p-1)*x+n) % p) = n+1 := by
  sorry

end LineFitting
