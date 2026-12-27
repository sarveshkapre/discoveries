import Growth.Restart
import Growth.Total

/-!
# Rooted matches from fixed-address laws

The two model inputs concern fixed birth addresses and an independent
colouring. The comparison is then uniform in the depth and budgets.
The mean of total size is charged at the original frontier exponent.
-/

open MeasureTheory Real Filter
noncomputable section
namespace PA.Frontier
open Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} [NeZero k] {f : BirthRate} {q : ℕ}

/-- The homogeneous alternative is the product of two equal thinned
moments. For affine attachment the product is taken after conditioning. -/
def ColourLaw (μ : Measure Ω) (a : ℝ) (q : ℕ) (X : Ω → ℝ) (Z : Ω → Choice k) : Prop :=
  (∃ x, 0 ≤ x ∧ x ≤ moment μ X q ∧ (∫ ω, (Z ω).cross q ∂μ) = x ^ 2) ∨
    MixedLaw μ a q X Z

def colourFactor (a : ℝ) (k : ℕ) := max 1 (Thinning.second a ^ k)

omit [NeZero k] in
theorem ColourLaw.le {X : Ω → ℝ} {Z : Ω → Choice k} {a : ℝ}
    (law : ColourLaw μ a q X Z) (ha : 0 < a) :
    (∫ ω, (Z ω).cross q ∂μ) ≤ colourFactor a k * moment μ X q ^ 2 := by
  rcases law with ⟨x, hx, le, eq⟩ | h
  · rw [eq]
    exact (pow_le_pow_left₀ hx le 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  · exact (h.cross_le ha).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Normalized quantities at depth h+1 are made of disjoint child tuples.
The fixed-address terms charge the selected powers, plus a unit allowance
for the old root. No bound on the previous depth is part of this data. -/
structure Branch (μ : Measure Ω) (f : BirthRate) (q : ℕ) (s : ℝ)
    (X : ℕ → Budget k → Ω → ℝ) where
  choice : ℕ → Budget k → Ω → Choice k
  realize : ∀ h t, ∀ᵐ ω ∂μ, X (h+1) t ω = ∑ i, (choice h t ω).weight i
  powers : ∀ h t, Integrable (fun ω => (choice h t ω).powers (2*q)) μ
  cross : ∀ h t, Integrable (fun ω => (choice h t ω).cross q) μ
  children : ∀ h t, Search μ (X h) (2*q) (fun m (z : Fin k → Fin m) => f.weight s z) 1
    (fun ω => (choice h t ω).powers (2*q))
  colour : ∀ h t, ColourLaw μ f.a q (X (h+1) t) (choice h t)

variable [IsProbabilityMeasure μ]

/-- The recursive estimate follows by summing the fixed-address costs. -/
def Branch.generation {X : ℕ → Budget k → Ω → ℝ} {s : ℝ} (data : Branch μ f q s X)
    (hs : f.b < s) (small : exp 1 * f.price s ^ k ≤ 1/4) :
    Generation μ k q (colourFactor f.a k) X where
  choice := data.choice
  realize := data.realize
  powers := data.powers
  cross := data.cross
  rate := f.price s ^ k
  small := small
  thin h t := (data.colour h t).le f.first
  discount h _ hB prev t := (data.children h t).children hs (data.powers h t)
    (Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun i _ => pow_nonneg ((data.choice h t ω).nonneg i) _)
    (zero_le_one.trans hB) prev

/-- The score and its finite-time mean under the planted law. -/
structure Planted (μ : Measure Ω) {α : ℝ} (T : Mean k α) (W : ℕ → Budget k → Ω → ℝ) : Prop where
  nonneg : ∀ h t, ∀ᵐ ω ∂μ, 0 ≤ W h t ω
  finite : ∀ h t (n : ℕ), Integrable (fun ω => W h t ω ^ n) μ
  mean : ∀ h t, (∫ ω, W h t ω ∂μ) = T.value h t
  start : ∀ t, ∀ᵐ ω ∂μ, W 0 t ω = 1

/-- The exponent parameter paid by one coordinate at order p. -/
def tilt (γ : ℝ) (p k : ℕ) : ℝ := (p:ℝ)*γ/k

variable {F T : Mean k f.alpha} {W : ℕ → Budget k → Ω → ℝ}

/-- A single budget works at all depths and all remaining times. -/
theorem Planted.uniform {r : ℕ} (model : Planted μ T W) (layers : Mean.Layers F T)
    (data : Branch μ f (r+1) (tilt F.gamma (2*(r+1)) k) (normalized T W))
    (hs : f.b < tilt F.gamma (2*(r+1)) k)
    (small : exp 1 * f.price (tilt F.gamma (2*(r+1)) k) ^ k ≤ 1/4) :
    ∃ B : ℝ, 0 < B ∧ ∀ h t, moment μ
      (fun ω => W h t ω / exp (F.gamma * average t)) (2*(r+1)) ≤ B := by
  let C := colourFactor f.a k
  let B := max (4 * exp 1) ((4 * (Colour.cost k (r+1) * C))^(2*(r+1)))
  have hc : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨B, lt_of_lt_of_le (by positivity : 0 < 4 * exp 1) (le_max_left _ _), ?_⟩
  intro h t
  have le := moment_le T hc W model.nonneg model.finite model.mean model.start
    (data.generation hs small) h t
  rw [layers.same_rate, exp_nat_mul] at le
  simp only [moment, div_pow, integral_div]
  exact (div_le_iff₀ (by positivity)).mpr le

end PA.Frontier
