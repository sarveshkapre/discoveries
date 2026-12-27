import Growth.Variational
import Growth.Absorption
import Growth.Split
import Growth.Thinning

/-!
# From one generation to a uniform frontier estimate

A finite instance records a matching chosen before colouring. The number
of children and the number of tuples may depend on the outcome. The
moment theorem takes the remaining branching-process inputs explicitly:
a one-generation discount estimate and a conditional thinning identity.
No independence between different potential matchings is needed.
-/

noncomputable section
open MeasureTheory Real Function
open scoped NNReal

namespace PA.Frontier
open Moment

/-- One optimal collection, in units of the exponential bound for its
initial budgets. Each tuple uses one distinct child in every host.
`product` is the product of the two optimal scores after colouring. -/
structure Choice (k : ℕ) where
  children : ℕ
  count : ℕ
  used : Fin count → Finset (Fin children)
  size : ∀ i, (used i).card = k
  disjoint : Pairwise (Disjoint on used)
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  product : (Fin children → Fin 3) → ℝ
  keep : ∀ σ, Colour.score used weight 0 σ * Colour.score used weight 1 σ ≤ product σ

namespace Choice
variable {k : ℕ} (z : Choice k)

/-- Sum of powers in the chosen matching. -/
def powers (p : ℕ) : ℝ := ∑ i, z.weight i ^ p

/-- Conditional moment of the product, averaged over the colours. -/
def cross (q : ℕ) : ℝ := Colour.avg (fun σ => z.product σ ^ q)

end Choice

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ}

/-- The two identities supplied by independent Poisson thinning
conditional on the root intensities. `ψ` is the conditional qth moment
of the unrestricted optimum. -/
def MixedLaw (μ : Measure Ω) (a : ℝ) (q : ℕ) (X : Ω → ℝ) (Z : Ω → Choice k) : Prop :=
  ∃ ψ : (Fin k → ℝ) → ℝ, (∀ g, 0 ≤ ψ g) ∧ Monotone ψ ∧ Measurable ψ ∧
    Integrable ψ (Thinning.law a k) ∧
    (∫ g, ψ g ∂Thinning.law a k) = moment μ X q ∧
    (∫ ω, (Z ω).cross q ∂μ) = ∫ g, ψ (Thinning.third g)^2 ∂Thinning.law a k

omit [IsProbabilityMeasure μ] in
theorem MixedLaw.cross_le {a : ℝ} {q : ℕ} {X : Ω → ℝ} {Z : Ω → Choice k}
    (h : MixedLaw μ a q X Z) (ha : 0 < a) :
    (∫ ω, (Z ω).cross q ∂μ) ≤ Thinning.second a ^ k * moment μ X q ^ 2 := by
  obtain ⟨ψ, pos, mono, meas, fin, mean, prod⟩ := h
  rw [prod, ← mean]
  exact (Thinning.square_integral ha pos mono meas fin).2

omit [IsProbabilityMeasure μ] in
theorem one_step {q : ℕ} (hq : 0 < q) {X : Ω → ℝ} {Z : Ω → Choice k} {B C : ℝ}
    (hw : ∀ᵐ ω ∂μ, X ω = ∑ i, (Z ω).weight i)
    (integrable : Integrable (fun ω => X ω ^ (2*q)) μ)
    (powers : Integrable (fun ω => (Z ω).powers (2*q)) μ)
    (cross : Integrable (fun ω => (Z ω).cross q) μ)
    (discount : exp 1 * (∫ ω, (Z ω).powers (2*q) ∂μ) ≤ B/2)
    (thin : (∫ ω, (Z ω).cross q ∂μ) ≤ C * moment μ X q ^ 2) :
    moment μ X (2*q) ≤ B/2 + Colour.cost k q * C * moment μ X q ^ 2 := by
  have bound : (∫ ω, X ω ^ (2*q) ∂μ) ≤
      ∫ ω, exp 1 * (Z ω).powers (2*q) + Colour.cost k q * (Z ω).cross q ∂μ := by
    apply integral_mono_ae integrable ((powers.const_mul _).add (cross.const_mul _))
    filter_upwards [hw] with ω h
    change X ω ^ (2*q) ≤ _
    rw [h]
    exact Colour.split hq (Z ω).size (Z ω).disjoint (Z ω).nonneg (Z ω).keep
  rw [integral_add (powers.const_mul _) (cross.const_mul _),
    integral_const_mul, integral_const_mul] at bound
  rw [mul_assoc]
  exact bound.trans (add_le_add discount
    (mul_le_mul_of_nonneg_left thin (Colour.cost_pos _ _).le))

variable [NeZero k] {α : ℝ} (F : Mean k α)

/-- Normalize each frontier by the exponential rate at its average time. -/
def normalized (W : ℕ → Budget k → Ω → ℝ) (h : ℕ) (t : Budget k) (ω : Ω) : ℝ :=
  W h t ω / exp (F.gamma * average t)

omit [IsProbabilityMeasure μ] in
theorem normalized_mean (W : ℕ → Budget k → Ω → ℝ)
    (mean : ∀ h t, (∫ ω, W h t ω ∂μ) = F.value h t) (h : ℕ) (t : Budget k) :
    (∫ ω, normalized F W h t ω ∂μ) ≤ 1 := by
  simp only [normalized, integral_div, mean]
  exact (div_le_one (exp_pos _)).mpr (F.le_exp_average h t)

/-- One-depth law in normalized units. For the affine law the last field
follows from `MixedLaw.cross_le`. For independent red and blue processes
one can use `C = 1`. The unit in `discount` allows an always-available
root in a total-size match, represented as one extra tuple. -/
structure Generation (μ : Measure Ω) (k q : ℕ) [NeZero k] (C : ℝ)
    (X : ℕ → Budget k → Ω → ℝ) where
  choice : ℕ → Budget k → Ω → Choice k
  realize : ∀ h t, ∀ᵐ ω ∂μ, X (h+1) t ω = ∑ i, (choice h t ω).weight i
  powers : ∀ h t, Integrable (fun ω => (choice h t ω).powers (2*q)) μ
  cross : ∀ h t, Integrable (fun ω => (choice h t ω).cross q) μ
  rate : ℝ
  small : exp 1 * rate ≤ 1/4
  discount : ∀ h (B : ℝ), 1 ≤ B → (∀ t, moment μ (X h t) (2*q) ≤ B) →
    ∀ t, (∫ ω, (choice h t ω).powers (2*q) ∂μ) ≤ 1 + rate * B
  thin : ∀ h t, (∫ ω, (choice h t ω).cross q ∂μ) ≤ C * moment μ (X (h+1) t) q ^ 2

/-- High moment for the unnormalized frontier. The constant is independent
of depth and all budgets. In particular there is no hidden finite cutoff. -/
theorem moment_le {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (W : ℕ → Budget k → Ω → ℝ)
    (pos : ∀ h t, ∀ᵐ ω ∂μ, 0 ≤ W h t ω)
    (finite : ∀ h t (n : ℕ), Integrable (fun ω => W h t ω ^ n) μ)
    (mean : ∀ h t, (∫ ω, W h t ω ∂μ) = F.value h t)
    (start : ∀ t, ∀ᵐ ω ∂μ, W 0 t ω = 1)
    (law : Generation μ k (r+1) C (normalized F W))
    (h : ℕ) (t : Budget k) :
    moment μ (W h t) (2*(r+1)) ≤
      max (4 * exp 1) ((4 * (Colour.cost k (r+1) * C))^(2*(r+1))) *
        exp ((2*(r+1) : ℕ) * (F.gamma * average t)) := by
  let X := normalized F W
  have nonneg : ∀ d u, ∀ᵐ ω ∂μ, 0 ≤ X d u ω := by
    intro d u
    filter_upwards [pos d u] with ω hω
    exact div_nonneg hω (exp_pos _).le
  have fin : ∀ d u (n : ℕ), Integrable (fun ω => X d u ω ^ n) μ := by
    intro d u n
    simp only [X, normalized, div_pow]
    exact (finite d u n).div_const _
  have init : ∀ u, moment μ (X 0 u) (2*(r+1)) ≤ 1 := by
    intro u
    have ha : 0 ≤ average u := by unfold average; positivity
    have hg : 1 ≤ exp (F.gamma * average u) :=
      one_le_exp_iff.mpr (mul_nonneg F.gamma_pos.le ha)
    have one : (∫ _ω : Ω, (1:ℝ) ∂μ) = 1 := by simp
    refine le_trans ?_ one.le
    apply integral_mono_ae (fin 0 u _) (integrable_const 1)
    filter_upwards [start u] with ω hω
    change (W 0 u ω / exp (F.gamma * average u)) ^ (2*(r+1)) ≤ (1:ℝ)
    rw [hω]
    exact pow_le_one₀ (by positivity) ((div_le_one (exp_pos _)).mpr hg)
  have base : 1 ≤ 4 * exp 1 := by linarith [Real.add_one_le_exp 1]
  have step : ∀ d (B : ℝ), 4 * exp 1 ≤ B → (∀ u, moment μ (X d u) (2*(r+1)) ≤ B) →
      ∀ u, moment μ (X (d+1) u) (2*(r+1)) ≤ B/2 +
        Colour.cost k (r+1) * C * moment μ (X (d+1) u) (r+1) ^ 2 := by
    intro d B hB prev u
    have large := base.trans hB
    have power := mul_le_mul_of_nonneg_left (law.discount d B large prev u) (exp_pos 1).le
    have small := mul_le_mul_of_nonneg_right law.small (zero_le_one.trans large)
    have discounted : exp 1 * (∫ ω, (law.choice d u ω).powers (2*(r+1)) ∂μ) ≤ B/2 := by
      linarith only [hB, power, small]
    exact one_step (by omega : 0 < r+1) (law.realize d u) (fin _ _ _)
      (law.powers d u) (law.cross d u) discounted (law.thin d u)
  have bound := uniform_bound base (mul_nonneg (Colour.cost_pos _ _).le hC) r X nonneg fin
    (normalized_mean F W mean) init step h t
  simp only [moment, X, normalized, div_pow, integral_div] at bound
  rw [exp_nat_mul]
  exact (div_le_iff₀ (by positivity)).mp bound

end PA.Frontier
