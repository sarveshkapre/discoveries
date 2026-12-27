import Growth.Address
import Growth.FrontierMoment

/-!
# Paying for a search by first fixing each candidate

The fresh-start identity is required only at a fixed address. It would
be wrong to assume it at an optimally chosen address. Two applications
give the discount in the child recursion and the cost of optimizing
over arbitrary starting points.
-/

open Filter MeasureTheory Real Finset
noncomputable section

namespace PA.Frontier
open Moment

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At a deterministic address, `term` is the normalized pth power
of the candidate's score. The payment is the exponential discount
raised to p, set to zero when the address is unavailable. The index of
the fresh experiment can depend on its remaining budgets. -/
structure Restart (μ : Measure Ω) (X : I → Ω → ℝ) (p : ℕ) (price : ℝ) where
  term : Ω → ℝ
  pay : Ω → ℝ
  index : Ω → I
  positive : ∀ᵐ ω ∂μ, 0 ≤ term ω
  finite : Integrable term μ
  pay_nonneg : ∀ᵐ ω ∂μ, 0 ≤ pay ω
  pay_finite : Integrable pay μ
  transform : (∫ ω, pay ω ∂μ) ≤ price
  integrable : Integrable (fun ω => pay ω * moment μ (X (index ω)) p) μ
  fresh : (∫ ω, term ω ∂μ) = ∫ ω, pay ω * moment μ (X (index ω)) p ∂μ

variable {X : I → Ω → ℝ} {p : ℕ} {B : ℝ}

theorem Restart.le {price : ℝ} (z : Restart μ X p price)
    (hB : 0 ≤ B) (budget : ∀ i, moment μ (X i) p ≤ B) :
    (∫ ω, z.term ω ∂μ) ≤ price * B := by
  rw [z.fresh]
  have rel := integral_mono_ae z.integrable (z.pay_finite.mul_const B)
    (z.pay_nonneg.mono fun ω h => mul_le_mul_of_nonneg_left (budget (z.index ω)) h)
  rw [integral_mul_const] at rel
  exact rel.trans (mul_le_mul_of_nonneg_right z.transform hB)

/-- A finite list of fresh starts at each cutoff m. Every sample's
chosen powers are eventually covered by these lists, with an optional
deterministic toll. The required cutoff need not be uniform. -/
structure Search (μ : Measure Ω) (X : I → Ω → ℝ) (p : ℕ)
    {J : ℕ → Type*} [∀ m, Fintype (J m)] (price : ∀ m, J m → ℝ)
    (toll : ℝ) (Y : Ω → ℝ) where
  start : ∀ m j, Restart μ X p (price m j)
  cover : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, Y ω ≤ toll + ∑ j, (start m j).term ω

/-- No independence between the candidates enters this union bound. -/
theorem Search.le [IsProbabilityMeasure μ] {J : ℕ → Type*} [∀ m, Fintype (J m)]
    {price : ∀ m, J m → ℝ} {toll R : ℝ} {Y : Ω → ℝ}
    (S : Search μ X p price toll Y) (ht : 0 ≤ toll)
    (iy : Integrable Y μ) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hB : 0 ≤ B) (budget : ∀ i, moment μ (X i) p ≤ B)
    (cost : ∀ m, ∑ j, price m j ≤ R) :
    (∫ ω, Y ω ∂μ) ≤ toll + R * B := by
  have iz (m : ℕ) : Integrable (fun ω => ∑ j, (S.start m j).term ω) μ :=
    integrable_finsetSum _ fun j _ => (S.start m j).finite
  refine integral_le_of_covered iy (fun m => (integrable_const toll).add (iz m)) hy
    ?_ S.cover ?_
  · intro m
    have pos : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (S.start m j).term ω :=
      ae_all_iff.mpr fun j => (S.start m j).positive
    filter_upwards [pos] with ω hw
    exact add_nonneg ht (sum_nonneg fun j _ => hw j)
  · intro m
    change (∫ ω, toll + ∑ j, (S.start m j).term ω ∂μ) ≤ _
    rw [integral_add (integrable_const _) (iz m), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun j _ => (S.start m j).finite]
    apply add_le_add_right
    refine (sum_le_sum (fun j _ => (S.start m j).le hB budget)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cost m) hB

/-- Specialization to child ranks, with unit cost for the old root. -/
theorem Search.children [IsProbabilityMeasure μ] {f : BirthRate} {s : ℝ} {k : ℕ}
    {Y : Ω → ℝ} (S : Search μ X p (fun m (z : Fin k → Fin m) => f.weight s z) 1 Y)
    (hs : f.b < s) (iy : Integrable Y μ) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hB : 0 ≤ B) (budget : ∀ i, moment μ (X i) p ≤ B) :
    (∫ ω, Y ω ∂μ) ≤ 1 + f.price s ^ k * B :=
  S.le zero_le_one iy hy hB budget fun m => f.weights_le hs m k

/-- Specialization to all starting tuples with first depth d. -/
theorem Search.roots [IsProbabilityMeasure μ] {f : BirthRate} {s : ℝ} {k d : ℕ}
    {Y : Ω → ℝ}
    (S : Search μ X p (fun m (z : BirthRate.Roots k m d) => f.rootsWeight s z) 0 Y)
    (hs : f.b < s) (small : f.price s < 1)
    (iy : Integrable Y μ) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hB : 0 ≤ B) (budget : ∀ i, moment μ (X i) p ≤ B) :
    (∫ ω, Y ω ∂μ) ≤ (2 * (1 - f.price s)⁻¹)^k * 2 * B * f.price s ^ d := by
  refine le_trans (S.le le_rfl iy hy hB budget (fun m => f.roots_le hs small k m d)) ?_
  exact le_of_eq (by ring)

end PA.Frontier
