import Growth.RankRoot
import Growth.Waiting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# What an initial wait costs

For n children the relevant clocks have rates f(0), ..., f(n-1).
On the event that the first wait exceeds R every later birth is also
delayed. The same factor exp(-(a+s)R) therefore applies to every rank.
Here a is the first rate and s is the discount.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace PA.BirthRate
variable (f : BirthRate) {s R : ℝ}

/-- The discounted mass beyond a fixed waiting time. -/
theorem wait_integral {a : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hR : 0 ≤ R) :
    (∫ x in Set.Ioi R, exp (-(s*x)) ∂expMeasure a) =
      exp (-((a+s)*R)) * (a/(a+s)) := by
  have hm : Measurable (gammaPDF 1 a) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [expMeasure, gammaMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  have step (x : ℝ) (hx : x ∈ Set.Ioi R) :
      (gammaPDF 1 a x).toReal • exp (-(s*x)) = a * exp ((-(a+s))*x) := by
    have eq := exponentialPDF_of_nonneg (r := a) (hR.trans (le_of_lt hx))
    change gammaPDF 1 a x = _ at eq
    rw [eq, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc, ← exp_add]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => a * exp ((-(a+s))*x)) step,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a+s) < 0), neg_mul]
  field_simp

/-- Probability of a slow first child. -/
theorem wait_prob {a : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (expMeasure a).real (Set.Ioi R) = exp (-(a*R)) := by
  simpa [ha.ne'] using wait_integral ha le_rfl hR

def ticks (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => expMeasure (f.rate i))

/-- Discount for a child of rank n+1 from a fresh vertex. -/
def fresh (s : ℝ) (n : ℕ) : ℝ :=
  ∫ x, ∏ i, exp (-(s*x i)) ∂f.ticks (n+1)

/-- The same weighted integral, retaining only slow first births. -/
def delayed (s R : ℝ) (n : ℕ) : ℝ :=
  ∫ x, ∏ i : Fin (n+1), (if i = 0 then
    (Set.Ioi R).indicator (fun y => exp (-(s*y))) (x i) else exp (-(s*x i))) ∂f.ticks (n+1)

theorem birth_eq_prod (s : ℝ) (n : ℕ) :
    f.birth s n = ∏ i : Fin n, f.rate i / (f.rate i + s) := by
  induction n with
  | zero => simp [birth]
  | succ n ih => rw [birth, ih, Fin.prod_univ_castSucc]; rfl

theorem fresh_eq (hs : 0 ≤ s) (n : ℕ) : f.fresh s n = f.birth s (n+1) := by
  have inst : ∀ i : Fin (n+1), IsProbabilityMeasure (expMeasure (f.rate i)) :=
    fun i => isProbabilityMeasure_expMeasure (f.rate_pos i)
  rw [fresh, ticks, integral_fintype_prod_eq_prod (fun _ x => exp (-(s*x))), f.birth_eq_prod]
  exact prod_congr rfl fun i _ => by
    simpa using Clock.exp_integral (f.rate_pos i) (add_pos_of_pos_of_nonneg (f.rate_pos i) hs) 0

theorem delayed_eq (hs : 0 ≤ s) (hR : 0 ≤ R) (n : ℕ) :
    f.delayed s R n = exp (-((f.a+s)*R)) * f.birth s (n+1) := by
  have inst : ∀ i : Fin (n+1), IsProbabilityMeasure (expMeasure (f.rate i)) :=
    fun i => isProbabilityMeasure_expMeasure (f.rate_pos i)
  let g := fun i : Fin (n+1) => fun y => if i = 0 then
    (Set.Ioi R).indicator (fun x => exp (-(s*x))) y else exp (-(s*y))
  rw [delayed, ticks, integral_fintype_prod_eq_prod g, f.birth_eq_prod,
      Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  apply congrArg₂ (· * ·)
  · simp only [g, if_true, Fin.val_zero, rate, Nat.cast_zero, mul_zero, add_zero]
    rw [integral_indicator measurableSet_Ioi]
    exact wait_integral f.first hs hR
  · apply prod_congr rfl
    intro i _
    simp only [g, Fin.succ_ne_zero, if_false]
    simpa using Clock.exp_integral (f.rate_pos i.succ)
      (add_pos_of_pos_of_nonneg (f.rate_pos i.succ) hs) 0

end PA.BirthRate
