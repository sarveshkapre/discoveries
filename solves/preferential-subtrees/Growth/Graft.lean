import Growth.TimeGrid
import Growth.Truncate

/-!
# An arbitrary distribution of endpoint times

A measure records the mean number of endpoints with times in each set.
No independence between siblings or density of that measure is needed.
The only input is the right to continue a fresh optimization from every
endpoint that fits. A grid makes the finite counting argument applicable.
-/

noncomputable section
open Finset Real MeasureTheory Filter
open scoped NNReal Topology

namespace PA.Frontier
variable {k b : ℕ} [NeZero k] {α : ℝ} {F : Mean k α} {ν : Measure (Budget k)}

open Classical in
/-- Expected continuation from a single endpoint with time t. -/
def continuation (F : Mean k α) (h : ℕ) (u t : Budget k) : ℝ :=
  if t ≤ u then F.value h (u - t) else 0

theorem continuation_nonneg (F : Mean k α) (h : ℕ) (u t : Budget k) :
    0 ≤ continuation F h u t := by
  unfold continuation
  split
  · exact F.nonneg _ _
  · exact le_rfl

theorem continuation_anti (F : Mean k α) (h : ℕ) (u : Budget k) :
    Antitone (continuation F h u) := by
  classical
  intro s t st
  by_cases e : t ≤ u
  · simp only [continuation, if_pos e, if_pos (st.trans e)]
    have pad : (u-t)+(t-s) = u-s := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact tsub_add_tsub_cancel (e i) (st i)
    simpa only [F.initial, mul_one, add_zero, pad] using
      F.concatenate h 0 (u-t) (t-s)
  · have a : continuation F h u t = 0 := if_neg e
    rw [a]
    exact continuation_nonneg _ _ _ _

/-- Graft each continuation simultaneously. In applications ν is the
mean counting measure of the selected endpoints at depth b. -/
structure Graft (F : Mean k α) (b : ℕ) (ν : Measure (Budget k)) : Prop where
  finite : ∀ h u, Integrable (continuation F h u) ν
  fits : ∀ h u, (∫ t, continuation F h u t ∂ν) ≤ F.value (h+b) u

namespace Graft
open Grid
variable {δ : ℝ≥0} {n : ℕ} (R : Graft F b ν)

include R in
private theorem integrable_cell (hd : 0 < δ) (i : Cells k n) :
    Integrable ((cell δ i).indicator (1 : Budget k → ℝ)) ν := by
  apply (R.finite 0 (top δ i)).mono_nonneg
    ((measurable_const.indicator (Grid.measurable δ i)).aestronglyMeasurable)
  · exact ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · apply ae_of_all
    intro t
    by_cases h : t ∈ cell δ i
    · rw [Set.indicator_of_mem h, continuation, if_pos (le_top hd h), F.initial]
      exact le_rfl
    · rw [Set.indicator_of_notMem h]
      exact continuation_nonneg _ _ _ _

private def step (δ : ℝ≥0) (z : Cells k n → ℝ) (t : Budget k) : ℝ :=
  ∑ i, (cell δ i).indicator (1 : Budget k → ℝ) t * z i

omit [NeZero k] in
private theorem step_eq {z : Cells k n → ℝ} {t : Budget k} {i : Cells k n}
    (h : t ∈ cell δ i) : step δ z t = z i := by
  rw [step, sum_eq_single_of_mem i (mem_univ i)]
  · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · intro j _ ne
    rw [Set.indicator_of_notMem (fun hj => ne (Grid.unique hj h)), zero_mul]

include R in
private theorem integrable_step (hd : 0 < δ) (z : Cells k n → ℝ) :
    Integrable (step δ z) ν :=
  integrable_finsetSum _ fun i _ => (R.integrable_cell hd i).mul_const _

include R in
private theorem eval_step (hd : 0 < δ) (z : Cells k n → ℝ) :
    (∫ t, step δ z t ∂ν) = ∑ i, ν.real (cell δ i) * z i := by
  unfold step
  rw [integral_finsetSum _ (fun i _ => (R.integrable_cell hd i).mul_const _)]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const, integral_indicator_one (Grid.measurable _ _)]

include R in
/-- The rounded endpoints give a feasible finite program. -/
def rounded (hd : 0 < δ) (n : ℕ) : Program F (Cells k n) where
  depth := b
  t := top δ
  m i := ν.real (cell δ i)
  nonneg _ := measureReal_nonneg
  continueAt h u := by
    classical
    let z (i : Cells k n) := continuation F h u (top δ i)
    have le : step δ z ≤ continuation F h u := by
      intro t
      by_cases fit : ∃ i : Cells k n, t ∈ cell δ i
      · obtain ⟨i, hi⟩ := fit
        rw [step_eq hi]
        exact continuation_anti _ _ _ (le_top hd hi)
      · have : step δ z t = 0 := by
          apply sum_eq_zero
          intro i _
          rw [Set.indicator_of_notMem (fun a => fit ⟨i, a⟩), zero_mul]
        rw [this]
        exact continuation_nonneg _ _ _ _
    refine le_trans ?_ ((integral_mono (R.integrable_step hd z) (R.finite h u) le).trans
      (R.fits h u))
    rw [R.eval_step hd z]
    apply sum_le_sum
    intro i _
    simp only [z, continuation, mul_ite, mul_zero, le_refl]

include R in
private theorem rounded_bound (hd : 0 < δ) {g : ℝ} (hg : F.gamma ≤ g)
    (finite : Integrable (fun t => exp (-(g*average t))) ν) :
    (∫ t, exp (-(g*average t)) ∂ν) ≤ exp (g*δ) := by
  have gp := F.gamma_pos.trans_le hg
  let z := fun n (i : Cells k n) => exp (-(g*average (top δ i)))
  let Y (n : ℕ) := fun t => exp (g*δ) * step δ (z n) t
  have fin (n : ℕ) : Integrable (Y n) ν := (R.integrable_step hd (z n)).const_mul _
  refine Moment.integral_le_of_covered finite fin
    (ae_of_all _ fun _ => (exp_pos _).le) ?_ ?_ ?_
  · intro n
    apply ae_of_all
    intro t
    refine mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => mul_nonneg ?_ (exp_pos _).le)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · apply ae_of_all
    intro t
    filter_upwards [covers δ t] with n hn
    obtain ⟨i, hi⟩ := hn
    unfold Y
    rw [step_eq hi]
    unfold z
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (Grid.cost hd hi) gp.le]
  · intro n
    unfold Y
    rw [integral_const_mul, R.eval_step hd (z n)]
    have le : (R.rounded hd n).price g ≤ 1 := le_of_not_gt fun gain =>
      (not_lt_of_ge hg) ((R.rounded hd n).beats gain)
    exact mul_le_of_le_one_right (exp_pos _).le le

include R in
/-- Arbitrary time vectors give no larger return at or above the rate.
Discretization is used in the proof alone. -/
theorem fair {g : ℝ} (hg : F.gamma ≤ g)
    (finite : Integrable (fun t => exp (-(g*average t))) ν) :
    (∫ t, exp (-(g*average t)) ∂ν) ≤ 1 := by
  by_contra! gt
  let x := ∫ t, exp (-(g*average t)) ∂ν
  have gp := F.gamma_pos.trans_le hg
  have hx : 1 < x := gt
  have hp := log_pos hx
  let δ : ℝ≥0 := ⟨log x / (2*g), by positivity⟩
  have hd : 0 < δ := by exact_mod_cast (show 0 < log x / (2*g) by positivity)
  have a : x ≤ exp (g*δ) := R.rounded_bound hd hg finite
  have h := log_le_log (zero_lt_one.trans hx) a
  rw [log_exp, show g*δ = log x / 2 by
    change g*(log x / (2*g)) = _
    field_simp] at h
  linarith only [hp, h]

include R in
/-- A lower certificate from one endpoint rule. -/
theorem beats {g : ℝ} (finite : Integrable (fun t => exp (-(g*average t))) ν)
    (gain : 1 < ∫ t, exp (-(g*average t)) ∂ν) : g < F.gamma :=
  lt_of_not_ge fun hg => (not_le.mpr gain) (R.fair hg finite)

end Graft
end PA.Frontier
