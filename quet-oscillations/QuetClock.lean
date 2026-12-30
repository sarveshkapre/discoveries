module

public import QuetWave
public import QuetInterpolation

@[expose] public section

/-!
# The shifted clock

For n = 2x + 2√x/3, the block index of n is 2√x + 2√(√x)/3
up to a fourth-root error in the index. This choice aligns the phase
with the exact square-root change of argument.
-/

namespace Quet
open Real Filter Topology Set intervalIntegral
noncomputable section

def clock (x : ℝ) := 2*x + 2*√x/3
def tick (x : ℝ) := 2 + 1/(3*√x)
def start (n : ℕ) := ((√(1+18*(n:ℝ))-1)/6)^2
def profile (x : ℝ) := lin (clock x) / clock x
def ripple (x : ℝ) := centered (clock x)

lemma clock_cont : Continuous clock := by unfold clock; fun_prop

lemma clock_lo (x : ℝ) : 2*x ≤ clock x := by
  unfold clock
  linarith [Real.sqrt_nonneg x]

lemma clock_hi {x : ℝ} (hx : 1 ≤ x) : clock x ≤ 3*x := by
  unfold clock
  nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]

lemma clock_ge {x : ℝ} (hx : 1 ≤ x) : 1 ≤ clock x := by linarith [clock_lo x]

lemma clock_pos {x : ℝ} (hx : 0 < x) : 0 < clock x := by linarith [clock_lo x]

lemma clock_sqrt {x : ℝ} (hx : 1 ≤ x) : √(clock x) ≤ 2*√x := by
  nlinarith [clock_hi hx,Real.sqrt_nonneg x,Real.sq_sqrt (show 0 ≤ x by linarith),
    Real.sq_sqrt (show 0 ≤ clock x by linarith [clock_ge hx])]

lemma clock_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt clock (tick x) x := by
  have h := ((hasDerivAt_id' x).const_mul (2:ℝ)).add
    (((Real.hasDerivAt_sqrt hx.ne').const_mul (2:ℝ)).div_const 3)
  convert h using 1 <;> try rfl
  unfold tick
  field_simp

lemma tick_cont {x : ℝ} (hx : 1 ≤ x) : ContinuousOn tick (uIcc 1 x) := by
  unfold tick
  apply continuousOn_const.add
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro t ht
  have hp : 0 < t := Means.pos_interval (by linarith) ht
  positivity

lemma clock_integral {x : ℝ} (hx : 1 ≤ x) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in (1:ℝ)..x, (f ∘ clock) t * tick t =
      ∫ u in clock 1..clock x, f u :=
  integral_comp_mul_deriv (fun _ ht => clock_deriv (Means.pos_interval (by linarith) ht))
    (tick_cont hx) hf

lemma start_ge {n : ℕ} (hn : 3 ≤ n) : 1 ≤ start n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 7 ≤ √(1+18*(n:ℝ)) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  unfold start
  nlinarith

lemma clock_start (n : ℕ) : clock (start n) = n := by
  have hs := Real.one_le_sqrt.mpr (show 1 ≤ 1+18*(n:ℝ) by
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [clock,start,Real.sqrt_sq (by linarith)]
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+18*(n:ℝ))]

lemma profile_regular : Means.Regular profile := by
  apply ContinuousOn.div (lin_continuous.comp clock_cont).continuousOn clock_cont.continuousOn
  exact fun _ hx => (clock_pos hx).ne'

lemma ripple_cont : Continuous ripple := centered_continuous.comp clock_cont

lemma profile_start (n : ℕ) : profile (start n) = e n := by
  rw [profile,clock_start,lin_cast,e]

lemma ripple_range {x : ℝ} (hx : 1 ≤ x) : -(1/12) ≤ ripple x ∧ ripple x ≤ 1/6 := by
  have h := wave_range (clock_ge hx)
  rw [ripple,centered]
  constructor <;> linarith

lemma ripple_primitive {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1:ℝ)..x, ripple t| ≤ 7*√x := by
  have hh := clock_integral hx centered_continuous
  change ∫ t in (1:ℝ)..x, ripple t * tick t =
    ∫ u in clock 1..clock x, centered u at hh
  have hh' := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (centered_continuous.intervalIntegrable 1 (clock 1)) (centered_continuous.intervalIntegrable _ (clock x))
  have h1 := centered_primitive (clock_ge (le_refl 1))
  have h2 := centered_primitive (clock_ge hx)
  have h3 := clock_sqrt (le_refl 1)
  have h4 := clock_sqrt hx
  have h5 := Real.one_le_sqrt.mpr hx
  rw [Real.sqrt_one] at h3
  have hi : |∫ t in (1:ℝ)..x, ripple t * tick t| ≤ 12*√x := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1,h2,h3,h4,h5,hh,hh']
  have ht := clock_integral hx (continuous_const (y := (1:ℝ)))
  simp only [Function.comp_def,one_mul,integral_const,smul_eq_mul,mul_one] at ht
  have hr : IntervalIntegrable ripple MeasureTheory.volume 1 x :=
    ripple_cont.intervalIntegrable _ _
  have hg : IntervalIntegrable tick MeasureTheory.volume 1 x := (tick_cont hx).intervalIntegrable
  have hm : IntervalIntegrable (fun t => ripple t * tick t) MeasureTheory.volume 1 x :=
    (ripple_cont.continuousOn.mul (tick_cont hx)).intervalIntegrable
  have hb : |∫ t in (1:ℝ)..x, (ripple t * tick t - 2 * ripple t)| ≤
      ∫ t in (1:ℝ)..x, (tick t - 2) := by
    refine (abs_integral_le_integral_abs hx).trans ?_
    apply integral_mono_on hx (hm.sub (hr.const_mul _)).abs (hg.sub intervalIntegrable_const)
    intro t h
    have hs := centered_bound (clock_ge h.1)
    have hv : 2 ≤ tick t := by
      rw [tick]; exact le_add_of_nonneg_right (by positivity)
    rw [mul_comm 2,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hv) hs
  rw [integral_sub hm (hr.const_mul _),integral_const_mul,
    integral_sub hg intervalIntegrable_const,integral_const,smul_eq_mul,ht] at hb
  rw [clock,clock,Real.sqrt_one] at hb
  rw [abs_le] at hi hb ⊢
  constructor <;> linarith only [hi,hb,h5]

lemma ripple_avg {x : ℝ} (hx : 1 ≤ x) : |Means.avg 1 ripple x| ≤ 7/√x := by
  have hx' : 0 < x := by linarith
  rw [Means.avg,ite_eq_left hx']
  simp only [sub_self,Real.rpow_zero,one_mul,Real.rpow_one]
  rw [abs_div,abs_of_pos hx']
  exact (div_le_div_of_nonneg_right (ripple_primitive hx) hx'.le).trans_eq (by
    have hs := Real.sq_sqrt hx'.le
    have ht : 0 < √x := by positivity
    field_simp
    linarith)

end
end Quet
