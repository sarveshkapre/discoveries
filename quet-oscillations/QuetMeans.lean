module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QuetRule

@[expose] public section

/-!
# Power means and their differences

On positive arguments the mean of order a is the solution of
x y'(x) = a (f(x) − y(x)), y(1) = 0. We need two identities: square-root
substitution doubles the order, and widely separated orders nearly cancel.
-/

namespace Quet.Means
open Real Filter Topology Set intervalIntegral MeasureTheory
noncomputable section

abbrev Regular (f : ℝ → ℝ) := ContinuousOn f (Ioi 0)

def avg (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (∫ t in (1:ℝ)..x, a * t^(a-1) * f t) / x^a else 0

def cut (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - avg a f x
def pull (f : ℝ → ℝ) (x : ℝ) : ℝ := f (√x)

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma integrand (a : ℝ) (hf : Regular f) :
    Regular (fun t : ℝ => a * t^(a-1) * f t) := by
  apply ContinuousOn.mul _ hf
  exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht))

lemma pos_interval (hx : 0 < x) : uIcc 1 x ⊆ Ioi (0:ℝ) :=
  fun _ ht => lt_of_lt_of_le (lt_min (by norm_num) hx) ht.1

lemma integrable (a : ℝ) (hf : Regular f) (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => a * t^(a-1) * f t) volume 1 x :=
  ((integrand a hf).mono (pos_interval hx)).intervalIntegrable

lemma avg_deriv (a : ℝ) (hf : Regular f) (hx : 0 < x) :
    HasDerivAt (avg a f) (a/x * (f x - avg a f x)) x := by
  have h := integrand a hf
  have hi := integral_hasDerivAt_right (integrable a hf hx)
    (h.stronglyMeasurableAtFilter isOpen_Ioi x hx) (h.continuousAt (Ioi_mem_nhds hx))
  have hd := (hasDerivAt_id' x).rpow_const (p := a) (Or.inl hx.ne')
  have hn : 0 < x^a := Real.rpow_pos_of_pos hx _
  have hq := hi.div hd hn.ne'
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u => (∫ t in (1:ℝ)..u,
    a * t^(a-1) * f t) / u^a)
  · convert hq using 1
    rw [avg, ite_eq_left hx, Real.rpow_sub hx, Real.rpow_one]
    field_simp
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_left hy

lemma avg_regular (a : ℝ) (hf : Regular f) : Regular (avg a f) :=
  fun _ hx => (avg_deriv a hf hx).continuousAt.continuousWithinAt

lemma cut_regular (a : ℝ) (hf : Regular f) : Regular (cut a f) :=
  hf.sub (avg_regular a hf)

lemma pull_regular (hf : Regular f) : Regular (pull f) :=
  hf.comp Real.continuous_sqrt.continuousOn (fun _ hx => Real.sqrt_pos.2 hx)

@[simp] lemma avg_one (a : ℝ) (f : ℝ → ℝ) : avg a f 1 = 0 := by simp [avg]

lemma avg_ode (hf : Regular f) (h0 : g 1 = 0)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt g (a/x*(f x-g x)) x) (hx : 0 < x) :
    avg a f x = g x := by
  let F := fun t : ℝ => t^a * (avg a f t - g t)
  have hw : ∀ t ∈ uIcc 1 x, HasDerivAt F 0 t := by
    intro t ht
    have ht' := pos_interval hx ht
    have hh := ((hasDerivAt_id' t).rpow_const (p := a) (Or.inl (ne_of_gt ht'))).mul
      ((avg_deriv a hf ht').sub (hd t ht'))
    change 0 < t at ht'
    unfold F
    convert hh using 1
    simp only [Pi.sub_apply]
    rw [Real.rpow_sub ht',Real.rpow_one]
    field_simp
    ring
  have he := integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hw
    (continuous_const.intervalIntegrable 1 x)
  have hn : x^a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  simpa [F,h0,hn,sub_eq_zero] using he.symm

lemma avg_add (a : ℝ) (hf : Regular f) (hg : Regular g) :
    avg a (f+g) = avg a f + avg a g := by
  funext x
  simp only [avg, Pi.add_apply, mul_add]
  split_ifs with hx
  · rw [integral_add (integrable a hf hx) (integrable a hg hx),add_div]
  · simp

lemma avg_sub (a : ℝ) (hf : Regular f) (hg : Regular g) :
    avg a (f-g) = avg a f - avg a g := by
  funext x
  simp only [avg, Pi.sub_apply, mul_sub]
  split_ifs with hx
  · rw [integral_sub (integrable a hf hx) (integrable a hg hx),sub_div]
  · simp

lemma avg_pull (a : ℝ) (hf : Regular f) : avg a (pull f) = pull (avg (2*a) f) := by
  funext x
  by_cases hx : 0 < x
  · refine avg_ode (pull_regular hf) (by simp [pull]) ?_ hx
    intro t ht
    have hs := Real.sqrt_pos.2 ht
    have h := (avg_deriv (2*a) hf hs).comp t ((hasDerivAt_id' t).sqrt ht.ne')
    unfold pull
    convert h using 1 <;> try rfl
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  · simp [avg,pull,hx,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hx)]

/-- Composition of two distinct power means, proved by their differential equations. -/
theorem mixed {a b : ℝ} (hab : a ≠ b) (hf : Regular f) (x : ℝ) :
    avg b (avg a f) x = (b * avg a f x - a * avg b f x) / (b-a) := by
  by_cases hx : 0 < x
  · refine avg_ode (g := fun t => (b * avg a f t - a * avg b f t) / (b-a))
      (avg_regular a hf) (by simp) ?_ hx
    intro t ht
    have h := (((avg_deriv a hf ht).const_mul b).sub
      ((avg_deriv b hf ht).const_mul a)).div_const (b-a)
    have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
    convert h using 1
    field_simp
    ring
  · simp [avg,hx]

lemma cut_add (a : ℝ) (hf : Regular f) (hg : Regular g) :
    cut a (f+g) = cut a f + cut a g := by
  funext x
  rw [cut,avg_add a hf hg]
  simp only [Pi.add_apply,cut]
  ring

lemma cut_sub (a : ℝ) (hf : Regular f) (hg : Regular g) :
    cut a (f-g) = cut a f - cut a g := by
  funext x
  rw [cut,avg_sub a hf hg]
  simp only [Pi.sub_apply,cut]
  ring

lemma cut_pull (a : ℝ) (hf : Regular f) : cut a (pull f) = pull (cut (2*a) f) := by
  funext x
  rw [cut,avg_pull a hf]
  rfl

lemma cut_comm (a b : ℝ) (hf : Regular f) : cut a (cut b f) = cut b (cut a f) := by
  by_cases h : a = b
  · rw [h]
  have key (p : ℝ) : cut p f = f - avg p f := rfl
  rw [key, key, cut_sub a hf (avg_regular b hf), cut_sub b hf (avg_regular a hf)]
  funext x
  simp only [Pi.sub_apply, cut]
  rw [mixed (Ne.symm h) hf, mixed h hf, show a-b = -(b-a) by ring, div_neg_eq_neg_div]
  ring

/-- A high-order difference of a low-order mean gains the ratio of the orders. -/
lemma cancellation (hab : a < b) (hf : Regular f) (x : ℝ) :
    cut b (avg a f) x = a / (b-a) * (avg b f x - avg a f x) := by
  rw [cut,mixed hab.ne hf]
  have hn := (sub_pos.mpr hab).ne'
  field_simp
  ring

/-- A mean with lower limit one has mass 1 − x^(−a), at most one. -/
lemma avg_bound {B : ℝ} (ha : 0 < a) (hf : Regular f) (hx : 1 ≤ x)
    (hc : 0 ≤ B) (hb : ∀ t ∈ Icc 1 x, |f t| ≤ B) : |avg a f x| ≤ B := by
  have hx' : 0 < x := by linarith
  have hcst (b : ℝ) : (∫ t in (1:ℝ)..x, a * t^(a-1) * b) = (x^a-1)*b := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith :
      -1 < a-1)),sub_add_cancel,one_rpow]
    field_simp
  have h1 : (∫ t in (1:ℝ)..x, a * t^(a-1) * f t) ≤ ∫ t in (1:ℝ)..x, a * t^(a-1) * B := by
    apply integral_mono_on hx (integrable a hf hx')
      (integrable a (f := fun _ => B) continuousOn_const hx')
    intro t ht
    have : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact mul_le_mul_of_nonneg_left ((abs_le.mp (hb t ht)).2) (by positivity)
  have h2 : (∫ t in (1:ℝ)..x, a * t^(a-1) * (-B)) ≤ ∫ t in (1:ℝ)..x, a * t^(a-1) * f t := by
    apply integral_mono_on hx (integrable a (f := fun _ => -B) continuousOn_const hx')
      (integrable a hf hx')
    intro t ht
    have : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact mul_le_mul_of_nonneg_left ((abs_le.mp (hb t ht)).1) (by positivity)
  rw [hcst] at h1 h2
  rw [avg,ite_eq_left hx',abs_div,abs_of_pos (by positivity : 0 < x^a),div_le_iff₀
    (by positivity : 0 < x^a),abs_le]
  constructor <;> linarith

end
end Quet.Means
