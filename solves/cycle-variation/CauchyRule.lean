import LinearRule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


open Real

def angle (x : ℝ) := π*(x-1/2)
def quant (x : ℝ) := tan (angle x)
def distribution (a : ℝ) := arctan a / π + 1/2

lemma quant_meas : Measurable quant := by
  have h : Continuous angle := by unfold angle; fun_prop
  unfold quant
  simp_rw [Real.tan_eq_sin_div_cos]
  exact (continuous_sin.comp h).measurable.div (continuous_cos.comp h).measurable

lemma quant_neg (x : ℝ) : quant (1-x) = -quant x := by
  have he : angle (1-x) = -angle x := by unfold angle; ring
  rw [quant,he,tan_neg,quant]

lemma angle_strict : StrictMono angle :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) Real.pi_pos

lemma angle_in {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    angle x ∈ Ioo (-(π/2)) (π/2) := by
  constructor
  · have h := angle_strict hx.1
    unfold angle at *
    linarith
  · have h := angle_strict hx.2
    unfold angle at *
    linarith

lemma quant_strict : StrictMonoOn quant (Ioo (0:ℝ) 1) :=
  fun _ hx _ hy h => strictMonoOn_tan (angle_in hx) (angle_in hy) (angle_strict h)

lemma distribution_in (a : ℝ) : distribution a ∈ Ioo (0:ℝ) 1 := by
  have p := Real.pi_pos
  unfold distribution
  constructor
  · rw [← neg_lt_iff_pos_add,lt_div_iff₀ p]
    linarith [neg_pi_div_two_lt_arctan a]
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ p]
    linarith [arctan_lt_pi_div_two a]

lemma quant_inv (a : ℝ) : quant (distribution a) = a := by
  have e : angle (distribution a) = arctan a := by
    unfold angle distribution
    field_simp [Real.pi_pos.ne']
    ring
  rw [quant,e,tan_arctan]

lemma ae_open : ∀ᵐ x ∂unif, x ∈ Ioo (0:ℝ) 1 := by
  unfold unif
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

lemma cdf_eq : cdf quant = distribution := by
  funext a
  have ha := distribution_in a
  calc
    _ = mass (lo (distribution a)) := by
      apply integral_congr_ae
      filter_upwards [ae_open] with x hx
      have h : quant x ≤ a ↔ x ≤ distribution a := by
        simpa only [quant_inv] using quant_strict.le_iff_le hx ha
      by_cases hl : x ≤ distribution a <;> simp [lo,h,hl]
    _ = _ := lo_mass ⟨ha.1.le,ha.2.le⟩

lemma quant_diffuse (a : ℝ) : ∀ᵐ x ∂unif, quant x ≠ a := by
  have hn : ∀ᵐ y ∂unif, y ≠ distribution a := by
    rw [ae_iff]
    simp only [not_not, ofPred_eq_eq_singleton]
    rw [unif,Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  filter_upwards [ae_open,hn] with x hx hn
  intro he
  exact hn (quant_strict.injOn hx (distribution_in a) (he.trans (quant_inv a).symm))

theorem fixed_below :
    BorelRule (linearRule quant) ∧
    (∀ p : Tri, linearRule quant p.1 p.2.1 p.2.2 = true ↔
      left3 (linearRule quant) p + right3 (linearRule quant) p ≤ 1) ∧
    2 * prob (linearRule quant) = 3/4 := by
  refine ⟨linear_borel quant_meas, linear_threshold ?_ ?_,
    linear_score quant_meas quant_neg quant_diffuse⟩
  · rw [cdf_eq]
    intro x y h
    apply (quant_strict.lt_iff_lt (distribution_in x) (distribution_in y)).mp
    simpa only [quant_inv]
  · rw [cdf_eq]
    intro a
    unfold distribution
    rw [arctan_neg]
    ring
#print axioms fixed_below

end
end NestedCut.Four.Rect
