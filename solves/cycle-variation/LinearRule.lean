import Harmonic
import Selection
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def linearRule (u : ℝ → ℝ) : RealRule := fun x y z => pos (lin (u x) (u y) (u z))

variable {u : ℝ → ℝ}

lemma measurableLin (h : Measurable u) :
    Measurable (fun p : Space => lin (u p.1) (u p.2.1) (u p.2.2.1)) :=
  ((measurable_const.mul (h.comp measurable_snd.fst)).sub (h.comp measurable_fst)).sub
    (h.comp measurable_snd.snd.fst)

lemma linear_borel (h : Measurable u) : BorelRule (linearRule u) := by
  have hm : Measurable (fun p : Tri => lin (u p.1) (u p.2.1) (u p.2.2)) :=
    ((measurable_const.mul (h.comp measurable_snd.fst)).sub (h.comp measurable_fst)).sub
      (h.comp measurable_snd.snd)
  have he (x : ℝ) : pos x = if 0 ≤ x then true else false := by unfold pos; split <;> simp_all
  unfold BorelRule linearRule
  simp_rw [he]
  exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const

lemma residual_ne (h : Measurable u) (hn : ∀ a : ℝ, ∀ᵐ x ∂unif, u x ≠ a) :
    ∀ᵐ p ∂law, lin (u p.1) (u p.2.1) (u p.2.2.1) ≠ 0 := by
  have e : ∀ᵐ p ∂law, lin (u p.2.2.1) (u p.1) (u p.2.1) ≠ 0 := by
    have hm : Measurable (fun p : Space => lin (u p.2.2.1) (u p.1) (u p.2.1)) :=
      (measurableLin h).comp (ma.measurable.comp mb.measurable)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const).compl).mpr
    filter_upwards with x
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hm.comp (measurable_const.prodMk measurable_id)) measurable_const).compl).mpr
    filter_upwards with y
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))) measurable_const).compl).mpr
    filter_upwards [hn (rt*u x-u y)] with w hw
    filter_upwards with z
    change lin (u w) (u x) (u y) ≠ 0
    unfold lin
    intro hc; apply hw; linarith
  exact (mb.comp ma).quasiMeasurePreserving.ae e

theorem linear_score (h : Measurable u) (ha : ∀ x, u (1-x) = -u x)
    (hn : ∀ a : ℝ, ∀ᵐ x ∂unif, u x ≠ a) : 2 * prob (linearRule u) = 3/4 := by
  have he : mean (moves (linearRule u)) = 3 := by
    have hc := (HasMean.const 3).eq
    rw [← hc]
    apply integral_congr_ae
    filter_upwards [residual_ne h hn] with p hp
    simp only [moves,A,D,turn,linearRule,ha]
    exact residuals _ _ _ _ hp
  linarith only [(mean_moves (linear_borel h)).eq,he]


def cdf (u : ℝ → ℝ) (a : ℝ) := mass (fun z => decide (u z ≤ a))

lemma left_formula (p : Tri) :
    left3 (linearRule u) p = cdf u (rt*u p.1 - u p.2.1) := by
  unfold left3 linearRule cdf
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [pos,lin]
  constructor <;> intro <;> linarith

lemma right_formula (p : Tri) :
    right3 (linearRule u) p = cdf u (rt*u p.2.2 - u p.2.1) := by
  unfold right3 linearRule cdf
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [pos,lin]

theorem linear_threshold (hm : StrictMono (cdf u)) (hc : ∀ a, cdf u (-a) = 1 - cdf u a)
    (p : Tri) : linearRule u p.1 p.2.1 p.2.2 = true ↔
      left3 (linearRule u) p + right3 (linearRule u) p ≤ 1 := by
  rw [left_formula,right_formula,add_comm,← le_sub_iff_add_le,← hc,hm.le_iff_le]
  have ht : 0 < rt := by unfold rt; positivity
  simp only [linearRule,pos,decide_eq_true_eq]
  rw [← mul_le_mul_iff_right₀ ht, mul_zero]
  unfold lin rt
  constructor <;> intro hh <;> linarith only [hh,congrArg (fun z : ℝ => z*u p.2.1) sqrt_sq]

#print axioms linear_score
#print axioms linear_threshold

end
end NestedCut.Four.Rect
