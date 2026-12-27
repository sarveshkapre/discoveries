import Ranked.Mark

/-!
# Move a mark past one cut

The later terms shift one place. For the initial term exchange
the first two pieces by the triangle identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

theorem peel_bounded {f : Row → ℝ} (m : Measurable f) {C : ℝ}
    (b : ∀ w, f w ∈ Icc (0:ℝ) C) :
    (∫ w, f w ∂gem) = ∫ u, ∫ w, f (prepend u w) ∂gem ∂uniform :=
  peel m (bounded m C (ae_of_all _ b))

def after (f : Mark → ℝ) (u v : ℝ) (z : Row) : ℝ :=
  f (u,join v (scaled (1-u-v) z))

theorem after_meas {f : Mark → ℝ} (m : Measurable f) {Ω : Type*} [MeasurableSpace Ω]
    {u v : Ω → ℝ} {z : Ω → Row} (a : Measurable u) (b : Measurable v) (c : Measurable z) :
    Measurable fun x => after f (u x) (v x) (z x) :=
  m.comp (a.prodMk (join_meas b (scaled_meas ((measurable_const.sub a).sub b) c)))

theorem after_left (f : Mark → ℝ) (u v : ℝ) (z : Row) :
    f (u, scaled (1-u) (prepend v z)) = after f u ((1-u)*v) z := by
  unfold after
  congr 2
  funext i
  cases i <;> simp only [prepend, scaled, join]
  ring

theorem after_right (f : Mark → ℝ) (u v : ℝ) (z : Row) :
    f (addFront u (mark 0 (prepend v z))) = after f ((1-u)*v) u z := by
  rw [first_mark]
  unfold after addFront prepend
  dsimp only
  congr 3
  funext i
  unfold scaled
  ring

namespace Probe
variable {f : Mark → ℝ} {C : ℝ} (h : Probe f C)
include h

theorem later (j : ℕ) : term f (j+1) = term (pull f) j := by
  have mh : Measurable fun w : Row => w (j+1)*f (mark (j+1) w) :=
    (measurable_pi_apply _).mul (h.meas.comp (mark_meas _))
  have ip : Integrable (Function.uncurry fun u w => w j*((1-u)*f (addFront u (mark j w))))
      (uniform.prod gem) := by
    refine bounded ?_ C ?_
    · exact ((measurable_pi_apply j).comp measurable_snd).mul
        ((measurable_const.sub measurable_fst).mul
          (h.meas.comp (addFront_meas measurable_fst ((mark_meas j).comp measurable_snd))))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_support,
        Measure.quasiMeasurePreserving_snd.ae gem_valid] with p a b
      exact weight_mem (b.mem j) (weight_mem (complement_mem a) (h.bounds _))
  unfold term pull
  rw [peel mh (h.term_int _)]
  simp_rw [← integral_const_mul, next_mark]
  refine Eq.trans ?_ (integral_integral_swap ip)
  refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun w => ?_))
  change ((1-u)*w j)*_ = _
  ring

theorem head_left :
    first f - term f 0 =
    ∫ u, ∫ v, (1-u)*(∫ z, after f u ((1-u)*v) z ∂gem) ∂uniform ∂uniform := by
  have m : Measurable fun w : Row => f (mark 0 w) := h.meas.comp (mark_meas 0)
  have i := bounded m C (μ := gem) (ae_of_all _ fun _ => h.bounds _)
  rw [first, term, ← integral_sub i (h.term_int 0), peel (f := fun w => f (mark 0 w) - w 0 * f (mark 0 w))
    (m.sub ((measurable_pi_apply 0).mul m)) (i.sub (h.term_int 0))]
  apply integral_congr_ae
  filter_upwards with u
  have e (w : Row) :
      f (mark 0 (prepend u w)) - (prepend u w) 0*f (mark 0 (prepend u w)) =
      (1-u)*f (u,scaled (1-u) w) := by
    rw [first_mark, sub_mul, one_mul]
    rfl
  have m' : Measurable fun w : Row => f (u, scaled (1-u) w) :=
    h.meas.comp (measurable_const.prodMk (scaled_meas measurable_const measurable_id))
  simp_rw [e]
  rw [integral_const_mul, peel_bounded m' (fun _ => h.bounds _), ← integral_const_mul]
  simp_rw [after_left]

theorem head_right :
    first (pull f) =
    ∫ u, ∫ v, (1-u)*(∫ z, after f ((1-u)*v) u z ∂gem) ∂uniform ∂uniform := by
  have ip : Integrable (Function.uncurry fun w u => (1-u)*f (addFront u (mark 0 w)))
      (gem.prod uniform) := by
    refine bounded ?_ C ?_
    · exact (measurable_const.sub measurable_snd).mul
        (h.meas.comp (addFront_meas measurable_snd ((mark_meas 0).comp measurable_fst)))
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae unit_support] with p a
      exact weight_mem (complement_mem a) (h.bounds _)
  rw [first, show (fun w => pull f (mark 0 w)) =
    (fun w => ∫ u, (1-u)*f (addFront u (mark 0 w)) ∂uniform) by rfl, integral_integral_swap ip]
  apply integral_congr_ae
  filter_upwards with u
  have m : Measurable fun w => f (addFront u (mark 0 w)) :=
    h.meas.comp (addFront_meas measurable_const (mark_meas 0))
  rw [integral_const_mul, peel_bounded m (fun _ => h.bounds _), ← integral_const_mul]
  simp_rw [after_right]

theorem shift : first f - term f 0 = first (pull f) := by
  rw [h.head_left, h.head_right]
  refine triangle (F := fun u v => ∫ z, after f u v z ∂gem) ?_ (C := C) ?_
  · exact inner_meas gem (after_meas h.meas measurable_fst.fst
      measurable_fst.snd measurable_snd)
  · intro u v
    refine ⟨integral_nonneg fun _ => (h.bounds _).1,?_⟩
    have m : Measurable (after f u v) :=
      after_meas h.meas measurable_const measurable_const measurable_id
    have a := integral_mono (bounded m C (μ := gem) (ae_of_all _ fun _ => h.bounds _))
      (integrable_const C) fun _ => (h.bounds _).2
    simpa only [integral_const, probReal_univ, one_smul] using a

end Probe
end Ranked
