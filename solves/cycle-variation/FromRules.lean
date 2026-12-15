import Profile
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


variable {F : RealRule}

lemma Sorted.zero (hs : Sorted F) {x y z i j k : ℝ} (hx : i ≤ x) (hy : y ≤ j)
    (hz : k ≤ z) (h : F i j k = false) : F x y z = false := by
  cases he : F x y z
  · rfl
  · exact False.elim (Bool.false_ne_true (h.symm.trans (hs hx hy hz he)))

def profile (hf : BorelRule F) (hs : Sorted F) : Profile where
  a := fun x y => mass (F x y)
  b := fun x y => mass (fun z => F z x y)
  c := fun x y => mass (fun z => F x z y)
  ra := fun x y => mass_range (sec3 hf _ _)
  rb := fun x y => mass_range (sec1 hf _ _)
  rc := fun x y => mass_range (sec2 hf _ _)
  ma := fun x y i j hx hy => mass_mono (sec3 hf _ _) (sec3 hf _ _)
    fun z => hs hx hy le_rfl
  mb := fun x y i j hx hy => mass_mono (sec1 hf _ _) (sec1 hf _ _)
    fun z => hs le_rfl hx hy
  cases3 := by
    intro i j k hi hj hk
    cases h : F i j k
    · right
      refine ⟨fun x y hx hy => mass_upper (sec3 hf x y) hk (fun z hz => hs.zero hx hy hz h),
        fun x y hx hy => mass_upper (sec1 hf x y) hi (fun z hz => hs.zero hz hx hy h), ?_⟩
      intro x y hx hy
      refine (mass_mono (sec2 hf x y) (mhi (1-j)) ?_).trans (hi_mass (Profile.invRange hj)).le
      intro z hz
      simp [Rect.hi]
      by_contra! h'
      exact Bool.false_ne_true ((hs.zero hx h' hy h).symm.trans hz)
    · left
      refine ⟨fun x y hx hy => mass_lower (sec3 hf x y) hk (fun z hz => hs hx hy hz h),
        fun x y hx hy => mass_lower (sec1 hf x y) hi (fun z hz => hs hz hx hy h), ?_⟩
      intro x y hx hy
      refine (hi_mass (Profile.invRange hj)).symm.le.trans
        (mass_mono (mhi (1-j)) (sec2 hf x y) ?_)
      intro z hz
      simp [Rect.hi] at hz
      exact hs hx hz.le hy h

lemma mass_spin {f : Line} (hf : Measurable f) :
    (∫ x, spin (f x) ∂unif) = 2 * mass f - 1 := by
  have h : (fun x => spin (f x)) = (fun x => 2 * v (f x) - 1) := by
    funext x; cases f x <;> norm_num [spin,v]
  rw [h,integral_sub ((vint hf).const_mul _) (integrable_const _),integral_const_mul]
  simp [mass]

lemma spin_integrable {f : Line} (hf : Measurable f) :
    Integrable (fun x => spin (f x)) unif := by
  refine Integrable.of_bound ((measurable_of_countable spin).comp hf).aestronglyMeasurable 1 ?_
  filter_upwards with x
  change ‖spin (f x)‖ ≤ 1
  cases f x <;> norm_num [spin]

lemma profile_energy (hf : BorelRule F) (hs : Sorted F) :
    energy (mix F s) = 4 * ∫ z, (profile hf hs).sq z ∂pairLaw := by
  have he (x y : ℝ) :
      (∫ z, mix F s x y z ∂unif) = 2 * (profile hf hs).val x y := by
    have h1 := spin_integrable (sec3 hf x y)
    have h2 := spin_integrable (sec1 hf x y)
    have h3 := spin_integrable (sec2 hf x y)
    have h12 : Integrable (fun z => spin (F x y z) + spin (F z x y)) unif := h1.add h2
    unfold mix
    rw [integral_add h12 (h3.const_mul s),integral_add h1 h2,integral_const_mul,
      mass_spin (sec3 hf x y),mass_spin (sec1 hf x y),mass_spin (sec2 hf x y)]
    simp only [Profile.val,profile]; ring
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [he]
  unfold Profile.sq
  ring

lemma profile_int (hf : BorelRule F) (hs : Sorted F) :
    Integrable (profile hf hs).sq pairLaw := by
  have ma : Measurable (profile hf hs).a.uncurry :=
    mMass (F:=fun p : ℝ × ℝ => F p.1 p.2)
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have mb : Measurable (profile hf hs).b.uncurry :=
    mMass (F:=fun p : ℝ × ℝ => fun z => F z p.1 p.2)
      (hf.comp (measurable_snd.prodMk measurable_fst))
  have mc : Measurable (profile hf hs).c.uncurry :=
    mMass (F:=fun p : ℝ × ℝ => fun z => F p.1 z p.2)
      (hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
  have ms : Measurable (profile hf hs).sq :=
    (((ma.add mb).sub measurable_const).add (measurable_const.mul (mc.sub measurable_const))).pow_const 2
  refine Integrable.of_bound ms.aestronglyMeasurable 4 ?_
  filter_upwards with r
  let p := profile hf hs
  have hl : s ≤ 1 := by linarith [s_eq,sq_nonneg s]
  have hm : -1 ≤ s * (p.c r.1 r.2 - 1/2) ∧ s * (p.c r.1 r.2 - 1/2) ≤ 1 := by
    constructor <;> nlinarith [(p.rc r.1 r.2).1,(p.rc r.1 r.2).2,s_pos]
  have hb : -2 ≤ p.val r.1 r.2 ∧ p.val r.1 r.2 ≤ 2 := by
    unfold Profile.val
    constructor <;> linarith [(p.ra r.1 r.2).1,(p.ra r.1 r.2).2,
      (p.rb r.1 r.2).1,(p.rb r.1 r.2).2]
  change ‖p.val r.1 r.2 ^ 2‖ ≤ 4
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [hb.1,hb.2]

end
end NestedCut.Four.Rect
