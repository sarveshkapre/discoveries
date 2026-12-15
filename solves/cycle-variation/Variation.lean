import RealCompression
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev μ₃ := unif.prod pairLaw
def bit3 (F : RealRule) (p : Tri) := v (F p.1 p.2.1 p.2.2)
def right3 (F : RealRule) (p : Tri) := mass (F p.2.1 p.2.2)
def left3 (F : RealRule) (p : Tri) := mass (fun z => F z p.1 p.2.1)
def gradient (F : RealRule) (p : Tri) := 1 - right3 F p - left3 F p
def bias (F : RealRule) := ∫ p, bit3 F p ∂μ₃

variable {F G : RealRule}

lemma mbit3 (h : BorelRule F) : Measurable (bit3 F) := (measurable_of_countable v).comp h
lemma ibit3 (h : BorelRule F) : Integrable (bit3 F) μ₃ := by
  refine Integrable.of_bound (mbit3 h).aestronglyMeasurable 1 ?_
  filter_upwards with p
  unfold bit3
  cases F p.1 p.2.1 p.2.2 <;> norm_num [v]

lemma mright (h : BorelRule F) : Measurable (right3 F) :=
  mMass (F:=fun p : Tri => F p.2.1 p.2.2)
    (h.comp (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))

lemma mleft (h : BorelRule F) : Measurable (left3 F) :=
  mMass (F:=fun p : Tri => fun z => F z p.1 p.2.1)
    (h.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd.fst)))

lemma mgradient (h : BorelRule F) : Measurable (gradient F) :=
  (measurable_const.sub (mright h)).sub (mleft h)

lemma oneZero_eq (b c : Bool) : (oneZero b c : ℝ) = v b * (1-v c) := by
  cases b <;> cases c <;> norm_num [v,oneZero]

lemma first_window (h : BorelRule F) (g : BorelRule G) :
    mean (pay F G) = ∫ p, bit3 F p * (1-right3 G p) ∂μ₃ := by
  have hi : Integrable (fun x => pay F G ((swapC ∘ swapB ∘ swapA) x)) law := (mc.comp (mb.comp ma)).integrable_comp_of_integrable (pay_int h g)
  rw [← shift4 (pay F G), mean, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with p
  change (∫ z,(oneZero (F p.1 p.2.1 p.2.2) (G p.2.1 p.2.2 z) : ℝ) ∂unif) = _
  simp only [oneZero_eq,integral_const_mul]
  rw [integral_sub (integrable_const _) (vint (sec3 g _ _))]
  simp [bit3,right3,mass]

lemma second_window (h : BorelRule F) (g : BorelRule G) :
    mean (pay F G) = ∫ p, left3 F p * (1-bit3 G p) ∂μ₃ := by
  rw [mean, integral_prod_symm _ (pay_int h g)]
  apply integral_congr_ae
  filter_upwards with p
  simp [pay,A,D,oneZero_eq,integral_mul_const,left3,bit3,mass]

lemma Rint (h : BorelRule F) (g : BorelRule G) :
    Integrable (fun p => bit3 F p * (1-right3 G p)) μ₃ := by
  refine Integrable.of_bound ((mbit3 h).mul (measurable_const.sub (mright g))).aestronglyMeasurable 1 ?_
  filter_upwards with p
  have hr : right3 G p ∈ Icc (0:ℝ) 1 := mass_range (sec3 g _ _)
  rw [Real.norm_eq_abs,abs_le]
  unfold bit3
  cases F p.1 p.2.1 p.2.2 <;> norm_num [v]
  constructor <;> linarith [hr.1,hr.2]

lemma Lint (h : BorelRule F) (g : BorelRule G) :
    Integrable (fun p => left3 F p * (1-bit3 G p)) μ₃ := by
  refine Integrable.of_bound ((mleft h).mul (measurable_const.sub (mbit3 g))).aestronglyMeasurable 1 ?_
  filter_upwards with p
  have hr : left3 F p ∈ Icc (0:ℝ) 1 := mass_range (sec1 h _ _)
  rw [Real.norm_eq_abs,abs_le]
  unfold bit3
  cases G p.1 p.2.1 p.2.2 <;> norm_num [v]
  constructor <;> linarith [hr.1,hr.2]

def delta (F G : RealRule) (p : Tri) := (bit3 G p - bit3 F p) * gradient F p
lemma delta_parts (F G : RealRule) (p : Tri) :
    delta F G p =
    (bit3 G p * (1-right3 F p) - bit3 F p * (1-right3 F p)) +
    (left3 F p * (1-bit3 G p) - left3 F p * (1-bit3 F p)) := by
  unfold delta gradient
  ring

lemma delta_int (h : BorelRule F) (g : BorelRule G) : Integrable (delta F G) μ₃ := by
  rw [funext (delta_parts F G)]
  exact ((Rint g h).sub' (Rint h h)).add ((Lint h g).sub' (Lint h h))

def Isolated (F G : RealRule) := ∀ p, A G p = A F p ∨ D G p = D F p

theorem variation (h : BorelRule F) (g : BorelRule G) (hi : Isolated F G) :
    prob G - prob F = ∫ p, delta F G p ∂μ₃ := by
  have eq : mean (pay G G) - mean (pay F F) = (mean (pay G F) - mean (pay F F)) +
      (mean (pay F G) - mean (pay F F)) := by
    unfold mean
    rw [← integral_sub (pay_int g g) (pay_int h h), ← integral_sub (pay_int g h) (pay_int h h),
        ← integral_sub (pay_int h g) (pay_int h h),
        ← integral_add ((pay_int g h).sub' (pay_int h h)) ((pay_int h g).sub' (pay_int h h))]
    apply integral_congr_ae
    filter_upwards with p
    rcases hi p with he|he <;> simp [pay,he]
  simp_rw [delta_parts]
  rw [← diag_prob g,← diag_prob h,eq,
    integral_add ((Rint g h).sub' (Rint h h)) ((Lint h g).sub' (Lint h h)),
    integral_sub (Rint g h) (Rint h h),integral_sub (Lint h g) (Lint h h),
    ← first_window g h,← first_window h h,← second_window h g,← second_window h h]
#print axioms variation
end
end NestedCut.Four.Rect
