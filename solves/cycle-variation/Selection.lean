import Variation
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def Optimal (F : RealRule) := ∀ G : RealRule, BorelRule G → prob G ≤ prob F
def Heaviest (F : RealRule) := ∀ G : RealRule, BorelRule G → prob G = prob F → bias G ≤ bias F

variable {F G : RealRule}

lemma no_improvement (h : BorelRule F) (o : Optimal F) (g : BorelRule G)
    (hi : Isolated F G) (nn : 0 ≤ delta F G) : prob G = prob F ∧ delta F G =ᵐ[μ₃] 0 := by
  have z : prob G = prob F :=
    le_antisymm (o G g) (sub_nonneg.mp ((variation h g hi).symm ▸ integral_nonneg nn))
  exact ⟨z,(integral_eq_zero_iff_of_nonneg nn (delta_int h g)).mp
    ((variation h g hi).symm.trans (sub_eq_zero.mpr z))⟩

lemma bias_eq (h : BorelRule F) (g : BorelRule G)
    (hb : bias G ≤ bias F) (hn : bit3 F ≤ᵐ[μ₃] bit3 G) :
    bit3 G =ᵐ[μ₃] bit3 F := by
  have ni : 0 ≤ᵐ[μ₃] fun p => bit3 G p - bit3 F p := by
    filter_upwards [hn] with p hp
    exact sub_nonneg.mpr hp
  have hz : (∫ p, bit3 G p - bit3 F p ∂μ₃) = 0 :=
    le_antisymm (by rw [integral_sub (ibit3 g) (ibit3 h)]; exact sub_nonpos.mpr hb)
      (integral_nonneg_of_ae ni)
  have hh := (integral_eq_zero_iff_of_nonneg_ae ni ((ibit3 g).sub' (ibit3 h))).mp hz
  filter_upwards [hh] with p hp
  exact sub_eq_zero.mp hp

def update (F : RealRule) (S : Set ℝ) : RealRule := fun x y z => by
  classical
  exact if x ∈ S ∧ y ∉ S then decide (0 ≤ gradient F (x,y,z)) else F x y z

lemma m_update (h : BorelRule F) {S : Set ℝ} (hs : MeasurableSet S) :
    BorelRule (update F S) := by
  have h1 : MeasurableSet {p : Tri | p.1 ∈ S ∧ p.2.1 ∉ S} :=
    (measurable_fst hs).inter (measurable_snd.fst hs.compl)
  have h2 : Measurable (fun p : Tri => decide (0 ≤ gradient F p)) := by
    have e (p : Tri) : decide (0 ≤ gradient F p) = if 0 ≤ gradient F p then true else false := by
      split <;> simp_all
    simp_rw [e]
    exact Measurable.ite (measurableSet_le measurable_const (mgradient h)) measurable_const measurable_const
  exact Measurable.ite h1 h2 h

lemma isolated_update (S : Set ℝ) : Isolated F (update F S) := by
  intro p
  by_cases h : p.2.1 ∈ S
  · left; simp [A,update,h]
  · right; simp [D,update,h]

lemma delta_update (S : Set ℝ) : 0 ≤ delta F (update F S) := by
  intro p
  change 0 ≤ (bit3 (update F S) p - bit3 F p) * gradient F p
  unfold bit3 update
  split
  · by_cases h : 0 ≤ gradient F p
    · cases F p.1 p.2.1 p.2.2 <;> simp [h,v]
    · cases F p.1 p.2.1 p.2.2 <;> simp [h,v]
      linarith
  · simp

lemma off : ∀ᵐ p ∂μ₃, p.1 ≠ p.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd.fst).compl).mpr
  filter_upwards with x
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_const measurable_fst).compl).mpr
  have hn : ∀ᵐ y ∂unif, y ≠ x := by
    rw [ae_iff]
    simp only [not_not, ofPred_eq_eq_singleton]
    rw [unif,Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)
  filter_upwards [hn] with y hy
  exact .of_forall (fun _ => Ne.symm hy)

lemma cover_updates (P : Tri → Prop)
    (h : ∀ S : Set ℝ, MeasurableSet S →
      ∀ᵐ p ∂μ₃, p.1 ∈ S → p.2.1 ∉ S → P p) : ∀ᵐ p ∂μ₃, P p := by
  have hl := ae_all_iff.mpr (fun q : ℚ => h (Iio (q:ℝ)) measurableSet_Iio)
  have hr := ae_all_iff.mpr (fun q : ℚ => h (Ioi (q:ℝ)) measurableSet_Ioi)
  filter_upwards [hl,hr,off] with p l r hp
  rcases lt_or_gt_of_ne hp with he|he
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn he
    exact l q hx hy.not_gt
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn he
    exact r q hy hx.not_gt

theorem stationary (h : BorelRule F) (o : Optimal F) :
    ∀ᵐ p ∂μ₃, (F p.1 p.2.1 p.2.2 = true → 0 ≤ gradient F p) ∧
               (F p.1 p.2.1 p.2.2 = false → gradient F p ≤ 0) := by
  apply cover_updates
  intro S hs
  have hz := no_improvement h o (m_update h hs) (isolated_update S) (delta_update S)
  filter_upwards [hz.2] with p hp
  intro hx hy
  change (bit3 (update F S) p - bit3 F p) * gradient F p = 0 at hp
  by_cases hh : 0 ≤ gradient F p <;> cases he : F p.1 p.2.1 p.2.2 <;>
    simp [bit3,update,hx,hy,he,v,hh] at hp ⊢ <;> linarith

theorem threshold_rule (h : BorelRule F) (o : Optimal F) (w : Heaviest F) :
    ∀ᵐ p ∂μ₃, F p.1 p.2.1 p.2.2 = true ↔ left3 F p + right3 F p ≤ 1 := by
  apply cover_updates
  intro S hs
  have hg := m_update h hs
  have hz := no_improvement h o hg (isolated_update S) (delta_update S)
  have he : bit3 F ≤ᵐ[μ₃] bit3 (update F S) := by
    filter_upwards [stationary h o] with p hp
    cases hx : F p.1 p.2.1 p.2.2
    · change v (F p.1 p.2.1 p.2.2) ≤ v (update F S p.1 p.2.1 p.2.2)
      rw [hx]
      cases update F S p.1 p.2.1 p.2.2 <;> norm_num [v]
    · simp [bit3,update,v,hx,hp.1 hx]
  filter_upwards [bias_eq h hg (w _ hg hz.1) he] with p hp
  intro hx hy
  have iff : left3 F p + right3 F p ≤ 1 ↔ 0 ≤ gradient F p := by unfold gradient; constructor <;> intro <;> linarith
  rw [iff]
  by_cases hh : 0 ≤ gradient F p <;> cases hu : F p.1 p.2.1 p.2.2 <;>
    simp [bit3,update,hx,hy,hu,v,hh] at hp ⊢

#print axioms stationary
#print axioms threshold_rule
end
end NestedCut.Four.Rect
