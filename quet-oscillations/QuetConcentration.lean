module

public import QuetWeights

@[expose] public section

/-!
# The final concentrated factor

A function Lipschitz in √x with value zero at 1 has a small high-order
difference. Apply that factor first and use the uniform bound on the others.
The constant at 1 is handled separately by the weighted estimate.
-/

namespace Quet.Means
open Real Filter Topology Set intervalIntegral
noncomputable section

variable {a x : ℝ} {f : ℝ → ℝ}

lemma cut_const (c : ℝ) (ha : 0 < a) (hx : 1 ≤ x) :
    cut a (fun _ => c) x = c/x^a := by
  have hx' : 0 < x := by linarith
  rw [cut,avg,ite_eq_left hx',integral_mul_const,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < a-1)),sub_add_cancel,one_rpow]
  field_simp
  ring

lemma cascade_const (c : ℝ) (k : ℕ) :
    Decays (1/2) (512*|c|) (cascade 2 (k+1) (fun _ => c)) := by
  rw [cascade]
  refine weighted k (by norm_num) le_rfl (cut_regular _ continuousOn_const) (abs_nonneg _) ?_
  intro x hx
  have hx' : 0 < x := by linarith
  rw [cut_const c (by norm_num) hx,abs_div,abs_of_pos (by positivity : 0 < x^(2:ℝ)),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num)) (abs_nonneg _)

lemma cut_nonneg (ha : 0 < a) (hf : Regular f) (hx : 1 ≤ x)
    (hz : f 1 = 0) (hm : ∀ t u : ℝ, 1 ≤ t → t ≤ u → f t ≤ f u) : 0 ≤ cut a f x := by
  have he : ∀ t : ℝ, 1 ≤ t → 0 ≤ f t := fun t ht => hz ▸ hm _ _ le_rfl ht
  apply sub_nonneg.mpr
  exact (le_abs_self _).trans (avg_bound ha hf hx (he _ hx) fun t ht => by
    rw [abs_of_nonneg (he _ ht.1)]
    exact hm _ _ ht.1 ht.2)

def model (x : ℝ) := 144*(√x-1)

lemma model_regular : Regular model := by unfold Regular model; fun_prop

lemma cut_model (ha : 0 < a) (hx : 1 ≤ x) :
    cut a model x = 144*(√x - 1/x^a)/(2*a+1) := by
  have hx' : 0 < x := by linarith
  have he :
      (∫ t in (1:ℝ)..x, a*t^(a-1)*model t) =
        (144*a) * (∫ t in (1:ℝ)..x, (t^(a-1+1/2)-t^(a-1))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t ht
    have ht' : 0 < t := pos_interval hx' ht
    dsimp only [model]
    rw [Real.sqrt_eq_rpow,Real.rpow_add ht']
    ring
  have hi (b : ℝ) : IntervalIntegrable (fun t => t^b) MeasureTheory.volume 1 x :=
    (continuousOn_id.rpow_const (fun t ht => Or.inl
      (ne_of_gt (pos_interval hx' ht)))).intervalIntegrable
  rw [cut,avg,ite_eq_left hx',he,integral_sub (hi _) (hi _),
    integral_rpow (Or.inl (show -1 < a-1+1/2 by linarith)),
    integral_rpow (Or.inl (show -1 < a-1 by linarith)),
    show a-1+1/2+1=a+1/2 by ring,sub_add_cancel,one_rpow,one_rpow,Real.rpow_add hx',model,
    Real.sqrt_eq_rpow]
  field_simp
  ring

def anchored := profile - fun _ => profile 1

lemma anchored_regular : Regular anchored := profile_regular.sub continuousOn_const

lemma anchored_zero : anchored 1 = 0 := sub_self _

lemma anchored_modulus {u v : ℝ} (hu : 1 ≤ u) (h : u ≤ v) :
    |anchored v - anchored u| ≤ model v - model u := by
  simp only [anchored,Pi.sub_apply,sub_sub_sub_cancel_right,model]
  linarith only [profile_bound hu h]

lemma anchored_cut (ha : 0 < a) (hx : 1 ≤ x) :
    |cut a anchored x| ≤ 144 * √x / a := by
  have hl : 0 ≤ cut a (model+anchored) x := by
    apply cut_nonneg ha (model_regular.add anchored_regular) hx
    · simp [anchored_zero,model]
    intro t u ht hu
    simp only [Pi.add_apply]
    linarith only [(abs_le.mp (anchored_modulus ht hu)).1]
  have hr : 0 ≤ cut a (model-anchored) x := by
    apply cut_nonneg ha (model_regular.sub anchored_regular) hx
    · simp [anchored_zero,model]
    intro t u ht hu
    simp only [Pi.sub_apply]
    linarith only [(abs_le.mp (anchored_modulus ht hu)).2]
  rw [cut_add a model_regular anchored_regular,Pi.add_apply] at hl
  rw [cut_sub a model_regular anchored_regular,Pi.sub_apply] at hr
  have hh : |cut a anchored x| ≤ cut a model x := abs_le.mpr ⟨by linarith,by linarith⟩
  have hx' : 0 < x := by linarith
  refine hh.trans ?_
  rw [cut_model ha hx]
  exact div_le_div₀ (by positivity) (by linarith [show 0 < 1/x^a by positivity]) ha (by linarith)

lemma concentrated (k : ℕ) (hx : 1 ≤ x) :
    |cascade 2 (k+1) profile x| ≤ 9216*√x/2^(k+1) + 512*|profile 1| / √x := by
  have ha : 0 < (2:ℝ)*2^k := by positivity
  have hh : |cascade 2 (k+1) anchored x| ≤ 9216*√x / 2^(k+1) := by
    rw [cascade_last _ _ anchored_regular]
    have ht : ∀ t ∈ Icc 1 x, |cut (2*2^k) anchored t| ≤ 144 * √x / (2*2^k) := by
      intro t hu
      exact (anchored_cut ha hu.1).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2) (by norm_num)) ha.le)
    exact (uniform k (by norm_num) (cut_regular _ anchored_regular) hx (by positivity) ht).trans_eq
      (by rw [pow_succ]; ring)
  have hz := cascade_const (profile 1) k x hx
  rw [← Real.sqrt_eq_rpow] at hz
  have hx' : 0 < x := by linarith
  rw [← le_div_iff₀ (show 0 < √x by positivity)] at hz
  rw [anchored,cascade_sub _ _ profile_regular continuousOn_const,Pi.sub_apply] at hh
  rw [abs_le] at hz hh ⊢
  constructor <;> linarith only [hz,hh]

end
end Quet.Means
