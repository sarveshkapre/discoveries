module

public import PACosts
public import PAMatch

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
namespace Config
variable (p : Config)

def θ := 1 - (1/p.D)^2/16
lemma dist : 0 < 1/p.D ∧ 1/p.D ≤ 1 :=
  ⟨one_div_pos.mpr p.dpos, (div_le_one p.dpos).mpr p.large⟩
lemma theta : 1/2 ≤ p.θ ∧ p.θ < 1 := by
  unfold θ
  have ⟨h,k⟩ := p.dist
  constructor <;> nlinarith
lemma tp : 0 < p.θ := by linarith [p.theta.1]

lemma am (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a*b) ≤ (a+b)/2 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (a-b)]⟩

lemma loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ea : a ≤ 1) (eb : b ≤ 1)
    (hd : ¬ |a-b| < 1/p.D) : √(a*b) ≤ p.θ^2 * ((a+b)/2) := by
  have e := pow_le_pow_left₀ p.dist.1.le (le_of_not_gt hd) 2
  rw [sq_abs] at e
  have g := am a b ha hb
  have f : (1/p.D)^2 ≤ 8*((a+b)/2 - √(a*b)) := by
    have h : (a+b)/2+√(a*b) ≤ 2 := by linarith
    nlinarith only [e,sq_sqrt (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr g)]
  have t : 1-(1/p.D)^2/8 ≤ p.θ^2 := by
    unfold θ
    nlinarith only [sq_nonneg ((1/p.D)^2)]
  nlinarith only [f, mul_le_mul_of_nonneg_right t (show 0 ≤ (a+b)/2 by positivity),
    mul_le_mul_of_nonneg_left (show (a+b)/2 ≤ 1 by linarith) (sq_nonneg (1/p.D))]

def step (a b : ℝ) (j : ℤ) := if |a-b| < 1/p.D then j+1 else j-1

lemma factor (a b : ℝ) (j : ℤ) : p.B ^ (p.step a b j) = p.B^j * p.C a b := by
  unfold step C
  split
  · rw [zpow_add₀ p.pos.ne',zpow_one]
  · rw [sub_eq_add_neg,zpow_add₀ p.pos.ne',zpow_neg,zpow_one]

lemma geom {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ea : a ≤ 1) (eb : b ≤ 1)
    (j : ℤ) : p.θ ^ p.step a b j * √(a*b) ≤ p.θ^j * p.θ * ((a+b)/2) := by
  have hp := p.tp
  have hj := zpow_pos hp j
  unfold step
  split
  · rw [zpow_add₀ hp.ne',zpow_one]
    exact mul_le_mul_of_nonneg_left (am a b ha hb) (by positivity)
  · rename_i e
    rw [sub_eq_add_neg,zpow_add₀ hp.ne',zpow_neg,zpow_one]
    refine le_trans (mul_le_mul_of_nonneg_left (p.loss ha hb ea eb e) (by positivity)) ?_
    field_simp
    exact le_rfl

lemma geom_child {x v t y : Tree} (hx : x ∈ kids t) (hv : v ∈ kids y)
    (j : ℤ) (h : ℕ) :
    p.θ^p.step (w x/w t) (w v/w y) j * p.θ^h * √(w x*w v) ≤
    p.θ^j * p.θ^(h+1) * √(w t*w y)/2 * (w x/w t+w v/w y) := by
  have ht := wp t
  have hy := wp y
  have ax := wp x
  have av := wp v
  have tp' := p.tp
  have e := p.geom (div_nonneg ax.le ht.le) (div_nonneg av.le hy.le)
    ((div_le_one ht).mpr (smaller hx).le) ((div_le_one hy).mpr (smaller hv).le) j
  rw [div_mul_div_comm,Real.sqrt_div (by positivity)] at e
  have he := mul_le_mul_of_nonneg_right e (show 0 ≤ p.θ^h * √(w t*w y) by positivity)
  have r : 0 < √(w t*w y) := by positivity
  rw [pow_succ]
  rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc _ (p.θ^h),
    mul_div_cancel_right₀ _ r.ne'] at he
  linarith only [he]
end Config
end PA
