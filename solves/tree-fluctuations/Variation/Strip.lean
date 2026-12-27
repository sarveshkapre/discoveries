import Variation.Charge

/-!
# The narrow strip around equal sizes

A child of very small relative size has little power mass. Above
a fixed cutoff, uniform grid points inside a narrow interval have
small total mass, irrespective of where the interval is centered.
-/

noncomputable section
namespace Variation.Gap
open Finset Real

def strip (m : ℕ) (x d : ℝ) := (Ico 1 m).filter fun j : ℕ => |x-(j:ℝ)/m| ≤ d

theorem strip_card {m : ℕ} {x d : ℝ} (hm : 0 < m) (h : 1 ≤ d*m) :
    ((strip m x d).card:ℝ) ≤ 3*d*m := by
  by_cases e : (strip m x d).Nonempty
  · let l := (strip m x d).min' e
    let u := (strip m x d).max' e
    have g : strip m x d ⊆ Icc l u :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    have w := card_le_card g
    have hl := (mem_filter.mp (min'_mem _ e)).2
    have hu := (mem_filter.mp (max'_mem _ e)).2
    have h₁ : (u:ℝ)/m - (l:ℝ)/m ≤ 2*d := by
      have l' : |x-(l:ℝ)/m| ≤ d := hl
      have u' : |x-(u:ℝ)/m| ≤ d := hu
      linarith [(abs_le.mp l').2, (abs_le.mp u').1]
    rw [← sub_div,div_le_iff₀ (by positivity)] at h₁
    rw [Nat.card_Icc] at w
    have le : l ≤ u := min'_le _ _ (max'_mem _ e)
    have z : (↑(strip m x d).card:ℝ) + l ≤ (u:ℝ) + 1 := by
      exact_mod_cast (show (strip m x d).card + l ≤ u+1 by omega)
    linarith
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]
  linarith

/-- A geometric penalty for dissimilar branch sizes. -/
def affinity (x y : ℝ) := √(x*y) / ((x+y)/2)

theorem affinity_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ affinity x y := by unfold affinity; positivity

theorem affinity_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    affinity x y ≤ 1 := by
  rw [affinity, div_le_one (by positivity), sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg (x-y)]⟩

theorem affinity_gap {d x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ux : x ≤ 1) (uy : y ≤ 1) (hd : d < |x-y|) (pd : 0 < d) :
    affinity x y ≤ 1-d^2/8 := by
  have key : d^2 ≤ (x-y)^2 :=
    (pow_le_pow_left₀ pd.le hd.le 2).trans_eq (sq_abs _)
  have w : 0 ≤ 1-affinity x y := sub_nonneg.mpr (affinity_le hx hy)
  have s : 0 ≤ 1-(affinity x y)^2 := by
    nlinarith [affinity_nonneg hx.le hy.le,affinity_le hx hy]
  have t : affinity x y ^ 2 * ((x+y)/2)^2 = x*y := by
    rw [affinity,div_pow,div_mul_cancel₀ _ (by positivity),sq_sqrt (by positivity)]
  have h : ((x+y)/2)^2 ≤ 1 := by nlinarith
  have v := mul_le_of_le_one_right s h
  nlinarith [sq_nonneg (1-affinity x y)]

def cutoff : ℝ := (1/512:ℝ)^8
def narrow : ℝ := cutoff / 192

theorem cutoff_pos : 0 < cutoff := by unfold cutoff; positivity

theorem narrow_pos : 0 < narrow := by unfold narrow; exact div_pos cutoff_pos (by norm_num)

theorem small_size {m j : ℕ} (hm : 0 < m) (hj : (j:ℝ)/m ≤ cutoff) :
    share (1/4) j m ≤ (1/512)*share (1/8) j m := by
  have v : ((j:ℝ)/m)^(1/8:ℝ) ≤ 1/512 := by
    refine (rpow_le_rpow (by positivity) hj (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
    rw [cutoff,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/512)]
    norm_num
  have : (1/4:ℝ) = 1/8+1/8 := by norm_num
  by_cases e : j = 0
  · simp [share,e]
  rw [share,share,this,rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_right v (by positivity)

end Variation.Gap
