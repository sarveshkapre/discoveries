import Variation.Angular

/-!
# Putting the angular estimate on the correct scale

At moment p=q+1 use the potential (nm)^(q/2+1/4).
A branch contributes its two quarter-powers times affinity^q.
The marked-child identity supplies the factors 1/i and 1/j.
-/

noncomputable section
namespace Variation.Gap
open Real

def exponent (q : ℕ) := (1/4:ℝ) + (1/2)*(q:ℝ)

def scale (q n m : ℕ) := ((n:ℝ)*m)^(exponent q)

variable {n m i j : ℕ}

theorem scale_pos (q : ℕ) (hn : 0 < n) (hm : 0 < m) :
    0 < scale q n m := by unfold scale; positivity

theorem scale_ge (q : ℕ) (hn : 0 < n) (hm : 0 < m) :
    1 ≤ scale q n m := by
  have w : (1:ℝ) ≤ (n:ℝ)*m := by exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos hn hm)
  exact one_le_rpow w (by unfold exponent; positivity)

theorem unit_cost (q : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x*y)^(exponent q) / ((x+y)/2)^q =
      x^(1/4:ℝ) * (y^(1/4:ℝ) * affinity x y ^ q) := by
  rw [exponent,rpow_add (by positivity),rpow_mul_natCast (by positivity),
    mul_rpow hx.le hy.le,← sqrt_eq_rpow,affinity,div_pow (√(x*y)),mul_div_assoc,mul_assoc]

theorem scale_cost (q : ℕ) (hn : 0 < n) (hm : 0 < m) (hi : 0 < i) (hj : 0 < j) :
    scale q i j / price n m i j ^ q =
      scale q n m * (share (1/4) i n * angular q m ((i:ℝ)/n) j) := by
  have e : scale q i j =
      scale q n m * (((i:ℝ)/n)*((j:ℝ)/m))^(exponent q) := by
    rw [scale,scale,← mul_rpow (by positivity) (by positivity),
      show ((n:ℝ)*m)*(((i:ℝ)/n)*((j:ℝ)/m)) = (i:ℝ)*j by field_simp]
  rw [e,mul_div_assoc,price,unit_cost _ (by positivity) (by positivity)]
  rfl

theorem root_cost (q : ℕ) (hn : 0 < n) (hm : 0 < m) :
    1 / price n m 1 1 ^ q ≤ scale q n m := by
  have e := scale_cost q hn hm (i := 1) (j := 1) (by decide) (by decide)
  rw [show scale q 1 1 = 1 by simp [scale]] at e
  rw [e]
  apply mul_le_of_le_one_right (scale_pos q hn hm).le
  have x := share_le (by norm_num : (0:ℝ) ≤ 1/4) (show 1 ≤ n from hn) hn
  have y := share_le (by norm_num : (0:ℝ) ≤ 1/4) (show 1 ≤ m from hm) hm
  have v : 0 < ((1:ℕ):ℝ)/n := by positivity
  have w : 0 < ((1:ℕ):ℝ)/m := by positivity
  exact (mul_le_of_le_one_right (share_nonneg _ _ _)
    ((mul_le_of_le_one_right (share_nonneg _ _ _)
      (pow_le_one₀ (affinity_nonneg v.le w.le) (affinity_le v w))).trans y)).trans x

theorem scale_contract {q : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 1 ≤ narrow*m)
    (hq : Damped q) {C : ℝ} (hc : 0 ≤ C)
    (ih : ∀ i j, 0 < i → 0 < j → i < n → j < m →
      moment R (q+1) i j ≤ C * scale q i j) :
    moment R (q+1) n m ≤ scale q n m + C * scale q n m * (1/4) := by
  refine (grid hn hm q).trans (add_le_add (root_cost _ hn hm) ?_)
  have b := mul_le_mul_of_nonneg_left (grid_bound hn hm h hq)
    (mul_nonneg hc (scale_pos q hn hm).le)
  rw [← mass_mul] at b
  refine le_trans (mass_mono fun i hi hin => ?_) b
  rw [← mass_mul]
  refine mass_mono fun j hj hjm => ?_
  refine (div_le_div_of_nonneg_right (ih i j hi hj hin hjm)
    (pow_nonneg (price_pos hn hm hi hj).le q)).trans_eq ?_
  rw [mul_div_assoc,scale_cost q hn hm hi hj,mul_assoc]

end Variation.Gap
