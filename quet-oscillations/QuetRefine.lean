module

public import QuetRule

@[expose] public section

/-!
# The first correction at the moving upper endpoint

For a block a(p)+j the displacement p−√(2n) is asymptotic to b√p.
The second variation of the cubic and the first variation of the leading
transported power each give −p²/18. Every other power costs only O(p^(7/4))
in total. All constants here are deliberately coarse.
-/

namespace Quet
open Real Filter Topology Finset
noncomputable section

def fourth (p : ℕ) : ℝ := √(√p)
def budget (p : ℕ) : ℝ := (p:ℝ) * √p * fourth p

lemma fourth_sq (p : ℕ) : fourth p ^ 2 = √p := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma fourth_pos (p : ℕ) : 0 ≤ fourth p := Real.sqrt_nonneg _
lemma fourth_ge {p : ℕ} (hp : (1:ℝ) ≤ p) : 1 ≤ fourth p :=
  Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hp)

lemma budget_large {p : ℕ} (hp : (1:ℝ) ≤ p) : (p:ℝ) * √p ≤ budget p :=
  le_mul_of_one_le_right (by positivity) (fourth_ge hp)

lemma budget_pos (p : ℕ) : 0 ≤ budget p := mul_nonneg (by positivity) (fourth_pos p)

lemma budget_mul (p : ℕ) : budget p * fourth p = (p:ℝ)^2 := by
  unfold budget
  rw [mul_assoc,← sq,fourth_sq,mul_assoc,← sq,Real.sq_sqrt (by positivity),sq]

lemma fourth_rpow (p : ℕ) : (p:ℝ)^(5/4:ℝ) = (p:ℝ)*fourth p := by
  rw [fourth,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : (0:ℝ) ≤ p),
    show (5/4:ℝ) = (1/2)*(1/2)+1 by norm_num, Real.rpow_add_of_nonneg (by positivity)
      (by norm_num) (by norm_num), Real.rpow_one,mul_comm]

lemma leading_range : 0 < coeff 0 ∧ coeff 0 ≤ 1 := by
  rw [coeff]
  constructor
  · positivity
  have h : √(2:ℝ) ≤ 3 := by norm_num [Real.sqrt_le_iff]
  linarith

lemma leading_sq : coeff 0 ^ 2 = 2/9 := by
  rw [coeff,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

namespace Block
variable {n p j : ℕ} (h : Block n p j)
include h

lemma motion_sq : ((p:ℝ)-root n)^2 ≤ 49*p := by
  have hh := sq_le_sq.mpr (show |(p : ℝ) - root n| ≤ |7 * √p| from
    h.index_error.trans (le_abs_self _))
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]

lemma motion : |(p:ℝ)-root n-coeff 0*√p| ≤ 710*fourth p := by
  have hp := h.one_le
  have hl : |gap p - coeff 0*((p:ℝ)*√p)| ≤ 676*((p:ℝ)*fourth p) := by
    have ht := pointwise_expansion 1 h.positive
    rw [show (1:ℕ) = 0+1 by rfl,residual_succ,residual_zero,term,exponent_zero,
      three_halves_eq _ (by positivity),show (0:ℕ)+1=1 by rfl,exp_one,fourth_rpow] at ht
    norm_num [errorConstant] at ht
    exact ht
  have ho := h.change_of_variable
  rw [← twice_gap] at ho
  have e : ((p:ℝ)-root n)^2 = 2*p*((p:ℝ)-root n)-2*gap p+2*j := by
    linarith only [ho]
  have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (fourth_ge hp)
  rw [abs_le] at hl ⊢
  have hs := h.motion_sq
  have hs' := sq_nonneg ((p:ℝ)-root n)
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by linarith)
    linarith only [hl,e,h.offset_le,hs',hh,Nat.cast_nonneg (α := ℝ) p]
  · apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by linarith)
    linarith only [hl,e,hs,hh,Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) p]

lemma cubic_variation :
    |((p:ℝ)-root n)^2 * (p+2*root n)/12 - (p:ℝ)^2/18| ≤ 1600*budget p := by
  have hs := Real.sqrt_nonneg (p:ℝ)
  have hx : |(p:ℝ)-root n+coeff 0*√p| ≤ 8*√p := by
    have hx1 := h.index_error
    have hx2 := mul_le_mul_of_nonneg_right leading_range.2 hs
    have hx3 := mul_nonneg leading_range.1.le hs
    rw [abs_le] at hx1 ⊢
    constructor <;> linarith only [hx1,hx2,hx3,hs]
  have hz := mul_le_mul_of_nonneg_left
    (mul_le_mul h.motion hx (abs_nonneg _) (mul_nonneg (by norm_num) (fourth_pos p)))
    (Nat.cast_nonneg (α := ℝ) p)
  rw [← abs_mul,mul_comm (_ - _) (_ + _), ← sq_sub_sq,mul_pow,leading_sq,Real.sq_sqrt (by positivity)] at hz
  have hy := mul_le_mul h.motion_sq h.index_error (abs_nonneg _) (by positivity)
  have hm := budget_large h.one_le
  have he : |((p:ℝ)-root n)^2 * ((p:ℝ)-root n)| ≤ 343 * budget p := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    linarith only [hy,hm]
  have hw : |(p:ℝ)*(((p:ℝ)-root n)^2 - 2/9*p)| ≤ 5680*budget p := by
    rw [abs_mul,Nat.abs_cast,budget]
    linarith only [hz]
  rw [abs_le] at he hw ⊢
  constructor <;> linarith only [he,hw,budget_pos p]

lemma sqrt_motion : |√p - √(root n)| ≤ 7 := by
  have hp := h.one_le
  have hh : 0 < √(p:ℝ) := Real.sqrt_pos.mpr (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < √(p:ℝ) + √(root n) by positivity)
  rw [← abs_of_pos (show 0 < √(p:ℝ) + √(root n) by positivity),← abs_mul,
    mul_comm (_ - _) (_ + _), ← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (root_nonneg n),
    abs_of_pos (show 0 < √(p:ℝ) + √(root n) by positivity)]
  linarith only [h.index_error,Real.sqrt_nonneg (root n)]

/-- An exact factorization avoids a second differentiability requirement at zero. -/
lemma five_halves_variation :
    |(p:ℝ)^(5/2:ℝ) - root n^(5/2:ℝ) - 5/2 * coeff 0 * (p:ℝ)^2| ≤ 3000 * budget p := by
  let A := √(p:ℝ)
  let B := √(root n)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hap : A^2 = (p:ℝ) := Real.sq_sqrt (by positivity)
  have hbn : B^2 = root n := Real.sq_sqrt (root_nonneg n)
  have hba : B ≤ 2*A := by nlinarith only [hap,hbn,h.root_le,ha,hb]
  have h2 : (A-B)^2 ≤ 49 := by
    have ht : |A-B| ≤ 7 := h.sqrt_motion
    nlinarith only [abs_le.mp ht]
  have h3 : 3*A^3+6*A^2*B+4*A*B^2+2*B^3 ≤ 47*A^3 := by
    have t := mul_le_mul_of_nonneg_left hba (sq_nonneg A)
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba 2) ha
    linarith only [t,u,pow_le_pow_left₀ hb hba 3]
  have h4 := mul_le_mul h2 h3 (by positivity) (by norm_num)
  have hl : 0 ≤ (A-B)^2*(3*A^3+6*A^2*B+4*A*B^2+2*B^3) := by positivity
  have hp3 : A^3 = (p:ℝ)*√p := by rw [pow_succ,hap]
  have ht : |(p:ℝ)*√p*((p:ℝ)-root n-coeff 0*√p)| ≤ 710*budget p := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ p * √p),budget]
    linarith only [mul_le_mul_of_nonneg_left h.motion (by positivity : (0:ℝ) ≤ p*√p)]
  have hf (x : ℝ) (hx : 0 ≤ x) : x^(5/2:ℝ) = (√x)^5 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx]
    norm_num
  have hid : 2*(A^5-B^5)-5*A^3*((p:ℝ)-root n) =
      -(A-B)^2*(3*A^3+6*A^2*B+4*A*B^2+2*B^3) := by
    rw [← hap,← hbn]
    ring
  rw [hp3] at h4 hid hl
  rw [hf _ (by positivity),hf _ (root_nonneg n)]
  have he : (p:ℝ)*√p*(coeff 0*√p) = coeff 0*(p:ℝ)^2 := by
    linear_combination (p:ℝ)*coeff 0 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [h4,hl,hid,ht,he,budget_large h.one_le,budget_pos p]

lemma power_split (k : ℕ) :
    |transfer (term k) p - term (k+1) n - coeff k * response (exponent k) *
        ((p:ℝ)^(exponent k + 1) - root n^(exponent k + 1))| ≤
      |coeff k| * ((p:ℝ)*√p) := by
  have hp := h.one_le
  have hp' : 0 < (p:ℝ) := by linarith
  have hs : 0 < exponent k := by linarith [exponent_gt k]
  have hx := partialSum_rpow_bound hs p
  have hz : (p:ℝ)^exponent k ≤ (p:ℝ)*√p :=
    (Real.rpow_le_rpow_of_exponent_le hp (exponent_le k)).trans_eq
      (three_halves_eq _ hp'.le)
  have hv := mul_le_mul_of_nonneg_left (hx.trans hz) (abs_nonneg (coeff k))
  rw [← abs_mul] at hv
  refine le_trans ?_ hv
  apply le_of_eq
  congr 1
  unfold term
  rw [transfer_smul (coeff k) (fun i => (i : ℝ) ^ exponent k), coeff.eq_2 k,
    exponent_succ, root_rpow,transfer,response,Real.rpow_add_one hp'.ne']
  ring

lemma first_power_variation :
    |transfer (term 0) p - term 1 n + (p:ℝ)^2/18| ≤ 301*budget p := by
  have ht := h.power_split 0
  rw [exponent_zero,show (3/2:ℝ)+1=5/2 by norm_num,show response (3/2) = -(1/10) by
    norm_num [response],abs_of_pos leading_range.1] at ht
  have hp := (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ p*√p) leading_range.2).trans
    (budget_large h.one_le)
  have hu := mul_le_mul leading_range.2 h.five_halves_variation (abs_nonneg _) one_pos.le
  rw [← abs_of_pos leading_range.1, ← abs_mul,abs_of_pos leading_range.1] at hu
  have he := congrArg (fun t => t*(p:ℝ)^2) leading_sq
  rw [abs_le] at ht hu ⊢
  constructor <;> linarith only [ht,hu,hp,he]

lemma later_power_variation (k : ℕ) :
    |transfer (term (k+1)) p - term (k+1+1) n| ≤
      |coeff (k+1)| * (10 * budget p) := by
  let s := exponent (k+1)
  have hs : 1 < s := exponent_gt _
  have ht : s ≤ 5/4 := by
    rw [show s = lowerOrder (exponent k) from exponent_succ _, lowerOrder]
    linarith [exponent_le k]
  have hp := h.one_le
  have h2 : (2 * (p : ℝ)) ^ s ≤ 4 * (p * fourth p) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show s ≤ (2:ℝ) by linarith)).trans (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le hp ht).trans_eq (fourth_rpow p)
  have he : |(p : ℝ) ^ (s + 1) - root n ^ (s + 1)| ≤ 84 * budget p := by
    calc
      _ ≤ |(p : ℝ) - root n| * (2 * (p : ℝ)) ^ s * (s + 1) :=
        rpow_change_bound (by linarith) (by positivity) (root_nonneg n) (by linarith) h.root_le
      _ ≤ 7 * √(p : ℝ) * (4 * (p * fourth p)) * 3 :=
        mul_le_mul (mul_le_mul h.index_error h2 (by positivity) (by positivity))
          (by linarith) (by positivity) (by have := fourth_pos p; positivity)
      _ = 84 * budget p := by unfold budget; ring
  have hr : |response s| ≤ 1 / 10 := by
    obtain ⟨hl, hu⟩ := response_range hs (by linarith)
    rw [abs_of_neg hu]
    linarith
  have hz := h.power_split (k+1)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hr he (abs_nonneg _) (by norm_num))
    (abs_nonneg (coeff (k+1)))
  rw [← abs_mul,← abs_mul] at hu
  have hh := mul_le_mul_of_nonneg_left (budget_large hp) (abs_nonneg (coeff (k+1)))
  have hn := mul_nonneg (abs_nonneg (coeff (k+1))) (budget_pos p)
  unfold s at hu
  rw [abs_le] at hz hu ⊢
  constructor <;> linarith only [hz,hu,hh,hn]

/-- Exact phase polynomial, with an error smaller than p² uniformly on the block. -/
theorem refined_transfer :
    |remainder n - transfer remainder p -
      ((-(p:ℝ)*j + lagEnergy p + (j:ℝ)^2)/2 - (p:ℝ)^2/9)| ≤ 2000*budget p := by
  let d := ((-(p:ℝ)*j + lagEnergy p + (j:ℝ)^2)/2 - (p:ℝ)^2/9)
  have ht (r : ℕ) : transfer (residual (r+1)) p =
      transfer (residual r) p - transfer (term r) p := by
    rw [show residual (r+1) = fun i => residual r i - term r i from funext (residual_succ r),
      transfer_sub]
  have he (r : ℕ) :
      |residual (r+1+1) n - transfer (residual (r+1)) p - d| ≤
      (1902 + 10 * ∑ k ∈ range (r+1), |coeff k|) * budget p := by
    induction r with
    | zero =>
      rw [residual_succ, residual_succ,residual_zero,ht,show residual 0 = gap from
        funext residual_zero, term_zero]
      have hi := h.transfer_identity
      have hc := h.cubic_variation
      have hf := h.first_power_variation
      have hb := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p)
        (Real.one_le_sqrt.mpr h.one_le)).trans (budget_large h.one_le)
      have hz : 0 ≤ (∑ k ∈ range (0+1), |coeff k|)*budget p :=
        mul_nonneg (by positivity) (budget_pos p)
      unfold d
      rw [abs_le] at hc hf ⊢
      constructor <;> linarith only [hi,hc,hf,hb,h.one_le,hz]
    | succ r ih =>
      rw [residual_succ (r+1+1),ht (r+1),sum_range_succ _ (r+1)]
      have hu := h.later_power_variation r
      rw [abs_le] at hu ih ⊢
      constructor <;> linarith only [hu,ih]
  have hn := (residual_limit n).comp (tendsto_add_atTop_nat 1) |>.comp (tendsto_add_atTop_nat 1)
  have hp := (transfer_limit p).comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (((hn.sub hp).sub_const d).abs)
  exact Eventually.of_forall (fun r => (he r).trans (mul_le_mul_of_nonneg_right
    (by linarith [coeff_mass_le (r+1)]) (budget_pos p)))

end Block
end
end Quet
