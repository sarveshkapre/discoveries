module

public import Envelope

@[expose] public section

/-!
The supremum of the finite nested family has a closed algebraic value.
Prepending an integer layer gives a lower bound, then taking scaled limits
removes the finite tie penalty. The upper bound only applies to this family.
-/
namespace NestedCut
open Filter Topology
noncomputable section

lemma prepend (a b : ℕ) (hb : 0 < b) (ls : List ℕ) (hn : 0 < size ls) :
    (gain3 a b:ℝ) + (b:ℝ)^4 * ((evaluate3 ls:ℝ)/(size ls:ℝ)^4) ≤
      bestNested * (3*(2*(a:ℝ)+b)^4) := by
  let ys := ls.map (b * ·)
  let zs := (size ls * a) :: ys
  have hy : size ys = size ls * b := by rw [size_scale, Nat.mul_comm]
  have hz : size zs = size ls * (2*a+b) := by
    unfold zs
    rw [size,hy]; ring
  have hbound := raw_upper zs (by rw [hz]; positivity)
  rw [hz, show evaluate3 zs = gain3 (size ls * a : ℕ) (size ys) + evaluate3 ys by rfl,
      hy, Int.cast_add, show (↑(size ls * (2*a+b) : ℕ) : ℝ) = (size ls:ℝ) * (2*(a:ℝ)+b) by push_cast; try rfl] at hbound
  have hleft := add_le_add (gain_scale (size ls) hn a b) (scale_ge b hb ls)
  have hsum := hleft.trans hbound
  have hp : (0:ℝ) < (size ls:ℝ)^4 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_left_comm ((size ls:ℝ)^4) ((b:ℝ)^4), mul_div_cancel₀ _ hp.ne']
  linarith only [hsum]

lemma integer_envelope (a b : ℕ) (hb : 0 < b) :
    (gain3 a b:ℝ) ≤ 3*bestNested*((2*(a:ℝ)+b)^4-(b:ℝ)^4) := by
  have upper : bestNested ≤ (bestNested * (3*(2*(a:ℝ)+b)^4) - (gain3 a b:ℝ)) /
      (3 * (b:ℝ)^4) := by
    apply csSup_le has_rate
    rintro _ ⟨ls, hn, rfl⟩
    apply (le_div_iff₀ (by positivity : 0 < 3 * (b:ℝ)^4)).mpr
    have h := prepend a b hb ls hn
    rw [show (evaluate3 ls:ℝ)/(3 * (size ls:ℝ)^4) * (3 * (b:ℝ)^4) =
        (b:ℝ)^4 * ((evaluate3 ls:ℝ)/(size ls:ℝ)^4) by ring]
    linarith only [h]
  have h := (le_div_iff₀ (by positivity : 0 < 3 * (b:ℝ)^4)).mp upper
  linarith only [h]

lemma scaled_envelope (a b : ℕ) (hb : 0 < b) (t : ℝ) (ht : 0 < t) :
    G (a/t) (b/t) - 2*((a:ℝ)/t)*(b/t)*(t⁻¹)^2 ≤
      3*bestNested*((2*((a:ℝ)/t)+b/t)^4-((b:ℝ)/t)^4) := by
  have H := integer_envelope a b hb
  rw [gain_ident] at H
  unfold G at *
  apply le_of_mul_le_mul_left _ (show 0 < t^4 by positivity)
  field_simp
  linarith only [H]

theorem real_envelope (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    G a b ≤ 3*bestNested*((2*a+b)^4-b^4) := by
  have A := tendsto_nat_ceil_mul_div_atTop ha
  have B := tendsto_nat_ceil_mul_div_atTop hb.le
  have T : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have V := (A.const_mul 2).add B
  have g : Tendsto (fun t : ℝ => G (↑⌈a*t⌉₊ / t) (↑⌈b*t⌉₊ / t)) atTop (𝓝 (G a b)) := by
    unfold G
    exact (((((V.pow 4).const_mul 9).add (B.mul (V.pow 3))).sub
      (((B.pow 2).const_mul 3).mul (V.pow 2))).add
        (((B.pow 3).const_mul 3).mul V) |>.sub ((B.pow 4).const_mul 10)).div_const 4
  have L := g.sub (((A.const_mul 2).mul B).mul (T.pow 2))
  have R := ((V.pow 4).sub (B.pow 4)).const_mul (3*bestNested)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at L
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact scaled_envelope _ _ (Nat.ceil_pos.mpr (mul_pos hb ht)) t ht

theorem optimum (r : ℝ) (hr : rootPoly r = 0) (lo : 0 < r) (hi : r < 1) :
    bestNested = price r := by
  apply le_antisymm (best_le_price r hr lo.le)
  have gap := exact_gap r ((1-r)/2) r hr
  have lower := real_envelope ((1-r)/2) r (by linarith) lo
  have e : 2*((1-r)/2)+r = 1 := by ring
  rw [e,mul_one,sub_self] at gap
  rw [e] at lower
  have hpow : r^4 < 1 := pow_lt_one₀ lo.le hi (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < 1 - r^4 by linarith)
  linarith only [gap, lower]


theorem unique_nonneg {r s : ℝ} (hr : rootPoly r = 0) (hs : rootPoly s = 0)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) : r = s := by
  have hp : 0 < 3*(r^2+r*s+s^2+r+s+1) := by positivity
  have h : (r-s)*(3*(r^2+r*s+s^2+r+s+1)) = 0 := by
    unfold rootPoly at *
    linear_combination hr - hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')

theorem exists_root : ∃ r : ℝ, r ∈ Set.Icc (25307658654159946227/10^20:ℝ)
    (25307658654159946228/10^20:ℝ) ∧ rootPoly r = 0 := by
  apply intermediate_value_Icc (by norm_num :
    (25307658654159946227/10^20:ℝ) ≤ 25307658654159946228/10^20)
    (show ContinuousOn rootPoly _ by unfold rootPoly; fun_prop)
  constructor <;> norm_num [rootPoly]

theorem algebraic_bound :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 3*r^3 + 3*r^2 + 3*r = 1 ∧
    bestNested = (37-9*r^2)/48 ∧ (37-9*r^2)/48 ≤ 2*lambda3 := by
  obtain ⟨r,⟨a,b⟩,hr⟩ := exists_root
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have h := optimum r hr hr0 hr1
  exact ⟨r,hr0,hr1,sub_eq_zero.mp hr,h,h.ge.trans nested_le_all⟩

theorem tight_bracket :
    (7588243785854181429:ℝ)/10^19 < bestNested ∧
    bestNested < (7588243785854181430:ℝ)/10^19 := by
  obtain ⟨r,⟨a,b⟩,hr⟩ := exists_root
  have hr0 : 0 < r := by linarith
  rw [optimum r hr hr0 (by linarith)]
  unfold price
  have h1 := pow_le_pow_left₀ (by norm_num) a 2
  have h2 := pow_le_pow_left₀ hr0.le b 2
  constructor <;> linarith only [h1,h2]

theorem bits24_gap :
    0 < bestNested - 2*prob rule24 ∧ bestNested - 2*prob rule24 < (36:ℝ)/10^17 := by
  rw [real_probability]
  obtain ⟨a,b⟩ := tight_bracket
  constructor <;> linarith only [a,b]
end
end NestedCut
#print axioms NestedCut.algebraic_bound
#print axioms NestedCut.tight_bracket
#print axioms NestedCut.bits24_gap
