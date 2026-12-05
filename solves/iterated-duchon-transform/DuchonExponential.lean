import DuchonCarry
import DuchonCounts
import DuchonJacobs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Order

namespace DuchonExponential

open PowerSeries Finset Finset.HasAntidiagonal

/-- Includes zero, which mathlib's finite valuation sends to zero. -/
private def atLeast (p : ℕ) (v : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ v ≤ padicValRat p x

private theorem atLeast_add {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : atLeast p v x) (hy : atLeast p v y) : atLeast p v (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem atLeast_mul {p : ℕ} [Fact p.Prime] {u v : ℤ} {x y : ℚ}
    (hx : atLeast p u x) (hy : atLeast p v y) : atLeast p (u+v) (x*y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero _)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add hx hy)

private theorem atLeast_mono {p : ℕ} {u v : ℤ} {x : ℚ}
    (h : u ≤ v) (hx : atLeast p v x) : atLeast p u x :=
  hx.imp_right (h.trans ·)

private theorem atLeast_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {v : ℤ}
    (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, atLeast p v (f i)) :
    atLeast p v (∑ i ∈ s, f i) := by
  induction s using cons_induction with
  | empty => simp [atLeast]
  | cons i s hi ih =>
    rw [sum_cons]
    exact atLeast_add (h i (mem_cons_self _ _))
      (ih (fun j hj => h j (mem_cons_of_mem hj)))

private theorem atLeast_prod {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, atLeast p 0 (f i)) :
    atLeast p 0 (∏ i ∈ s, f i) := by
  induction s using cons_induction with
  | empty => simp [atLeast]
  | cons i s hi ih =>
    rw [prod_cons]
    have hmul := atLeast_mul (h i (mem_cons_self _ _))
      (ih (fun j hj => h j (mem_cons_of_mem hj)))
    simpa only [add_zero] using hmul

/-- The literal Bizley logarithm for the slope two-thirds, with degree zero set to zero. -/
def bizleyLog : PowerSeries ℚ :=
  mk fun j => (DuchonCarry.weight 3 2 j : ℚ) / (5*(j : ℚ))

theorem bizleyLog_constant : constantCoeff bizleyLog = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [bizleyLog]

private theorem small_denominator_value {p j : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hj : 0 < j) (hjp : j < p) :
    padicValRat p (5*(j : ℚ)) = 0 := by
  have hndvd : ¬ p ∣ 5*j := by
    intro h
    rcases hp.out.dvd_mul.mp h with h | h
    · exact (not_le_of_gt (by omega : 5 < p)) (Nat.le_of_dvd (by decide) h)
    · exact (not_le_of_gt hjp) (Nat.le_of_dvd hj h)
  have hz : padicValNat p (5*j) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  have heq : (5*(j : ℚ)) = ((5*j : ℕ) : ℚ) := by push_cast; rfl
  rw [heq, padicValRat.of_nat, hz]
  rfl

private theorem log_small {p j : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hj : j < p) : atLeast p 0 (coeff j bizleyLog) := by
  by_cases hz : j = 0
  · simp [hz, coeff_zero_eq_constantCoeff, bizleyLog_constant, atLeast]
  · right
    simp only [bizleyLog, coeff_mk]
    have hwt : (DuchonCarry.weight 3 2 j : ℚ) ≠ 0 := by
      norm_cast
      exact Nat.choose_ne_zero (Nat.mul_le_mul_right _ (by decide))
    rw [padicValRat.div hwt (by positivity), small_denominator_value hp7 (by omega) hj, sub_zero]
    exact zero_le_padicValRat_of_nat _

private theorem coeff_log_pow_integral {p k : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hk : 2 ≤ k) : atLeast p 0 (coeff p (bizleyLog^k)) := by
  rw [coeff_pow]
  apply atLeast_sum
  intro c hc
  have hsum := (mem_finsuppAntidiag.mp hc).1
  by_cases hzero : ∃ i ∈ range k, c i = 0
  · obtain ⟨i,hi,hi0⟩ := hzero
    left
    apply Finset.prod_eq_zero hi
    rw [hi0, coeff_zero_eq_constantCoeff, bizleyLog_constant]
  · apply atLeast_prod
    intro i hi
    let j := if i=0 then 1 else 0
    have hj : j ∈ range k := by
      unfold j
      split <;> apply mem_range.mpr <;> omega
    have hji : j ≠ i := by unfold j; split <;> omega
    have hj_ne : c j ≠ 0 := fun hn => hzero ⟨j,hj,hn⟩
    have hbound : c j ≤ ∑ a ∈ (range k).erase i, c a :=
      single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_erase.mpr ⟨hji,hj⟩)
    have heq := sum_erase_add (range k) (fun a => c a) hi
    rw [hsum] at heq
    exact log_small hp7 (by omega)

private theorem log_pair {p x y : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hxy : x+y=p) : atLeast p 1 (coeff x bizleyLog * coeff y bizleyLog) := by
  by_cases hx : x=0
  · simp [hx, coeff_zero_eq_constantCoeff, bizleyLog_constant, atLeast]
  by_cases hy : y=0
  · simp [hy, coeff_zero_eq_constantCoeff, bizleyLog_constant, atLeast]
  have hbound (z : ℕ) (hz : z < p) (hz0 : 0 < z) : ¬ p ∣ z :=
    fun h => (not_le_of_gt hz) (Nat.le_of_dvd hz0 h)
  have hc3 := hp.out.coprime_iff_not_dvd.mpr (hbound 3 (by omega) (by decide))
  have hc2 := hp.out.coprime_iff_not_dvd.mpr (hbound 2 (by omega) (by decide))
  have hdvd := DuchonCarry.complementary_weight_dvd (x := x) (y := y) hp.out hc3 hc2
    (hxy.symm ▸ dvd_rfl) (hbound x (by omega) (by omega))
  have hwt (n : ℕ) : DuchonCarry.weight 3 2 n ≠ 0 :=
    Nat.choose_ne_zero (Nat.mul_le_mul_right _ (by decide))
  have hwt_cast : ((DuchonCarry.weight 3 2 x * DuchonCarry.weight 3 2 y : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (hwt x) (hwt y)
  right
  simp only [bizleyLog, coeff_mk]
  rw [div_mul_div_comm, ← Nat.cast_mul, padicValRat.div hwt_cast (by positivity),
    padicValRat.of_nat,
    padicValRat.mul (by positivity) (by positivity),
    small_denominator_value hp7 (by omega : 0 < x) (by omega : x < p),
    small_denominator_value hp7 (by omega : 0 < y) (by omega : y < p), add_zero, sub_zero]
  exact_mod_cast one_le_padicValNat_of_dvd (mul_ne_zero (hwt x) (hwt y)) hdvd

private theorem coeff_log_square {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    atLeast p 1 (coeff p (bizleyLog^2)) := by
  rw [pow_two, coeff_mul]
  apply atLeast_sum
  rintro ⟨x,y⟩ h
  exact log_pair hp7 (mem_antidiagonal.mp h)

theorem exp_coeff_sum {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

private theorem high_exp_term {p k : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hk : 3 ≤ k) (hkp : k ≤ p) :
    atLeast p 3 ((1 / (k.factorial : ℚ)) * coeff p ((C (p : ℚ)*bizleyLog)^k)) := by
  rw [mul_pow, ← map_pow, coeff_C_mul, ← mul_assoc]
  have hv : atLeast p 3 (1 / (k.factorial : ℚ) * (p : ℚ)^k) := by
    right
    rw [one_div, padicValRat.mul (inv_ne_zero (by positivity)) (by positivity),
      padicValRat.inv, padicValRat.of_nat, padicValRat.pow, padicValRat.self hp.out.one_lt,
      mul_one]
    by_cases h : k=p
    · subst k
      have hval : padicValNat p p.factorial = 1 := by
        simpa using (padicValNat_factorial_mul (p := p) 1)
      omega
    · rw [padicValNat.eq_zero_of_not_dvd (fun h' => (by omega : ¬ p ≤ k) ((hp.out.dvd_factorial).1 h'))]
      omega
  simpa only [add_zero] using
    atLeast_mul hv (coeff_log_pow_integral hp7 (by omega : 2 ≤ k))

private theorem quadratic_exp_term {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) :
    atLeast p 3 ((1 / ((2:ℕ).factorial : ℚ)) *
      coeff p ((C (p : ℚ)*bizleyLog)^2)) := by
  rw [mul_pow, ← map_pow, coeff_C_mul, ← mul_assoc]
  have hv : atLeast p 2 (1 / ((2:ℕ).factorial : ℚ) * (p : ℚ)^2) := by
    right
    rw [one_div, padicValRat.mul (inv_ne_zero (by positivity)) (by positivity),
      padicValRat.inv, padicValRat.of_nat, padicValRat.pow, padicValRat.self hp.out.one_lt,
      mul_one, padicValNat.eq_zero_of_not_dvd
        (fun h' => (by omega : ¬ p ≤ 2) ((hp.out.dvd_factorial).1 h'))]
    norm_num
  exact atLeast_mul hv (coeff_log_square hp7)

private theorem linear_exp_term {p : ℕ} (hp : 0 < p) :
    (1 / ((1:ℕ).factorial : ℚ)) * coeff p ((C (p : ℚ)*bizleyLog)^1) =
      (DuchonCarry.weight 3 2 p : ℚ)/5 := by
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one,
    coeff_C_mul, bizleyLog, coeff_mk]
  field_simp

theorem prime_coefficient_error {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) :
    atLeast p 3 (coeff p ((exp ℚ).subst (C (p : ℚ)*bizleyLog)) -
      (DuchonCarry.weight 3 2 p : ℚ)/5) := by
  have hc : constantCoeff (C (p : ℚ)*bizleyLog) = 0 := by simp [bizleyLog_constant]
  have hi : 1 ∈ range (p+1) := mem_range.mpr (by omega)
  rw [exp_coeff_sum hc, ← sum_erase_add _ _ hi, linear_exp_term hp.out.pos, add_sub_cancel_right]
  apply atLeast_sum
  intro k hk
  have hk₁ := (mem_erase.mp hk).1
  have hkp := mem_range.mp (mem_erase.mp hk).2
  rcases k with _ | k
  · simp [atLeast, coeff_one, hp.out.ne_zero]
  rcases k with _ | k
  · exact (hk₁ rfl).elim
  rcases k with _ | k
  · exact quadratic_exp_term hp7
  · exact high_exp_term hp7 (by omega) (by omega)

private theorem scaled_exponential (n : ℕ) :
    ((exp ℚ).subst bizleyLog)^n = (exp ℚ).subst (C (n : ℚ) * bizleyLog) := by
  have hl := HasSubst.of_constantCoeff_zero' bizleyLog_constant
  have hscaled := HasSubst.of_constantCoeff_zero'
    (show constantCoeff (C (n : ℚ)*bizleyLog) = 0 by simp [bizleyLog_constant])
  rw [← subst_pow hl, exp_pow_eq_rescale_exp]
  ext k
  rw [coeff_subst' hl, coeff_subst' hscaled]
  apply finsum_congr
  intro j
  rw [coeff_rescale, mul_pow, ← map_pow, coeff_C_mul]
  simp only [smul_eq_mul]
  ring

private theorem atLeast_int_iff {p k : ℕ} [Fact p.Prime] (x : ℤ) :
    atLeast p k (x : ℚ) ↔ (p : ℤ)^k ∣ x := by
  rw [padicValInt_dvd_iff, atLeast, padicValRat.of_int, Int.cast_eq_zero]
  norm_cast

private theorem linear_correction {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) :
    atLeast p 3 ((DuchonCarry.weight 3 2 p : ℚ)/5-2) := by
  have hnat : DuchonCarry.weight 3 2 p ≡ 10 [MOD p^3] := by
    have hw : DuchonCarry.weight 3 2 p = (p*3+p*2).choose (p*3) := by
      unfold DuchonCarry.weight
      congr 1 <;> ring
    rw [hw]
    exact DuchonJacobs.choose_mod_cube hp.out (by omega) 3 2
  have hint : (p : ℤ)^3 ∣ (DuchonCarry.weight 3 2 p : ℤ)-10 := by
    have h := Int.natCast_modEq_iff.mpr hnat.symm
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.dvd
  have hd := (atLeast_int_iff (p := p) (k := 3) _).2 hint
  have hunit : atLeast p 0 ((5 : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv]
    change 0 ≤ -padicValRat p ((5 : ℕ) : ℚ)
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      (fun hp5 => (by omega : ¬ p ≤ 5) (Nat.le_of_dvd (by decide) hp5))]
    norm_num
  have hh := atLeast_mul hd hunit
  rw [add_zero, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hh
  convert hh using 1 <;> ring

open OMA.S_oeis_a060941 (A b duchon)
open scoped Int

/-- Once the path enumeration identity is installed, the prime-level
catalog theorem follows with no additional arithmetic assumptions. -/
theorem prime_congruence_of_bizley
    (hBizley : map (Int.castRingHom ℚ) A = (exp ℚ).subst bizleyLog) :
    ∀ p : ℕ, p.Prime → 7 ≤ p → b p ≡ b 1 [ZMOD (p : ℤ)^3] := by
  intro p hp hp7
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : (b p : ℚ) = coeff p ((exp ℚ).subst (C (p : ℚ)*bizleyLog)) := by
    rw [← scaled_exponential, ← hBizley, ← map_pow, coeff_map]
    rfl
  have h1 : b 1 = 2 := by
    rw [b, pow_one, A, coeff_mk, DuchonCounts.firstSeven 1 (by decide)]
    decide
  have h := atLeast_add (prime_coefficient_error hp7) (linear_correction hp7)
  have hlast : atLeast p 3 ((b p : ℚ) - 2) := by
    rw [hcast]
    convert h using 1
    ring
  have hlast' : atLeast p 3 ((b p - b 1 : ℤ) : ℚ) := by
    simpa only [Int.cast_sub, h1, Int.cast_ofNat] using hlast
  exact (Int.modEq_iff_dvd.mpr ((atLeast_int_iff (p := p) (k := 3) _).mp hlast')).symm

#print axioms prime_coefficient_error
#print axioms prime_congruence_of_bizley

end DuchonExponential
