import TernaryProducts
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order

namespace DeBruijnTernary

open PowerSeries Finset
open scoped Nat PowerSeries
open PowerSeries.derivative

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Exponentiation of a rational power series with zero constant coefficient. -/
noncomputable abbrev formalExp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst f

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (formalExp f) =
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

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ (formalExp f) = derivative ℚ f * formalExp f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    formalExp (f+g) = formalExp f * formalExp g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

def lowAlpha (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if 3^r ∣ j then 0 else alpha c r j

def lowBeta (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if 3^r ∣ j then 0 else beta c r j

theorem low_exp_congruence {c r D : ℕ} (hc : c ≠ 0) (hD : 3^r ∣ D) :
    valGE ((padicValNat 3 c : ℤ) + 3*r)
      (coeff D (formalExp (lowAlpha c r)) - coeff D (formalExp (lowBeta c r))) := by
  have ha : constantCoeff (lowAlpha c r) = 0 := by simp [lowAlpha]
  have hb : constantCoeff (lowBeta c r) = 0 := by simp [lowBeta]
  by_cases hD0 : D = 0
  · subst D
    rw [exp_coeff_sum ha, exp_coeff_sum hb]
    simp [valGE]
  rw [exp_coeff_sum ha, exp_coeff_sum hb, ← sum_sub_distrib]
  apply valGE_sum
  intro M _
  rw [coeff_pow, coeff_pow, mul_sum, mul_sum, ← sum_sub_distrib]
  apply valGE_sum
  intro a ham
  have hs : (∑ j ∈ range M, a j) = D := (mem_finsuppAntidiag.mp ham).1
  by_cases hall : ∀ j ∈ range M, ¬ 3^r ∣ a j
  · have hpos : ∀ j ∈ range M, 0 < a j := by
      intro j hj
      exact Nat.pos_of_ne_zero (fun hz => hall j hj (hz ▸ dvd_zero _))
    have hlow : ∀ j ∈ range M, padicValNat 3 (a j) < r := by
      intro j hj
      by_contra! hv
      exact hall j hj ((padicValNat_dvd_iff_le (hpos j hj).ne').2 hv)
    have haa : (∏ j ∈ range M, coeff (a j) (lowAlpha c r)) = ∏ j ∈ range M, alpha c r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowAlpha, hall j hj]
    have hbb : (∏ j ∈ range M, coeff (a j) (lowBeta c r)) = ∏ j ∈ range M, beta c r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowBeta, hall j hj]
    rw [haa, hbb, ← mul_sub, one_div, mul_comm ((M.factorial : ℚ)⁻¹), ← div_eq_mul_inv]
    simpa only [card_range] using low_product_congruence (range M) a hc hpos
      (hs ▸ Nat.pos_of_ne_zero hD0) (hs ▸ hD) hlow
  · push Not at hall
    obtain ⟨j, hj, hd⟩ := hall
    have haa : (∏ i ∈ range M, coeff (a i) (lowAlpha c r)) = 0 :=
      prod_eq_zero hj (by simp [lowAlpha, hd])
    have hbb : (∏ i ∈ range M, coeff (a i) (lowBeta c r)) = 0 :=
      prod_eq_zero hj (by simp [lowBeta, hd])
    rw [haa, hbb, mul_zero, sub_zero]
    exact valGE_zero _


theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    (formalExp f).expand q hq = formalExp (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE u (coeff i f))
    (hg : ∀ i ≤ n, valGE v (coeff i g)) :
    valGE (u+v) (coeff n (f*g)) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE u (coeff i f)) (k : ℕ) :
    valGE ((k : ℤ)*u) (coeff n (f^k)) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp [valGE]
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

/-- Exponentiating a series whose coefficients are divisible by three to order
`u ≥ 1` preserves that order after subtracting one. -/
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE u (coeff i f))
    (n : ℕ) : valGE u (coeff n (formalExp f - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0, valGE]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn, valGE]
  have hfact : valGE (-(padicValNat 3 (k !) : ℤ)) (1 / (k ! : ℚ)) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := k) hk0
  have hl : (padicValNat 3 (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

theorem formalExp_integral_of_positive {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE u (coeff i f))
    (n : ℕ) : valGE 0 (coeff n (formalExp f)) := by
  have hdiff := valGE_mono (by omega : 0 ≤ u) (formalExp_sub_one_valGE hu hf0 hf n)
  have hone : valGE 0 (coeff n (1 : ℚ⟦X⟧)) := by
    rw [coeff_one]
    split <;> simp [valGE]
  rw [map_sub] at hdiff
  have h := valGE_add hdiff hone
  rwa [sub_add_cancel] at h

theorem formalExp_congr_of_integral {f g : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hg : ∀ i, valGE 0 (coeff i (formalExp g)))
    (h : ∀ i, valGE u (coeff i (f-g)))
    (n : ℕ) : valGE u (coeff n (formalExp f - formalExp g)) := by
  have hd0 : constantCoeff (f-g) = 0 := by simp [hf0, hg0]
  have hd : formalExp f = formalExp (f-g) * formalExp g := by
    rw [← formalExp_add hd0 hg0, sub_add_cancel]
  rw [hd, ← sub_one_mul]
  simpa only [add_zero] using (coeff_mul_valGE
    (fun i _ => formalExp_sub_one_valGE hu hd0 h i)
    (fun i _ => hg i) (n := n))

end DeBruijnTernary
