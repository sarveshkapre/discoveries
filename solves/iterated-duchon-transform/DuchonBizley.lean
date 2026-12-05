import DuchonPieces
import DuchonExponential

namespace DuchonBizley

open PowerSeries Finset
open DuchonPieces DuchonExponential
open OMA.S_oeis_a060941 (A b duchon)
open scoped Int

private noncomputable def G : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) A

private noncomputable def P : PowerSeries ℚ :=
  mk fun n => (primitiveCount n : ℚ)

private theorem coeff_G (n : ℕ) : coeff n G = (duchon n : ℚ) := by
  simp [G,A,coeff_map,coeff_mk]

private theorem coeff_P (n : ℕ) : coeff n P = (primitiveCount n : ℚ) :=
  coeff_mk _ _

private theorem G_one : constantCoeff G = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_G, DuchonCounts.firstSeven _ (by decide)]
  decide

private theorem first_return_series : (1-P)*G = 1 := by
  ext n
  cases n with
  | zero =>
    have hP : constantCoeff P = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_P, primitiveCount_zero, Nat.cast_zero]
    simp [coeff_zero_eq_constantCoeff,G_one,hP]
  | succ n =>
    rw [sub_mul,one_mul,map_sub,coeff_G,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i P * coeff j G)]
    simp only [coeff_P,coeff_G, coeff_one, if_neg (Nat.succ_ne_zero n)]
    have h : (duchon (n+1) : ℚ) =
        ∑ k ∈ range (n+1+1), (primitiveCount k : ℚ) * duchon (n+1-k) := by
      exact_mod_cast unweighted_first_return (n := n+1) (by omega)
    exact sub_eq_zero.mpr h

private theorem logarithmic_derivative : derivative ℚ P * G = derivative ℚ bizleyLog := by
  ext n
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (derivative ℚ P) * coeff j G)]
  simp only [coeff_derivative,coeff_P,coeff_G]
  have h := weighted_first_return (n := n+1) (by omega)
  rw [sum_range_succ'] at h
  simp only [zero_mul, add_zero] at h
  have hq : ((5*(n+1)).choose (3*(n+1)) : ℚ) =
      5*∑ k ∈ range (n+1), (k+1 : ℚ) * primitiveCount (k+1) * duchon (n+1-(k+1)) := by
    exact_mod_cast h
  simp only [bizleyLog, coeff_mk, DuchonCarry.weight, Nat.reduceAdd, Nat.cast_add_one]
  rw [hq]
  have hk : (n : ℚ)+1 ≠ 0 := by positivity
  have hsum : (∑ k ∈ range (n+1), (primitiveCount (k+1) : ℚ) * (↑k+1) * duchon (n-k)) =
       ∑ k ∈ range (n+1), (↑k+1 : ℚ) * primitiveCount (k+1) * duchon (n+1-(k+1)) := by
    apply sum_congr rfl
    intro k _
    rw [show n+1-(k+1)=n-k by omega]
    ring
  rw [hsum]
  field_simp

private theorem derivative_G : derivative ℚ G = derivative ℚ bizleyLog * G := by
  have h := congrArg (derivative ℚ) first_return_series
  simp only [Derivation.leibniz,map_sub,derivative_one,zero_sub,smul_eq_mul] at h
  have hstep : (1-P) * derivative ℚ G = derivative ℚ P * G := by
    linear_combination h
  calc
    _ = G*((1-P)*derivative ℚ G) := by
      rw [← mul_assoc,mul_comm G (1-P),first_return_series,one_mul]
    _ = _ := by rw [hstep,logarithmic_derivative,mul_comm]

private theorem same_differential_equation {f g h : PowerSeries ℚ}
    (hf : derivative ℚ f = h*f) (hg : derivative ℚ g = h*g)
    (hc : constantCoeff f = constantCoeff g) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative,coeff_mul] at h₁ h₂
      have hs : (∑ l ∈ antidiagonal n, coeff l.1 h * coeff l.2 f) =
          ∑ l ∈ antidiagonal n, coeff l.1 h * coeff l.2 g := by
        apply sum_congr rfl
        intro i hi
        have hn := mem_antidiagonal.mp hi
        rw [ih _ (by omega)]
      rw [hs] at h₁
      exact mul_right_cancel₀ (by positivity) (h₁.trans h₂.symm)

/-- Bizley's exponential identity for the literal rational Dyck-path series. -/
theorem bizley_identity : map (Int.castRingHom ℚ) A = (exp ℚ).subst bizleyLog := by
  change G = _
  let E : PowerSeries ℚ := (exp ℚ).subst bizleyLog
  have hE : derivative ℚ E = derivative ℚ bizleyLog * E := by
    unfold E
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' bizleyLog_constant),
      derivative_exp,mul_comm]
  apply same_differential_equation derivative_G hE
  rw [G_one, ← coeff_zero_eq_constantCoeff]
  change 1 = coeff 0 ((exp ℚ).subst bizleyLog)
  rw [DuchonExponential.exp_coeff_sum bizleyLog_constant]
  simp

theorem duchon_prime_congruence : ∀ p : ℕ, p.Prime → 7 ≤ p →
    b p ≡ b 1 [ZMOD (p : ℤ)^3] :=
  prime_congruence_of_bizley bizley_identity

#print axioms bizley_identity
#print axioms duchon_prime_congruence

end DuchonBizley
