import DuchonCounts
import Mathlib.RingTheory.PowerSeries.Exp

namespace DuchonIteration

open PowerSeries Finset
open OMA.S_oeis_a060941 (duchon)
open scoped Nat

private def logarithm (a : ℕ → ℚ) : PowerSeries ℚ :=
  mk fun j => a j / j

private theorem logarithm_constant (a : ℕ → ℚ) :
    (logarithm a).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff, logarithm, coeff_mk]
  simp

private def logarithmDerivative (a : ℕ → ℚ) : PowerSeries ℚ :=
  mk fun j => a (j+1)

private theorem derivative_logarithm (a : ℕ → ℚ) :
    derivative ℚ (logarithm a) = logarithmDerivative a := by
  ext j
  simp only [logarithm, logarithmDerivative, coeff_derivative, coeff_mk, Nat.cast_add_one]
  exact div_mul_cancel₀ _ (by positivity)

/-- The exponential transform defining the next sequence on A060941. -/
noncomputable def iterate (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  coeff n (((exp ℚ).subst (logarithm a))^n)

private theorem derivative_iterate_series (a : ℕ → ℚ) {n : ℕ} (hn : 0 < n) :
    derivative ℚ (((exp ℚ).subst (logarithm a))^n) =
      C (n : ℚ) * (logarithmDerivative a * ((exp ℚ).subst (logarithm a))^n) := by
  rw [derivative_pow, derivative_subst (HasSubst.of_constantCoeff_zero' (logarithm_constant a)),
    derivative_exp, derivative_logarithm, map_natCast]
  let F : PowerSeries ℚ := (exp ℚ).subst (logarithm a)
  change (n : PowerSeries ℚ) * F^(n-1) * (F * logarithmDerivative a) = _
  calc
    _ = (n : PowerSeries ℚ) * (logarithmDerivative a * (F * F^(n-1))) := by ring
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private def compute (a : ℕ → ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (n : ℚ)/(k+1) *
      ∑ j : Fin (k+1), a (j.val+1) * compute a n (k-j.val)
termination_by k => k
decreasing_by omega

private theorem compute_eq (a : ℕ → ℚ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    coeff k (((exp ℚ).subst (logarithm a))^n) = compute a n k := by
  let F : PowerSeries ℚ := (exp ℚ).subst (logarithm a)
  change coeff k (F^n) = _
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have hF : constantCoeff F = 1 := by
        have hzero : MvPowerSeries.constantCoeff (logarithm a) = 0 := logarithm_constant a
        change MvPowerSeries.constantCoeff ((exp ℚ).subst (logarithm a)) = 1
        rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero' (logarithm_constant a)),
          finsum_eq_single _ 0]
        · simp
        · intro j hj
          simp [map_pow, hzero, zero_pow hj]
      rw [compute, coeff_zero_eq_constantCoeff, map_pow, hF, one_pow]
    | succ k =>
      have h := congrArg (coeff k) (derivative_iterate_series a hn)
      change coeff k (derivative ℚ (F^n)) = _ at h
      rw [coeff_derivative, coeff_C_mul, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (logarithmDerivative a) * coeff j (F^n))] at h
      simp only [logarithmDerivative, coeff_mk] at h
      rw [← Fin.sum_univ_eq_sum_range] at h
      have hsum : (∑ j : Fin (k+1), a (j.val+1) * coeff (k-j.val) (F^n)) =
          ∑ j : Fin (k+1), a (j.val+1) * compute a n (k-j.val) := by
        apply sum_congr rfl
        intro j _
        rw [ih _ (by omega)]
      rw [hsum] at h
      rw [compute, div_mul_eq_mul_div]
      exact (eq_div_iff (by positivity)).2 h

private def pathCounts (n : ℕ) : ℚ :=
  duchon n

private def initialCounts (n : ℕ) : ℚ :=
  (#[1, 2, 23, 377, 7229, 151491, 3361598, 77635093] : Array ℕ)[n]?.getD 0

private theorem compute_initial {n : ℕ} (k : ℕ) (hk : k ≤ 7) :
    compute pathCounts n k = compute initialCounts n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [compute, compute]
    | succ k =>
      rw [compute, compute]
      congr 1
      apply sum_congr rfl
      intro j _
      have hj := j.isLt
      rw [ih _ (by omega) (by omega)]
      congr 1
      unfold pathCounts initialCounts
      rw [DuchonCounts.firstSeven _ (by omega)]

theorem second_sequence_at_one : iterate pathCounts 1 = 2 := by
  rw [iterate, compute_eq _ (by decide), compute_initial _ (by decide)]
  decide +kernel

theorem second_sequence_at_seven : iterate pathCounts 7 = 4425312797 / 20 := by
  rw [iterate, compute_eq _ (by decide), compute_initial _ (by decide)]
  decide +kernel

/-- The rational congruence uses the numerator after cancelling denominators. -/
def congruent (p k : ℕ) (x y : ℚ) : Prop :=
  p.Coprime (x-y).den ∧ ((p^k : ℕ) : ℤ) ∣ (x-y).num

theorem iteration_fails_mod_seven :
    ¬ congruent 7 1 (iterate pathCounts 7) (iterate pathCounts 1) := by
  rw [second_sequence_at_seven, second_sequence_at_one]
  unfold congruent
  decide +kernel

theorem iteration_conjecture_false :
    ¬ ∀ p n r : ℕ, p.Prime → 7 ≤ p → 0 < n → 0 < r →
      congruent p (3*r) (iterate pathCounts (n*p^r))
        (iterate pathCounts (n*p^(r-1))) := by
  intro h
  have h₇ := h 7 1 1 (by decide) (by decide) (by decide) (by decide)
  norm_num at h₇
  rw [second_sequence_at_seven, second_sequence_at_one] at h₇
  have hn : ¬ ((7^3 : ℕ) : ℤ) ∣ ((4425312797:ℚ)/20 - 2).num := by decide +kernel
  exact hn h₇.2

#print axioms iteration_fails_mod_seven
#print axioms iteration_conjecture_false

end DuchonIteration
