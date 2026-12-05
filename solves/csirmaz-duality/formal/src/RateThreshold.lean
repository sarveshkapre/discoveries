import TypeClassRate
import TypeClassPrimal
import Mathlib.Algebra.Order.Floor.Semiring

/-! Choosing a secret alphabet whose logarithm grows at a prescribed rate. -/
namespace CsirmazAudit

open Filter Topology Real

theorem choose_secret_alphabet {Basis Query : Type} [Fintype Basis] [Fintype Query]
    (B : Basis → ℕ → ℕ) (U : Query → ℕ → ℕ) (denom : ℕ) (hd : 0 < denom)
    (basisRate queryRate secretRate : ℝ)
    (hq : 0 ≤ queryRate) (hs : 0 < secretRate)
    (gap : queryRate + secretRate < basisRate)
    (basis_bound : ∀ᶠ n : ℕ in atTop, ∀ b, exp (basisRate * ((n : ℝ) * denom)) ≤ (B b n : ℝ))
    (query_bound : ∀ᶠ n : ℕ in atTop, ∀ q, (U q n : ℝ) ≤ exp (queryRate * ((n : ℝ) * denom))) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 2 ≤ k ∧ secretRate * ((n : ℝ) * denom) ≤ log k ∧
      ∀ b, (((∑ q, U q n) + 1) * (k - 1) + 1) * Fintype.card Basis ≤ B b n := by
  classical
  let C : ℝ := 2 * (Fintype.card Query + 1) * Fintype.card Basis
  have hd' : (0 : ℝ) < denom := Nat.cast_pos.mpr hd
  have casts : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have scale := casts.atTop_mul_const hd'
  have gr := scale.const_mul_atTop (sub_pos.mpr gap)
  have eventual := (tendsto_atTop.1 gr) (log (max 1 C))
  filter_upwards [basis_bound, query_bound, eventual, eventually_gt_atTop (0 : ℕ)]
    with n bnd ubnd extra hn
  let length : ℝ := (n : ℝ) * denom
  have llen : 0 < length := mul_pos (Nat.cast_pos.mpr hn) hd'
  let k := ⌈exp (secretRate * length)⌉₊
  have klo : exp (secretRate * length) ≤ (k : ℝ) := Nat.le_ceil _
  have exp_one : 1 < exp (secretRate * length) := Real.one_lt_exp_iff.mpr (mul_pos hs llen)
  have two : 2 ≤ k := by
    exact Nat.add_one_le_ceil_iff.mpr (by exact_mod_cast exp_one : ((1 : ℕ) : ℝ) < exp (secretRate * length))
  have klog : secretRate * length ≤ log k := by
    rw [← log_exp (secretRate * length)]
    exact log_le_log (exp_pos _) klo
  refine ⟨k, two, klog, fun b ↦ ?_⟩
  have khi : (k : ℝ) ≤ 2 * exp (secretRate * length) := by
    linarith [Nat.ceil_lt_add_one (exp_pos (secretRate * length)).le]
  have oneq : 1 ≤ exp (queryRate * length) := Real.one_le_exp (mul_nonneg hq llen.le)
  have qhi : ((∑ q, U q n : ℕ) : ℝ) + 1 ≤ (Fintype.card Query + 1 : ℝ) * exp (queryRate * length) := by
    rw [Nat.cast_sum, add_mul, one_mul]
    have summ : (∑ q, (U q n : ℝ)) ≤ ∑ _ : Query, exp (queryRate * length) :=
      Finset.sum_le_sum fun q _ ↦ ubnd q
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summ
    exact add_le_add summ oneq
  have extra' : C ≤ exp ((basisRate - (queryRate + secretRate)) * length) := by
    have exp_mono := Real.exp_le_exp.mpr extra
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at exp_mono
    exact (le_max_right _ _).trans exp_mono
  have basic : (((∑ q, U q n : ℕ) : ℝ) + 1) * k * Fintype.card Basis ≤ (B b n : ℝ) := by
    calc
      _ ≤ ((Fintype.card Query + 1 : ℝ) * exp (queryRate * length)) *
          (2 * exp (secretRate * length)) * Fintype.card Basis := by gcongr
      _ = C * (exp (queryRate * length) * exp (secretRate * length)) := by unfold C; ring
      _ ≤ exp ((basisRate - (queryRate + secretRate)) * length) *
          (exp (queryRate * length) * exp (secretRate * length)) := by gcongr
      _ = exp (basisRate * length) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := bnd b
  have product : ((∑ q, U q n) + 1) * k * Fintype.card Basis ≤ B b n := by
    exact_mod_cast basic
  have expanded : ((∑ q, U q n) + 1) * (k - 1) + 1 ≤ ((∑ q, U q n) + 1) * k := by
    have eq : k - 1 + 1 = k := by omega
    nth_rw 2 [← eq]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact (Nat.mul_le_mul_right _ expanded).trans product

#print axioms choose_secret_alphabet
end CsirmazAudit
