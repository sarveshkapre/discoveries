import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One exponential bound for unequal time budgets

The same finite-depth matching can be restarted below its endpoints.
This file isolates the consequences for the **mean** frontier. The cyclic
argument only uses invariance under rotation, even when the laws of the
frontiers have no tractable formula.
-/

noncomputable section
open Finset Real
open scoped NNReal

namespace PA.Frontier

variable {k : ℕ} [NeZero k]

/-- A nonnegative amount of time in each of the `k` hosts. -/
abbrev Budget (k : ℕ) := Fin k → ℝ≥0

/-- Equal time in every host. -/
def diagonal (k : ℕ) (t : ℝ≥0) : Budget k := fun _ => t

/-- Average time, measured in the same units as each coordinate. -/
def average (t : Budget k) : ℝ := (∑ i, (t i : ℝ)) / k

/-- Laws needed of the expected number of matched vertices at depth `h`.
The product bound expresses concatenation at a frontier whose descendants
are still uninspected. The bound at equal times can come from a single host. -/
structure Mean (k : ℕ) [NeZero k] (α : ℝ) where
  value : ℕ → Budget k → ℝ
  nonneg : ∀ h t, 0 ≤ value h t
  initial : ∀ t, value 0 t = 1
  rotate : ∀ h t (a : Fin k), value h (fun i => t (a + i)) = value h t
  concatenate : ∀ h r t u, value h t * value r u ≤ value (h + r) (t + u)
  population : ∀ h t, value h (diagonal k t) ≤ exp (α * t)
  grows : ∃ h t, 0 < h ∧ 0 < t ∧ 1 < value h (diagonal k t)

namespace Mean

variable {α : ℝ} (F : Mean k α)

/-- Positive-depth, positive-time rates. The zero frontier is harmless
since Lean defines the logarithm of zero to be zero. -/
def rates : Set ℝ :=
  {r | ∃ (h : ℕ) (t : ℝ≥0), 0 < h ∧ 0 < t ∧
    r = log (F.value h (diagonal k t)) / t}

/-- Variational exponent in time units, before dividing by the population rate. -/
def gamma : ℝ := sSup F.rates

theorem positive_rate : ∃ r ∈ F.rates, 0 < r := by
  obtain ⟨h, t, hh, ht, hx⟩ := F.grows
  exact ⟨_, ⟨h, t, hh, ht, rfl⟩, div_pos (log_pos hx) (by exact_mod_cast ht)⟩

include F in
theorem population_rate_pos : 0 < α := by
  obtain ⟨h, t, _, ht, hx⟩ := F.grows
  have hα := Real.one_lt_exp_iff.mp (hx.trans_le (F.population h t))
  exact pos_of_mul_pos_left hα (by positivity : 0 ≤ (t : ℝ))

theorem rates_le {r : ℝ} (hr : r ∈ F.rates) : r ≤ α := by
  obtain ⟨h, t, _, ht, rfl⟩ := hr
  apply (div_le_iff₀ (show (0 : ℝ) < t by exact_mod_cast ht)).mpr
  rcases (F.nonneg h (diagonal k t)).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]
    exact mul_nonneg F.population_rate_pos.le (by positivity)
  · exact (log_le_iff_le_exp h0).mpr (F.population h t)

theorem gamma_pos : 0 < F.gamma := by
  obtain ⟨r, hr, pos⟩ := F.positive_rate
  exact pos.trans_le (le_csSup ⟨α, fun _ h => F.rates_le h⟩ hr)

theorem gamma_le : F.gamma ≤ α := by
  obtain ⟨r, hr, _⟩ := F.positive_rate
  exact csSup_le ⟨r, hr⟩ (fun _ h => F.rates_le h)

theorem diagonal_le (h : ℕ) (t : ℝ≥0) :
    F.value h (diagonal k t) ≤ exp (F.gamma * t) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [F.initial]
    exact one_le_exp_iff.mpr (mul_nonneg F.gamma_pos.le (by positivity))
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using F.population h 0
  rcases (F.nonneg h (diagonal k t)).eq_or_lt with hz | hx
  · exact hz.symm.le.trans (exp_pos _).le
  have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
  apply (log_le_iff_le_exp hx).mp
  apply (div_le_iff₀ (show (0 : ℝ) < t by exact_mod_cast ht')).mp
  exact le_csSup ⟨α, fun _ h' => F.rates_le h'⟩
    ⟨h, t, Nat.pos_of_ne_zero hh, ht', rfl⟩

/-- Concatenate an arbitrary finite family of blocks at a fixed depth. -/
theorem product_le {ι : Type*} (s : Finset ι) (h : ℕ) (u : ι → Budget k) :
    ∏ j ∈ s, F.value h (u j) ≤ F.value (s.card * h) (∑ j ∈ s, u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.initial]
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, card_insert_of_notMem hj,
      Nat.add_mul, one_mul, Nat.add_comm]
    exact (mul_le_mul_of_nonneg_left ih (F.nonneg h _)).trans (F.concatenate _ _ _ _)

/-- Rotate the budgets once per host. Each host then spends exactly the
same total time, and all factors in the product have the same mean. -/
theorem rotate_le (h : ℕ) (t : Budget k) :
    F.value h t ^ k ≤ F.value (k * h) (diagonal k (∑ i, t i)) := by
  let u : Fin k → Budget k := fun j i => t (j + i)
  have balance : ∑ j, u j = diagonal k (∑ i, t i) := by
    funext i
    rw [Finset.sum_apply]
    exact Equiv.sum_comp (Equiv.addRight i) t
  have bound := F.product_le univ h u
  rw [balance] at bound
  simpa only [u, F.rotate, prod_const, card_univ, Fintype.card_fin] using bound

/-- Unequal time budgets cost only their average. No estimate on the
maximum coordinate and no loss in the exponent are needed. -/
theorem le_exp_average (h : ℕ) (t : Budget k) :
    F.value h t ≤ exp (F.gamma * average t) := by
  apply (pow_le_pow_iff_left₀ (F.nonneg _ _) (exp_pos _).le (NeZero.ne k)).mp
  refine (F.rotate_le h t).trans ((F.diagonal_le _ _).trans ?_)
  rw [← exp_nat_mul, NNReal.coe_sum, average]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  apply le_of_eq
  congr 1
  field_simp

end Mean
end PA.Frontier
