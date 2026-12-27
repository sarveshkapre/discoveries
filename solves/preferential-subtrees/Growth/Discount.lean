import Growth.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discounted births

With j previous children the next waiting time has rate a + b j.
Take (a,b) = (1,0) for uniform attachment or (1 + offset,1)
for affine attachment. The Laplace transform of the waiting time
is rate / (rate + s). Its successive products telescope. All estimates
hold for every finite cutoff, so no interchange of an infinite sum
and an integral is needed.
-/

noncomputable section
open Finset Real Filter

namespace PA

/-- Intercept and slope of the rate as a function of previous children. -/
structure BirthRate where
  a : ℝ
  b : ℝ
  first : 0 < a
  slope : 0 ≤ b

namespace BirthRate

def uniform : BirthRate := ⟨1, 0, zero_lt_one, le_rfl⟩

def affine (c : ℝ) (hc : -1 < c) : BirthRate := ⟨1+c, 1, by linarith, zero_le_one⟩

variable (f : BirthRate)

/-- Population growth rate. -/
def alpha : ℝ := f.a + f.b

theorem alpha_pos : 0 < f.alpha := add_pos_of_pos_of_nonneg f.first f.slope

def rate (i : ℕ) : ℝ := f.a + f.b * i

theorem rate_pos (i : ℕ) : 0 < f.rate i :=
  add_pos_of_pos_of_nonneg f.first (mul_nonneg f.slope (Nat.cast_nonneg _))

/-- Laplace transform of the time of birth number i, with time zero at i=0. -/
def birth (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => birth s i * (f.rate i / (f.rate i + s))

def price (s : ℝ) : ℝ := f.a / (s - f.b)

theorem birth_pos {s : ℝ} (hs : f.b < s) (i : ℕ) : 0 < f.birth s i := by
  have h := f.slope.trans hs.le
  induction i with
  | zero => exact one_pos
  | succ i ih =>
    have := f.rate_pos i
    rw [birth]
    positivity

theorem price_pos {s : ℝ} (hs : f.b < s) : 0 < f.price s :=
  div_pos f.first (sub_pos.mpr hs)

theorem price_alpha : f.price f.alpha = 1 := by
  rw [price, alpha, add_sub_cancel_right, div_self f.first.ne']

/-- The remainder is exactly the discounted rate at the cutoff. -/
theorem telescope {s : ℝ} (hs : f.b < s) (m : ℕ) :
    (s-f.b) * (∑ i ∈ range m, f.birth s (i+1)) + f.rate m * f.birth s m = f.a := by
  induction m with
  | zero => simp [birth, rate]
  | succ i ih =>
    have hr : f.rate (i+1) = f.rate i + f.b := by simp [rate]; ring
    have next : (f.rate i + s) * f.birth s (i+1) = f.rate i * f.birth s i := by
      have h : 0 < f.rate i + s := add_pos (f.rate_pos i) (f.slope.trans_lt hs)
      rw [birth]
      field_simp
    rw [sum_range_succ, hr]
    linarith only [ih, next]

theorem sum_birth_le {s : ℝ} (hs : f.b < s) (m : ℕ) :
    ∑ i ∈ range m, f.birth s (i+1) ≤ f.price s := by
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  linarith only [f.telescope hs m, mul_pos (f.rate_pos m) (f.birth_pos hs m)]

/-- For a fixed number of hosts any sufficiently high moment can pay
both the heavy-tuple charge and a geometric weight of two per level. -/
theorem eventually_cheap {k : ℕ} [NeZero k] {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ p : ℕ in atTop,
      let s := (p:ℝ)*γ/k
      f.b < s ∧ 2*f.price s < 1 ∧ exp 1 * f.price s ^ k ≤ 1/4 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have e1 : 1 ≤ exp 1 := one_le_exp_iff.mpr zero_le_one
  let T := (f.b + 4 * exp 1 * f.a)*k/γ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop T)]
    with p hp
  let s := (p:ℝ)*γ/k
  have h : f.b + 4 * exp 1 * f.a < s :=
    (lt_div_iff₀ hk).mpr ((div_lt_iff₀ hg).mp hp)
  have aux : 0 < 4 * exp 1 * f.a := mul_pos (by positivity) f.first
  have hs : f.b < s := by linarith
  have small : 4 * exp 1 * f.price s < 1 := by
    rw [price, ← mul_div_assoc]
    exact (div_lt_one (sub_pos.mpr hs)).mpr (by linarith)
  have h0 := f.price_pos hs
  have h1 : 2*f.price s < 1 := by nlinarith
  refine ⟨hs, h1, ?_⟩
  have hle : f.price s ^ k ≤ f.price s :=
    (pow_le_pow_of_le_one h0.le (by linarith) (NeZero.one_le : 1 ≤ k)).trans_eq (pow_one _)
  linarith only [small, mul_le_mul_of_nonneg_left hle (exp_pos 1).le]

end BirthRate
end PA
