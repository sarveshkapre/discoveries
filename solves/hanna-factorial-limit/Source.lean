import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HannaFactorial

open Finset

/-- The differentiated recurrence for the logarithmic generating function. -/
def Satisfies (a : ℕ → ℤ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
      ((a (n - 1) : ℚ) + ∑ k ∈ Icc 2 (n - 1),
        (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))

def aFactor (n : ℕ) : ℕ := 4 * n ^ 2 - 1

def convolution (v : Array (ℕ × ℕ)) (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 (n - 1), v[k]!.2 * v[n - k]!.1

/-- The two columns are the coefficients of the logarithmic derivative
and the original generating function. Rows zero and one are supplied at start. -/
def table : ℕ → Array (ℕ × ℕ)
  | 0 => #[(0, 1), (1, 1)]
  | m + 1 =>
    let n := m + 2
    let v := table m
    let t := convolution v n
    v.push (aFactor n * t, 4 * n * t)

def term (n : ℕ) : ℕ × ℕ := (table (n - 1))[n]!

theorem table_size (m : ℕ) : (table m).size = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [table, ih]

theorem table_get_stable {m n : ℕ} (h : n ≤ m + 1) : (table m)[n]! = term n := by
  induction m with
  | zero =>
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rfl
    · rfl
  | succ m ih =>
    by_cases hn : n = m + 2
    · subst n
      have hh : m + 2 - 1 = m + 1 := by omega
      rw [term, hh]
    · have hl : n < (table m).size := by rw [table_size]; omega
      simp only [table, getElem!_def, Array.getElem?_push_lt hl]
      rw [← getElem!_pos (table m) n hl]
      exact ih (by omega)

theorem term_one : term 1 = (1, 1) := rfl

theorem term_step {n : ℕ} (hn : 2 ≤ n) :
    term n =
      let t := ∑ k ∈ Icc 1 (n - 1), (term k).2 * (term (n - k)).1
      (aFactor n * t, 4 * n * t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hindex : m + 2 - 1 = m + 1 := by omega
  have hconv : convolution (table m) (m + 2) =
      ∑ k ∈ Icc 1 (m + 2 - 1), (term k).2 * (term (m + 2 - k)).1 := by
    apply sum_congr rfl
    intro k hk
    have h₁ := (mem_Icc.mp hk).1
    have h₂ := (mem_Icc.mp hk).2
    rw [table_get_stable (by omega : k ≤ m + 1), table_get_stable (by omega : m + 2 - k ≤ m + 1)]
  have hpush (z : ℕ × ℕ) : ((table m).push z)[m + 2]! = z := by
    rw [← table_size m, getElem!_def, Array.getElem?_push_size]
  conv_lhs => rw [term, hindex, table, hpush, hconv]

theorem aFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < aFactor n := by
  have hsq : 0 < n ^ 2 := by positivity
  unfold aFactor
  omega

theorem term_ratio {n : ℕ} (hn : 2 ≤ n) :
    ((term n).2 : ℚ) = (term n).1 * (4 * (n : ℚ)) / aFactor n := by
  have hne : (aFactor n : ℚ) ≠ 0 := by exact_mod_cast (aFactor_pos (by omega : 1 ≤ n)).ne'
  apply (eq_div_iff hne).2
  rw [term_step hn]
  push_cast
  ring

theorem term_satisfies : Satisfies (fun n => (term n).1) := by
  refine ⟨by decide, fun n hn => ?_⟩
  push_cast
  change ((term n).1 : ℚ) = (aFactor n : ℚ) * _
  have ht := congrArg Prod.fst (term_step hn)
  have hs : Icc 1 (n - 1) = insert 1 (Icc 2 (n - 1)) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [ht]
  push_cast
  rw [hs, sum_insert (by simp), term_one]
  simp only [Nat.cast_one, one_mul]
  congr 1
  apply congrArg (fun y : ℚ => ((term (n - 1)).1 : ℚ) + y)
  apply sum_congr rfl
  intro k hk
  rw [term_ratio (mem_Icc.mp hk).1]
  change _ = _ * _ * _ / (aFactor k : ℚ)
  ring

theorem source_eq_term {a : ℕ → ℤ} (ha : Satisfies a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (term n).1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      simpa only [term_one, Nat.cast_one] using ha.1
    · have hn₂ : 2 ≤ n := by omega
      have ha' := ha.2 n hn₂
      have ht' := term_satisfies.2 n hn₂
      rw [ih (n - 1) (by omega) (by omega)] at ha'
      have hs : ∑ k ∈ Icc 2 (n - 1),
          (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ) =
          ∑ k ∈ Icc 2 (n - 1),
          (((term (n - k)).1 : ℤ) : ℚ) * (((term k).1 : ℤ) : ℚ) *
            (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ) := by
        apply sum_congr rfl
        intro k hk
        have h₁ := (mem_Icc.mp hk).1
        have h₂ := (mem_Icc.mp hk).2
        rw [ih k (by omega) (by omega), ih (n - k) (by omega) (by omega)]
      rw [hs] at ha'
      exact_mod_cast (ha'.trans ht'.symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem seed_certificate : 32 * (term 64).1 ≤ 7 * 4 ^ 64 * (64 : ℕ).factorial * (65 : ℕ).factorial := by
  decide +kernel

end HannaFactorial
