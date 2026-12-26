import JumpCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Summing over 2d successive indices makes the two windows of length d adjacent.
We compare the areas of a monotone function and its discrete inverse. -/
namespace Jump

def mass (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => mass d n + H d (n+1)

theorem mass_succ (d n : ℕ) : mass d (n+1) = mass d n + H d (n+1) := rfl

def bill (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => bill d k + cut d (k+1)

def score (d n k : ℕ) : ℤ := (n : ℤ)*k - bill d k

/-- Sum over n+1 through n+2d, centered at half density. -/
def window (d n : ℕ) : ℤ := mass d (n+2*d) - mass d n - (d : ℤ)*n

def cap (d : ℕ) : ℤ := (d : ℤ)*(d-1)

theorem score_succ (d n k : ℕ) :
    score d n (k+1) = score d n k + n - cut d (k+1) := by
  unfold score
  rw [bill]
  push_cast
  ring

theorem attained (d n : ℕ) : score d n (H d n) = mass d n := by
  induction n with
  | zero => simp [mass, score, bill]
  | succ n ih =>
    have step (k : ℕ) : score d (n+1) k = score d n k + k := by
      unfold score
      push_cast
      ring
    rw [mass, step, h_step]
    split
    · rename_i h
      have hk := inverse (show 0 < H d n+1 by omega) d n
      rw [score_succ, ih]
      omega
    · rw [ih]

theorem below_peak (d n k : ℕ) : score d n k ≤ mass d n := by
  rw [← attained]
  rcases le_total k (H d n) with h | h
  · have aux : ∀ r, k ≤ r → r ≤ H d n → score d n k ≤ score d n r := by
      intro r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r hkr ih =>
        intro hr
        have hh := ih (by omega)
        have ht := (inverse (show 0 < r+1 by omega) d n).mp hr
        rw [score_succ]
        omega
    exact aux _ h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have ht := inverse (show 0 < r+1 by omega) d n
      rw [score_succ]
      omega

theorem bill_formula (d k : ℕ) :
    2*bill d k = (k : ℤ)*(k+1) + 2*d*k +
      2*(mass d k + mass d (k+d) - mass d d) := by
  induction k with
  | zero => simp [mass,bill]
  | succ k ih =>
    rw [bill, show k+1+d = k+d+1 by omega, mass_succ d k, mass_succ d (k+d)]
    unfold cut
    rw [show k+1+d = k+d+1 by omega]
    push_cast
    linear_combination ih

/-- Cancellation of the two consecutive blocks of H, without an error term. -/
theorem bridge (d n k : ℕ) :
    2*(score d (n+2*d) (k+d) - score d n k - (d : ℤ)*n + window d k) = cap d := by
  have h := bill_formula d (k+d)
  rw [show k+d+d = k+2*d by omega] at h
  unfold score window cap
  push_cast at h ⊢
  linear_combination bill_formula d k - h

theorem lower_window (d n : ℕ) :
    cap d ≤ 2*(window d n + window d (H d n)) := by
  have h := bridge d n (H d n)
  rw [attained] at h
  have := below_peak d (n+2*d) (H d n+d)
  unfold window at *
  omega

theorem upper_window {d n k : ℕ} (h : H d (n+2*d) = k+d) :
    2*(window d n + window d k) ≤ cap d := by
  have e := bridge d n k
  rw [← h, attained] at e
  have := below_peak d n k
  unfold window at *
  omega

theorem decreasing_window {d n : ℕ} (h : H d (n+1+2*d) < d) :
    window d (n+1) < window d n := by
  unfold window
  rw [show n+1+2*d = n+2*d+1 by omega, mass_succ d (n+2*d), mass_succ d n]
  push_cast
  rw [mul_add, mul_one]
  rw [show n+1+2*d = n+2*d+1 by omega] at h
  omega

/-- A single initial window traps all others. -/
theorem trapped (d n : ℕ) : cap d - 2*window d 0 ≤ 2*window d n ∧
    window d n ≤ window d 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have lo := lower_window d n
    cases n with
    | zero =>
      rw [h_zero] at lo
      omega
    | succ n =>
      have h₁ := (ih (H d (n+1)) (h_lt (by omega) d)).2
      refine ⟨by omega, ?_⟩
      by_cases h₂ : H d (n+1+2*d) < d
      · exact le_trans (decreasing_window h₂).le (ih n (by omega)).2
      · let k := H d (n+1+2*d) - d
        have h₃ : H d (n+1+2*d) = k+d := by dsimp [k]; omega
        have h₄ : k < n+1 := by
          have := h_shift d (n+1+d)
          rw [show d+(n+1+d) = n+1+2*d by omega] at this
          omega
        have h₅ := upper_window h₃
        have h₆ := (ih k h₄).1
        omega

end Jump
