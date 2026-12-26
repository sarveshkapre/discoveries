import Progression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The same discrete area argument for s consecutive blocks of length d. -/
namespace Progression
variable {s : ℕ}

def mass (s d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => mass s d n + H s d (n+1)

theorem mass_succ (s d n : ℕ) : mass s d (n+1) = mass s d n + H s d (n+1) := rfl

def bill (s d : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => bill s d k + cut s d (k+1)

def score (s d n k : ℕ) : ℤ := (n : ℤ)*k - bill s d k

/-- Sum over n+1 through n+sd, centered at density 1/s. -/
def window (s d n : ℕ) : ℤ := mass s d (n+s*d) - mass s d n - (d : ℤ)*n

def cap (s d : ℕ) : ℤ := 2*(s:ℤ)*d*d - (s-1)*d*(d+1) - 2*d*(offset s d:ℤ)

theorem score_succ (s d n k : ℕ) :
    score s d n (k+1) = score s d n k + n - cut s d (k+1) := by
  unfold score
  rw [bill]
  push_cast
  ring

theorem attained (hs : 3 ≤ s) (d n : ℕ) : score s d n (H s d n) = mass s d n := by
  induction n with
  | zero => simp [mass, score, bill]
  | succ n ih =>
    have step (k : ℕ) : score s d (n+1) k = score s d n k + k := by
      unfold score
      push_cast
      ring
    rw [mass, step, h_step hs]
    split
    · rename_i h
      have hk := inverse hs (show 0 < H s d n+1 by omega) d n
      rw [score_succ, ih]
      omega
    · rw [ih]

theorem below_peak (hs : 3 ≤ s) (d n k : ℕ) : score s d n k ≤ mass s d n := by
  rw [← attained hs]
  rcases le_total k (H s d n) with h | h
  · have aux : ∀ r, k ≤ r → r ≤ H s d n → score s d n k ≤ score s d n r := by
      intro r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r hkr ih =>
        intro hr
        have hh := ih (by omega)
        have ht := (inverse hs (show 0 < r+1 by omega) d n).mp hr
        rw [score_succ]
        omega
    exact aux _ h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have ht := inverse hs (show 0 < r+1 by omega) d n
      rw [score_succ]
      omega

theorem h_short (hs : 3 ≤ s) (d n : ℕ) : H s d (n+1+s*d) ≤ n := by
  by_contra! h
  have hh := (inverse hs (show 0 < n+1 by omega) d (n+1+s*d)).mp h
  unfold cut at hh
  have := cost_ge hs d (H s d) (n+1)
  have := offset_ge hs d
  omega

theorem h_lt (hs : 3 ≤ s) {n : ℕ} (hn : 0 < n) (d : ℕ) : H s d n < n := by
  by_contra! h
  have h₁ := (inverse hs hn d n).mp h
  unfold cut at h₁
  have := cost_ge hs d (H s d) n
  omega

def area (s d k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range s, (mass s d (k+i*d) - mass s d (i*d))

theorem area_step (s d k : ℕ) :
    area s d (k+1) = area s d k + along s d (H s d) (k+1) := by
  unfold area along
  rw [Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k+1+i*d = k+i*d+1 by omega, mass_succ]
  ring

theorem area_delta (s d k : ℕ) :
    area s d (k+d) - area s d k = mass s d (k+s*d) - mass s d k := by
  unfold area
  rw [← Finset.sum_sub_distrib]
  let f := fun i => mass s d (k+i*d)
  have he : ∑ i ∈ Finset.range s, (f (i+1) - f i) = f s - f 0 :=
    Finset.sum_range_sub f s
  rw [show mass s d (k+s*d) - mass s d k = f s - f 0 by simp [f], ← he]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [f]
  rw [show k+d+i*d = k+(i+1)*d by ring]
  ring

theorem bill_formula (hs : 3 ≤ s) (d k : ℕ) :
    2*bill s d k = ((s:ℤ)-1)*k*(k+1) + 2*(offset s d:ℤ)*k + 2*area s d k := by
  induction k with
  | zero => simp [area,bill]
  | succ k ih =>
    rw [bill, area_step]
    unfold cut cost
    have h : 1 ≤ s := by omega
    push_cast [Nat.cast_sub h]
    linear_combination ih

theorem bridge (hs : 3 ≤ s) (d n k : ℕ) :
    2*(score s d (n+s*d) (k+d) - score s d n k - (d : ℤ)*n + window s d k) =
      cap s d := by
  have h := bill_formula hs d (k+d)
  unfold score window cap
  push_cast at h ⊢
  linear_combination bill_formula hs d k - h - 2 * area_delta s d k

theorem lower_window (hs : 3 ≤ s) (d n : ℕ) :
    cap s d ≤ 2*(window s d n + window s d (H s d n)) := by
  have h := bridge hs d n (H s d n)
  rw [attained hs] at h
  have := below_peak hs d (n+s*d) (H s d n+d)
  unfold window at *
  omega

theorem upper_window (hs : 3 ≤ s) {d n k : ℕ} (h : H s d (n+s*d) = k+d) :
    2*(window s d n + window s d k) ≤ cap s d := by
  have e := bridge hs d n k
  rw [← h, attained hs] at e
  have := below_peak hs d n k
  unfold window at *
  omega

theorem decreasing_window {s d n : ℕ} (h : H s d (n+1+s*d) < d) :
    window s d (n+1) < window s d n := by
  unfold window
  rw [show n+1+s*d = n+s*d+1 by omega, mass_succ s d (n+s*d), mass_succ s d n]
  push_cast
  rw [mul_add, mul_one]
  rw [show n+1+s*d = n+s*d+1 by omega] at h
  omega

/-- A single initial window traps all others. -/
theorem trapped (hs : 3 ≤ s) (d n : ℕ) : cap s d - 2*window s d 0 ≤ 2*window s d n ∧
    window s d n ≤ window s d 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have lo := lower_window hs d n
    cases n with
    | zero =>
      rw [h_zero] at lo
      omega
    | succ n =>
      have h₁ := (ih (H s d (n+1)) (h_lt hs (by omega) d)).2
      refine ⟨by omega, ?_⟩
      by_cases h₂ : H s d (n+1+s*d) < d
      · exact le_trans (decreasing_window h₂).le (ih n (by omega)).2
      · let k := H s d (n+1+s*d) - d
        have h₃ : H s d (n+1+s*d) = k+d := by dsimp [k]; omega
        have h₄ : k < n+1 := by
          have := h_short hs d n
          omega
        have h₅ := upper_window hs h₃
        have h₆ := (ih k h₄).1
        omega

end Progression
