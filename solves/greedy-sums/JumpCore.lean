import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-! Greedy avoidance of the sums a(j)+a(j+d), for j ≥ 1. We use a sentinel a(0)=0.
The recursion tracks the number of forbidden values skipped before the nth retained value.
It uses only strictly earlier indices. -/
namespace Jump

/-- The literal positive-integer greedy rule. The first d terms have no earlier
pair to test. A sum involving the new term exceeds it, as the other term is positive. -/
structure Greedy (d : ℕ) (a : ℕ → ℕ) : Prop where
  zero : a 0 = 0
  step : ∀ n, a n < a (n+1)
  avoid : ∀ n j, 0 < j → j + d < n → a n ≠ a j + a (j+d)
  least : ∀ n x, a n < x → x < a (n+1) →
    ∃ j, 0 < j ∧ j + d < n+1 ∧ x = a j + a (j+d)

/-- Number of earlier holes. A hole of rank j has j+d+H(j)+H(j+d)
retained entries below it. -/
def H (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := H d n + 1
    if h : j+d < n+1 then
      if j+d+H d j+H d (j+d) ≤ n then j else j-1
    else j-1
termination_by n => n
decreasing_by all_goals simp_all <;> omega

def term (d n : ℕ) := n + H d n
def cut (d j : ℕ) := j+d+H d j+H d (j+d)

variable {d n j : ℕ}

@[simp] theorem h_zero (d : ℕ) : H d 0 = 0 := by rw [H]

theorem h_step (d n : ℕ) : H d (n+1) =
    if cut d (H d n + 1) ≤ n then H d n + 1 else H d n := by
  conv => lhs; rw [H]
  unfold cut
  dsimp
  split_ifs <;> omega

theorem h_step_bounds (d n : ℕ) :
    H d n ≤ H d (n+1) ∧ H d (n+1) ≤ H d n + 1 := by
  rw [h_step]
  split <;> omega

theorem h_mono (d : ℕ) : Monotone (H d) :=
  monotone_nat_of_le_succ fun n => (h_step_bounds d n).1

theorem h_lip (d n t : ℕ) : H d (n+t) ≤ H d n+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    have := h_step_bounds d (n+t)
    omega

theorem cut_mono (d : ℕ) : StrictMono (cut d) := by
  intro a b hab
  have ha := h_mono d hab.le
  have hb := h_mono d (Nat.add_le_add_right hab.le d)
  unfold cut
  omega

theorem gap (d j : ℕ) : cut d (j+1) ≤ cut d j + 3 := by
  have ha := h_step_bounds d j
  have hb := h_step_bounds d (j+d)
  unfold cut
  rw [show j+1+d = j+d+1 by omega]
  omega

/-- The exact inverse relation. Its index is positive because 0 is the sentinel. -/
theorem inverse (hj : 0 < j) (d n : ℕ) : j ≤ H d n ↔ cut d j < n := by
  induction n generalizing j with
  | zero => simp [hj.ne']
  | succ n ih =>
    have hnext : n ≤ cut d (H d n + 1) :=
      Nat.le_of_not_lt (fun h => by have := (ih (j := H d n+1) (by omega)).mpr h; omega)
    rw [h_step]
    by_cases h : j ≤ H d n
    · have := (ih hj).mp h
      split <;> omega
    · rcases Nat.eq_or_lt_of_le (show H d n+1 ≤ j by omega) with he | hl
      · subst j
        split <;> omega
      · have := cut_mono d hl
        split <;> omega

theorem h_lt {n : ℕ} (hn : 0 < n) (d : ℕ) : H d n < n := by
  by_contra! h
  have := (inverse hn d n).mp h
  unfold cut at this
  omega

theorem h_initial (h : n ≤ d+1) : H d n = 0 := by
  have hn : ¬ 1 ≤ H d n := by
    rw [inverse (by decide : 0 < 1)]
    unfold cut
    omega
  omega

theorem h_shift (d t : ℕ) : H d (d+t) ≤ t-1 := by
  by_cases e : 0 < H d (d+t)
  · have := (inverse e d (d+t)).mp le_rfl
    unfold cut at this
    omega
  · omega

theorem sum_rank (d j : ℕ) : term d j + term d (j+d) = cut d j+j := by
  unfold term cut
  omega

theorem greedy_term (d : ℕ) : Greedy d (term d) where
  zero := by simp [term]
  step n := by
    have := h_step_bounds d n
    unfold term
    omega
  avoid n j hj _ := by
    rw [sum_rank]
    have := inverse hj d n
    unfold term
    omega
  least n x hx hy := by
    unfold term at hx hy
    have hj : H d (n+1) = H d n + 1 := by
      have := h_step_bounds d n
      omega
    have h₁ := inverse (show 0 < H d n+1 by omega) d n
    have h₂ := inverse (show 0 < H d n+1 by omega) d (n+1)
    have ht : cut d (H d n+1) = n := by omega
    refine ⟨H d n+1, by omega, ?_, ?_⟩
    · unfold cut at ht
      omega
    · rw [sum_rank]
      omega

theorem unique {a b : ℕ → ℕ} (ha : Greedy d a) (hb : Greedy d b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [ha.zero, hb.zero]
    | succ n =>
      have he := ih n (by omega)
      rcases lt_trichotomy (a (n+1)) (b (n+1)) with h | h | h
      · obtain ⟨r, hr, hrd, hx⟩ := hb.least n _ (he ▸ ha.step n) h
        rw [← ih r (by omega), ← ih (r+d) hrd] at hx
        exact (ha.avoid _ r hr hrd hx).elim
      · exact h
      · obtain ⟨r, hr, hrd, hx⟩ := ha.least n _ (he.symm ▸ hb.step n) h
        rw [ih r (by omega), ih (r+d) hrd] at hx
        exact (hb.avoid _ r hr hrd hx).elim

end Jump
