import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-! The positions 0,1,3. Again a(0)=0 is a sentinel. -/
namespace ThreeOffsets

/-- The literal positive-integer greedy rule. The first terms have no earlier
triple to test. Sums involving the new term exceed it. -/
structure Greedy (a : ℕ → ℕ) : Prop where
  zero : a 0 = 0
  step : ∀ n, a n < a (n+1)
  avoid : ∀ n j, 0 < j → j + 3 < n → a n ≠ a j + a (j+1) + a (j+3)
  least : ∀ n x, a n < x → x < a (n+1) →
    ∃ j, 0 < j ∧ j + 3 < n+1 ∧ x = a j + a (j+1) + a (j+3)

def H : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := H n + 1
    if h : j+3 < n+1 then
      if 2*j+4+H j+H (j+1)+H (j+3) ≤ n then j else j-1
    else j-1
termination_by n => n
decreasing_by all_goals simp_all <;> omega

def term (n : ℕ) := n + H n
def cut (j : ℕ) := 2*j+4+H j+H (j+1)+H (j+3)

variable {n j : ℕ}

@[simp] theorem h_zero : H 0 = 0 := by rw [H]

theorem h_step (n : ℕ) : H (n+1) =
    if cut (H n + 1) ≤ n then H n + 1 else H n := by
  conv => lhs; rw [H]
  unfold cut
  dsimp
  split_ifs <;> omega

theorem h_step_bounds (n : ℕ) :
    H n ≤ H (n+1) ∧ H (n+1) ≤ H n + 1 := by
  rw [h_step]
  split <;> omega

theorem h_mono : Monotone H :=
  monotone_nat_of_le_succ fun n => (h_step_bounds n).1

theorem h_lip (n t : ℕ) : H (n+t) ≤ H n+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    have := h_step_bounds (n+t)
    omega

theorem cut_mono : StrictMono cut := by
  intro a b hab
  have ha := h_mono hab.le
  have hb := h_mono (Nat.add_le_add_right hab.le 1)
  have hc := h_mono (Nat.add_le_add_right hab.le 3)
  unfold cut
  omega

/-- The exact inverse relation. Its index is positive because 0 is the sentinel. -/
theorem inverse (hj : 0 < j) (n : ℕ) : j ≤ H n ↔ cut j < n := by
  induction n generalizing j with
  | zero => simp [hj.ne']
  | succ n ih =>
    have hnext : n ≤ cut (H n + 1) :=
      Nat.le_of_not_lt (fun h => by have := (ih (j := H n+1) (by omega)).mpr h; omega)
    rw [h_step]
    by_cases h : j ≤ H n
    · have := (ih hj).mp h
      split <;> omega
    · rcases Nat.eq_or_lt_of_le (show H n+1 ≤ j by omega) with he | hl
      · subst j
        split <;> omega
      · have := cut_mono hl
        split <;> omega

theorem h_lt {n : ℕ} (hn : 0 < n) : H n < n := by
  by_contra! h
  have := (inverse hn n).mp h
  unfold cut at this
  omega

theorem sum_rank (j : ℕ) : term j + term (j+1) + term (j+3) = cut j+j := by
  unfold term cut
  omega

theorem greedy_term : Greedy (term) where
  zero := by simp [term]
  step n := by
    have := h_step_bounds n
    unfold term
    omega
  avoid n j hj _ := by
    rw [sum_rank]
    have := inverse hj n
    unfold term
    omega
  least n x hx hy := by
    unfold term at hx hy
    have hj : H (n+1) = H n + 1 := by
      have := h_step_bounds n
      omega
    have h₁ := inverse (show 0 < H n+1 by omega) n
    have h₂ := inverse (show 0 < H n+1 by omega) (n+1)
    have ht : cut (H n+1) = n := by omega
    refine ⟨H n+1, by omega, ?_, ?_⟩
    · unfold cut at ht
      omega
    · rw [sum_rank]
      omega

theorem unique {a b : ℕ → ℕ} (ha : Greedy a) (hb : Greedy b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [ha.zero, hb.zero]
    | succ n =>
      have he := ih n (by omega)
      rcases lt_trichotomy (a (n+1)) (b (n+1)) with h | h | h
      · obtain ⟨r, hr, hrd, hx⟩ := hb.least n _ (he ▸ ha.step n) h
        rw [← ih r (by omega), ← ih (r+1) (by omega), ← ih (r+3) hrd] at hx
        exact (ha.avoid _ r hr hrd hx).elim
      · exact h
      · obtain ⟨r, hr, hrd, hx⟩ := ha.least n _ (he.symm ▸ hb.step n) h
        rw [ih r (by omega), ih (r+1) (by omega), ih (r+3) hrd] at hx
        exact (hb.avoid _ r hr hrd hx).elim

end ThreeOffsets
