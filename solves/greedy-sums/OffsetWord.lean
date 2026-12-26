import ThreeOffsets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A state stores the six differences H(n+i)-H(n), i=1,...,6. -/
namespace ThreeOffsets
open Nat

structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq, Repr

def state (n : ℕ) : State :=
  ⟨H (n+1)-H n, H (n+2)-H n, H (n+3)-H n, H (n+4)-H n,
   H (n+5)-H n, H (n+6)-H n⟩

def delta (n : ℕ) : ℤ := (cut n : ℤ) - 3*n
def State.g1 (w : State) := 2+w.b+w.d-w.c
def State.g2 (w : State) := 4+w.b+w.e-w.a
def State.g3 (w : State) := 6+w.d+w.f-w.a

def State.atRank (w : State) (k : ℕ) : ℕ :=
  if k < w.g1 then 0 else if k < w.g2 then 1 else if k < w.g3 then 2 else 3
def State.next (w : State) (h : ℕ) : State :=
  ⟨w.atRank (h+1), w.atRank (h+2), w.atRank (h+3),
   w.atRank (h+4), w.atRank (h+5), w.atRank (h+6)⟩
def State.weight (w : State) (h : ℕ) : ℤ :=
  3 + ((w.next h).a : ℤ) + (w.next h).c - h

theorem gap_data (n : ℕ) :
    cut (n+1) = cut n + (state n).g1 ∧ cut (n+2) = cut n + (state n).g2 ∧
    cut (n+3) = cut n + (state n).g3 ∧ cut (n+1)+6 ≤ cut (n+4) ∧
    (state n).g1 ≤ 5 := by
  have h0 := h_step_bounds n
  have h1 := h_step_bounds (n+1)
  have h2 := h_step_bounds (n+2)
  have h3 := h_step_bounds (n+3)
  have h4 := h_step_bounds (n+4)
  have h5 := h_step_bounds (n+5)
  have h6 := h_step_bounds (n+6)
  unfold State.g1 State.g2 State.g3 state cut
  norm_num only [Nat.add_assoc] at *
  omega

theorem exact_rank {n k : ℕ} (hn : 0 < n) (hk : k < (state n).g1+6) :
    H (cut n+1+k) = n+(state n).atRank k := by
  obtain ⟨e₁,e₂,e₃,e₄,_⟩ := gap_data n
  have h0 := inverse hn (cut n+1+k)
  have h1 := inverse (show 0 < n+1 by omega) (cut n+1+k)
  have h2 := inverse (show 0 < n+2 by omega) (cut n+1+k)
  have h3 := inverse (show 0 < n+3 by omega) (cut n+1+k)
  have h4 := inverse (show 0 < n+4 by omega) (cut n+1+k)
  unfold State.atRank
  split_ifs <;> omega

def child (n h : ℕ) := cut n+1+h

theorem follow {n h : ℕ} (hn : 0 < n) (hh : h < (state n).g1) :
    state (child n h) = (state n).next h ∧
    delta (child n h) = (state n).weight h - delta n := by
  have h₀ : H (child n h) = n := by
    unfold child
    rw [exact_rank hn (by omega), State.atRank, if_pos hh, add_zero]
  have hi (j : ℕ) (hj : j ≤ 6) :
      H (child n h+j) = n+(state n).atRank (h+j) := by
    rw [child, Nat.add_assoc, exact_rank hn (by omega)]
  constructor
  · rw [state]
    simp only [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
      hi 4 (by decide), hi 5 (by decide), hi 6 (by decide), h₀, Nat.add_sub_cancel_left]
    rfl
  · unfold delta
    rw [cut, hi 1 (by decide), hi 3 (by decide), h₀]
    unfold State.weight State.next child
    try dsimp only
    omega

end ThreeOffsets
