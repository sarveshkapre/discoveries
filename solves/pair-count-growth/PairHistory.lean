import Mathlib.Data.Nat.Basic

/-! Histories are newest first. The index of the first term is zero. -/
namespace PairCount

def mates (x t : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if x + y = t then 1 else 0) + mates x t ys

def pairs (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => pairs t ys + mates y t ys

def history : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let l := history n
    pairs (l.headD 0) l :: l

def a (n : ℕ) := (history n).headD 0

theorem recurrence (n : ℕ) : a (n+1) = pairs (a n) (history n) := by
  simp [a, history, List.headD]

theorem extend (n : ℕ) : history (n+1) = a (n+1) :: history n := by
  rw [recurrence]
  rfl

theorem zero_mates (t : ℕ) (l : List ℕ) : mates t t l = mates 0 0 l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [mates, ih]

theorem one_mates {t : ℕ} (ht : 1 ≤ t) (l : List ℕ) :
    mates (t-1) t l = mates 0 1 l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have h : t - 1 + y = t ↔ 0 + y = 1 := by omega
    simp only [mates, h, ih]

def fixed (l : List ℕ) := mates 0 0 l = 2 ∧ mates 0 1 l = 1

theorem fixed_cons {l : List ℕ} {x : ℕ} (h : fixed l) (hx : 2 ≤ x) :
    fixed (x :: l) := by
  unfold fixed at *
  simp only [mates, Nat.zero_add, ite_eq_right (show x ≠ 0 by omega), ite_eq_right (show x ≠ 1 by omega)]
  exact h

theorem history_fixed (n : ℕ) (hn : 2 ≤ n) : fixed (history n) ∧ 2 ≤ a (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => unfold fixed; decide
  | succ n hn ih =>
    constructor
    · rw [extend]
      exact fixed_cons ih.1 ih.2
    · rw [recurrence (n+1), extend n, pairs, zero_mates, ih.1.1]
      omega

theorem monotone_pairs (t : ℕ) {i j : ℕ} (hij : i ≤ j) :
    pairs t (history i) ≤ pairs t (history j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    rw [extend j, pairs]
    omega

theorem growth (i j : ℕ) (hl : 2 ≤ i) (hij : i < j) (he : a j = a i) :
    a (i+1) + 2 ≤ a (j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    have lo : 2 ≤ j := by omega
    have h := monotone_pairs (a i) (show i ≤ j by omega)
    rw [recurrence i, recurrence (j+1), extend j, pairs, zero_mates,
        (history_fixed j lo).1.1, he]
    omega

#print axioms history_fixed
#print axioms growth

end PairCount
