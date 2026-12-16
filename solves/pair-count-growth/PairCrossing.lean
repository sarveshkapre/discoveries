import PairGuards

/-! A bound B guards values, while n is the last old index (starting from zero). -/
namespace PairCount

def Guard (n B : ℕ) : Prop := ∀ t, 6 ≤ t → t ≤ B → 8 ≤ pairs t (history n)

theorem stable {m n B : ℕ} (g : Guard n B) (h : n ≤ m) : Guard m B := by
  intro t low high
  exact Nat.le_trans (g t low high) (monotone_pairs t h)

theorem protected_step {n B j : ℕ} (g : Guard n B) (hn : 2 ≤ n)
    (h : n < j) (lo : 6 ≤ a j) (hi : a j ≤ B) : 10 ≤ a (j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    have pa := stable g (show n ≤ j by omega) _ lo hi
    have fix := (history_fixed j (by omega)).1.1
    rw [recurrence (j+1), extend j, pairs, zero_mates, fix]
    omega

theorem protected_block {n B m : ℕ} (g : Guard n B) (hn : 2 ≤ n)
    (h : n < m) (seed : 10 ≤ a (n+1))
    (cap : ∀ j, n < j → j < m → a j ≤ B) : 10 ≤ a m := by
  induction m, h using Nat.le_induction with
  | base => exact seed
  | succ m h ih =>
    have h₁ := ih (fun j lo hi => cap j lo (by omega))
    exact protected_step g hn h (by omega) (cap m h (by omega))

theorem first_return {n B m : ℕ} (g : Guard n B) (hn : 2 ≤ n)
    (h : n < m) (h₀ : 6 ≤ a m) (bad : a (m+1) < 10) : B < a m := by
  by_cases hi : a m ≤ B
  · have := protected_step g hn h h₀ hi
    omega
  · omega

/-- Checkpoints need not be consecutive. The extra term at each checkpoint
    is covered by the previous interval. -/
theorem checkpoints (p b : ℕ → ℕ) (lo : 2 ≤ p 0)
    (inc : ∀ k, p k < p (k+1)) (seed : 10 ≤ a (p 0 + 1))
    (holds : ∀ k, Guard (p k) (b k))
    (cap : ∀ k j, p k < j → j ≤ p (k+1) → a j ≤ b k) :
    ∀ m, p 0 < m → 10 ≤ a m := by
  have lower (k : ℕ) : p 0 + k ≤ p k := by
    induction k with
    | zero => omega
    | succ k ih => have := inc k; omega
  have stage (k : ℕ) : ∀ m, p 0 < m → m ≤ p k + 1 → 10 ≤ a m := by
    induction k with
    | zero =>
      intro m hl hh
      rw [show m = p 0 + 1 by omega]
      exact seed
    | succ k ih =>
      intro m hl hh
      by_cases h : m ≤ p k
      · exact ih m hl (by omega)
      have h₁ := lower k
      have h₂ := ih (p k + 1) (by omega) (by omega)
      exact protected_block (holds k) (by omega) (by omega) h₂
        (fun j hj hjm => cap k j hj (by omega))
  intro m h
  exact stage m m h (by have := lower m; omega)

#print axioms protected_step
#print axioms first_return
#print axioms checkpoints

end PairCount
