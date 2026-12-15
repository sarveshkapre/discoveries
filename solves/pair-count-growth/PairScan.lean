import PairGuards

/-! A descending scan computes the greatest lower endpoint admitted
    by a table of pointwise lower bounds. -/
namespace PairCount

def feasible (f : ℕ → ℕ) (u r z : ℕ) : Prop :=
  z ≤ r ∧ ∀ x, z ≤ x → x ≤ u → z ≤ f x

def scan (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | u+1, r => if r ≤ u+1 then scan f u (min r (f (u+1))) else r

theorem optimum (f : ℕ → ℕ) (u r : ℕ) :
    feasible f u r (scan f u r) ∧ ∀ z, feasible f u r z → z ≤ scan f u r := by
  induction u generalizing r with
  | zero =>
    rw [scan]
    exact ⟨⟨Nat.le_refl _, fun x hx hy => by omega⟩, fun _ h => h.1⟩
  | succ u ih =>
    rw [scan]
    split
    next h =>
      obtain ⟨⟨le, good⟩, best⟩ := ih (min r (f (u+1)))
      constructor
      · refine ⟨by omega, ?_⟩
        intro x hx hy
        by_cases he : x = u+1
        · rw [he]
          omega
        · exact good x hx (by omega)
      · rintro z ⟨hz, cond⟩
        have last := cond (u+1) (by omega) (by omega)
        exact best z ⟨by omega, fun x hx hy => cond x hx (by omega)⟩
    next h =>
      exact ⟨⟨Nat.le_refl _, fun x hx hy => by omega⟩, fun _ hc => hc.1⟩

def lower (n t : ℕ) := pairs t (history n) + 2

def barrier (n u : ℕ) := scan (lower n) u (min u (a (n+1)))

theorem lower_bound (n j : ℕ) (hn : 2 ≤ n) (hj : n < j) :
    lower n (a j) ≤ a (j+1) := by
  cases j with
  | zero => omega
  | succ j =>
    have hp := monotone_pairs (a (j+1)) (show n ≤ j by omega)
    rw [lower, recurrence (j+1), extend j, pairs, zero_mates, (history_fixed j (by omega)).1.1]
    omega

theorem no_return (n u m : ℕ) (hn : 2 ≤ n) (hm : n < m)
    (cap : ∀ j, n < j → j < m → a j ≤ u) : barrier n u ≤ a m := by
  have h := (optimum (lower n) u (min u (a (n+1)))).1
  unfold barrier
  induction m, hm using Nat.le_induction with
  | base => exact Nat.le_trans h.1 (Nat.min_le_right _ _)
  | succ m hm ih =>
    have h₁ := ih (fun j hj h₃ => cap j hj (by omega))
    have h₂ := h.2 (a m) h₁ (cap m hm (by omega))
    exact Nat.le_trans h₂ (lower_bound n m hn hm)

/-- The smallest possible new output at t after arbitrary
    intervening values is attained with no intervening values. -/
theorem robust {n u r : ℕ} (hn : 2 ≤ n) :
    feasible (lower n) u (min u (a (n+1))) r ↔
    r ≤ u ∧ r ≤ a (n+1) ∧ ∀ t, r ≤ t → t ≤ u →
      ∀ e : List ℕ, r ≤ pairs t (t :: (e ++ history n)) := by
  have h₀ := (history_fixed n hn).1.1
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨by omega, by omega, ?_⟩
    intro t ht hi e
    have h₁ := h t ht hi
    unfold lower at h₁
    have h₂ := pairs_prepend t (history n) e
    have h₃ := mates_prepend 0 0 (history n) e
    rw [pairs, zero_mates]
    omega
  · rintro ⟨l, h, hl⟩
    refine ⟨by omega, ?_⟩
    intro t ht hi
    have he := hl t ht hi []
    rw [List.nil_append, pairs, zero_mates, h₀] at he
    exact he

#print axioms optimum
#print axioms no_return
#print axioms robust

end PairCount
