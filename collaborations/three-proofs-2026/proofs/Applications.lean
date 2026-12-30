import ElectionSearch
import SquareTiling
import SquareContinuum
import SquareThreshold
import QuetBudget

/-!
# Applications of the public interfaces

These results only use imports. In particular the square counts below
are for complete lists that actually tile every cell of the board.
-/

namespace LastEven

/-- The square-root envelope has excursions of at least sixth-root size. -/
theorem sixth_root (N : ℕ) : ∃ n : ℕ, N < n ∧
    (n:ℝ)^(1/6:ℝ)/6 ≤ 4*(a n:ℝ) - n - 1 - Real.sqrt (2*(n:ℝ)+1) := by
  obtain ⟨n,hlo,_,he,hu⟩ := large_surplus (N+1) (Nat.succ_pos _)
  have hN : N+1 ≤ (N+1)^3 := Nat.le_self_pow (by decide) _
  have hg : 256*(N+1)^3 ≤ (256*(N+1)^3)^2 := Nat.le_self_pow (by decide) _
  refine ⟨n,by omega,?_⟩
  have h : (n:ℝ) ≤ (6*((N+1:ℕ):ℝ))^6 := by exact_mod_cast hu
  have hi := Real.rpow_le_rpow (Nat.cast_nonneg _) h (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((6:ℕ):ℝ)*(1/6:ℝ)=1 by norm_num,Real.rpow_one] at hi
  linarith only [hi,he]

end LastEven

namespace LastEven.Search

theorem cutoff_votes : votes 342 = 95 ∧ votes 343 = 95 :=
  ⟨(votes_eq (by decide)).trans value_342,(votes_eq (by decide)).trans value_343⟩

theorem initial : votes 1 = 1 := by decide

end LastEven.Search

namespace SquareLists.Grid

theorem tiling_stability {n k : ℕ} (hn : 7 ≤ n) (hk : n^2/2+3 ≤ k) :
    (full n k).ncard = (full (n-1) (k+1-2*n)).ncard ∧
    (full n k).ncard = P ((n:ℤ)^2-k) := by
  rw [count_full,count_full]
  exact ⟨stable n k hn hk,unrestricted hn hk⟩

theorem tiling_sharp {n : ℕ} (hn : 7 ≤ n) :
    (full (n-1) (n^2/2+3-2*n)).ncard < (full n (n^2/2+2)).ncard := by
  rw [count_full,count_full]
  exact sharp n hn

theorem tiling_jump {n : ℕ} (hn : 12 ≤ n) :
    (full n (n^2/2+2)).ncard = (full (n-1) (n^2/2+3-2*n)).ncard + 1 := by
  rw [count_full,count_full]
  exact triangle_edge hn

end SquareLists.Grid

namespace Quet.Fast

theorem worked_example {b : ℕ → ℕ} (hb : FollowsRule b) : b 95 = 4118 := by
  rw [← value_of_rule hb 2 (by decide : 1 ≤ 95)]
  decide +kernel

theorem first_term {b : ℕ → ℕ} (hb : FollowsRule b) (k : ℕ) : value 1 k = b 1 :=
  value_of_rule hb k le_rfl

theorem depth_independent (k l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    value n k = value n l := (value_eq k hn).trans (value_eq l hn).symm

end Quet.Fast

namespace Quet.Cut

theorem five_terms : budget (10^100) = 5 := by
  have h : budget (10^100) ≤ 5 := budget_le_iff.mpr (by decide +kernel)
  have h' : ¬ budget (10^100) ≤ 4 := fun h => (by decide +kernel : ¬ 10^100 ≤ ceiling 4) (budget_le_iff.mp h)
  omega

end Quet.Cut
