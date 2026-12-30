module

public import SquareTiling
public import SquareContinuum
public import SquareThreshold

@[expose] public section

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
