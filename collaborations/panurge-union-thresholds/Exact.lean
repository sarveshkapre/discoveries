import Upper
import Sharp
open Finset
namespace Panurge
theorem H_two (k : ℕ) : H (k+2) 2 = 1 + (k+2) + (k+2).choose 2 := by
  simp [H, sum_range_succ]

theorem six (k : ℕ) : IsLeast {s | Works 6 k s} ((k^2+5*k)/2+6) := by
  have calcEq : (k^2+5*k)/2+6 = H (k+2) 2 + 1 + 1 := by
    rw [H_two,Nat.choose_two_right,show k+2-1 = k+1 by omega,
      show (k+2)*(k+1) = k^2+3*k+2 by ring]
    omega
  rw [calcEq]
  constructor
  · rw [H_two]
    exact six_works k
  · intro s hs
    exact lower (d := 2) (u := 1) hs
#print axioms six
#print Works
end Panurge
