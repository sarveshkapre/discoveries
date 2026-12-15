import Mathlib

/-! A uniform bound on edge losses among paths with specified endpoints. -/
namespace PathCoverage
variable {E W : Type*} [DecidableEq W]

theorem left_over (pool : Finset W) (bad : Finset E)
    (hit : E → Finset W) (M P R : ℕ) (size : pool.card = P)
    (pos : 1 < M) (small : ∀ i ∈ bad, (hit i).card * (M-1) ≤ P)
    (budget : R * (M-1) + bad.card * P ≤ P * (M-1)) :
    R ≤ (pool \ bad.biUnion hit).card := by
  have u : (bad.biUnion hit).card * (M-1) ≤ bad.card * P := by
    calc
      _ ≤ (∑ i ∈ bad, (hit i).card) * (M-1) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ i ∈ bad, (hit i).card * (M-1) := Finset.sum_mul ..
      _ ≤ ∑ _i ∈ bad, P := Finset.sum_le_sum small
      _ = _ := by simp
  have a : R + (bad.biUnion hit).card ≤ P := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M-1 by omega)
    rw [add_mul]
    omega
  have h := Finset.le_card_sdiff (t := pool) (s := bad.biUnion hit)
  omega

theorem uniform_budget {m M d j P t : ℕ} (_hm : 2 ≤ m) (hd : d+2 ≤ m)
    (hj : j ≤ d) (hM : m ≤ M) (hP : m*(m-1)*t ≤ P) :
    (m-d)*(m-d-1)*t*(M-1) + j*P ≤ P*(M-1) := by
  have x : (m-d)*(m-d-1)*t*(M-1) ≤ P*(M-1-j) := by
    have b : (m-d-1)*(M-1) ≤ (m-1)*(M-1-j) := by
      have a : j*(m-1) ≤ d*(M-1) := by gcongr
      rw [show m-d-1=m-1-d by omega, Nat.sub_mul, Nat.mul_sub (m-1) (M-1) j, mul_comm (m-1) j]
      exact Nat.sub_le_sub_left a _
    calc
      _ = (m-d)*((m-d-1)*(M-1))*t := by ring
      _ ≤ m*((m-1)*(M-1-j))*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) b)
      _ = m*(m-1)*t*(M-1-j) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  calc
    _ ≤ P*(M-1-j) + j*P := Nat.add_le_add_right x _
    _ = _ := by rw [mul_comm j,← mul_add,Nat.sub_add_cancel (by omega)]

theorem local_budgets :
    720 * 7 + 6 * 44100 ≤ 44100 * 7 ∧
    720 * 15 + 14 * 7452900 ≤ 7452900 * 15 ∧
    20160 * 7 + 3 * 44100 ≤ 44100 * 7 ∧
    20160 * 15 + 14 * 7452900 ≤ 7452900 * 15 := by decide

#print axioms left_over
#print axioms uniform_budget
#print axioms local_budgets
end PathCoverage
