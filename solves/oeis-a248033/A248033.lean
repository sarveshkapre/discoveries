import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A248033: divisibility of a sum of two squared Fibonacci numbers

For every split of an odd self-Fibonacci number, Catalan's identity supplies
the desired divisibility. Powers of five provide such numbers at every scale.
-/

namespace SquaredFibonacci

/-- A248033 searches for the least positive k satisfying this condition. -/
def Witness (n k : ℕ) : Prop :=
  0 < k ∧ k + n ∣ Nat.fib n ^ 2 + Nat.fib k ^ 2

/-- The factor of five in the quintuple-index identity (cf. A023172). -/
lemma quintuple (m : ℤ) : 5 * Int.fib m ∣ Int.fib (5 * m) := by
  let x := Int.fib m
  let y := Int.fib (m - 1)
  have hm : Int.fib (m + 1) = x + y := by
    have h := Int.fib_add_two (m - 1)
    rw [show m - 1 + 2 = m + 1 by ring, sub_add_cancel, add_comm (Int.fib (m - 1))] at h
    exact h
  have step (s : ℤ) : Int.fib (s + m) = y * Int.fib s + x * Int.fib (s + 1) := by
    rw [add_comm s m, Int.fib_add]
  have next (s : ℤ) :
      Int.fib (s + m + 1) = x * Int.fib s + (x + y) * Int.fib (s + 1) := by
    rw [show s + m + 1 = (m + 1) + s by ring, Int.fib_add, add_sub_cancel_right, hm]
  refine ⟨x ^ 4 + 3 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4, ?_⟩
  rw [show 5 * m = m + m + m + m + m by ring]
  simp only [step, next, hm]
  unfold x
  ring

/-- Every power of five divides the Fibonacci number of that index. -/
lemma power_five (e : ℕ) : 5 ^ e ∣ Nat.fib (5 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    refine (mul_dvd_mul_left 5 ih).trans ?_
    rw [← Int.natCast_dvd_natCast, Int.natCast_mul, ← Int.fib_natCast,
      ← Int.fib_natCast, Int.natCast_mul]
    exact quintuple _

/-- Split an odd self-Fibonacci index in any way with positive second part. -/
theorem split_index {n k : ℕ} (hk : 0 < k) (ho : Odd (k + n))
    (hd : k + n ∣ Nat.fib (k + n)) : Witness n k := by
  refine ⟨hk, ?_⟩
  have hc := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul ((k + n : ℕ) : ℤ) (-(k : ℤ))
  have hs : Int.fib (-(k : ℤ)) ^ 2 = Int.fib k ^ 2 := by
    rw [Int.fib_neg]
    split <;> simp
  rw [Int.natAbs_natCast, ho.neg_one_pow, hs,
    show ((k + n : ℕ) : ℤ) + -(k : ℤ) = n by omega] at hc
  rw [← Int.natCast_dvd_natCast, Int.natCast_add (Nat.fib n ^ 2),
    Int.natCast_pow, Int.natCast_pow, ← Int.fib_natCast, ← Int.fib_natCast]
  have hh : ((k + n : ℕ) : ℤ) ∣ Int.fib (k + n : ℕ) := by
    rw [Int.fib_natCast, Int.natCast_dvd_natCast]
    exact hd
  have he : Int.fib n ^ 2 + Int.fib k ^ 2 =
      Int.fib (k + n : ℕ) * Int.fib (((k + n : ℕ) : ℤ) + 2 * -(k : ℤ)) := by
    linarith only [hc]
  rw [he]
  exact dvd_mul_of_dvd_left hh _

theorem at_power {n e : ℕ} (h : n < 5 ^ e) : Witness n (5 ^ e - n) := by
  apply split_index (by omega)
  · rw [Nat.sub_add_cancel h.le]
    exact (by decide : Odd 5).pow
  · rw [Nat.sub_add_cancel h.le]
    exact power_five e

/-- There are witnesses beyond every bound, with n fixed. -/
theorem unbounded (n b : ℕ) : ∃ k > b, Witness n k := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 5) (n + b)
  exact ⟨_, Nat.lt_sub_of_add_lt (by omega : b + n < 5 ^ (Nat.log 5 (n + b)).succ),
    at_power (by omega)⟩

/-- The first power of five above n already yields the uniform bound. -/
theorem bounded {n : ℕ} (hn : 0 < n) : ∃ k, Witness n k ∧ k ≤ 4 * n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 5) n
  refine ⟨_, at_power h, ?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 5 hn.ne'
  omega

/-- The minimum in A248033 exists at every positive input and is at most 4n. -/
theorem least {n : ℕ} (hn : 0 < n) :
    ∃ m, IsLeast {k : ℕ | Witness n k} m ∧ m ≤ 4 * n := by
  classical
  obtain ⟨k, hk, hu⟩ := bounded hn
  have hex : ∃ j, Witness n j := ⟨k, hk⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩,
    (Nat.find_min' hex hk).trans hu⟩

/-- For odd positive totals, the self-divisibility condition is also necessary
if the construction is to work for *every* split, allowing the first part zero. -/
theorem all_splits {m : ℕ} (hm : Odd m) :
    (∀ n k, k + n = m → 0 < k → Witness n k) ↔ m ∣ Nat.fib m := by
  constructor
  · obtain ⟨t, rfl⟩ := hm
    intro h
    have hd := (h t (t + 1) (by omega) (Nat.succ_pos t)).2
    rw [show t + 1 + t = 2 * t + 1 by omega, add_comm (Nat.fib t ^ 2)] at hd
    rwa [Nat.fib_two_mul_add_one]
  · rintro hd n k rfl hk
    exact split_index hk hm hd

end SquaredFibonacci
