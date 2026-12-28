import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first totient coincidence at a shift of six multiples

Jonathan Sondow and Michel Marcus, A217619 and A217140.
Let p be the least prime not dividing 6n. We show that the least
positive multiple m of n with φ(m) = φ(m + 6n) is 6n(p - 1).
-/

open Nat

namespace EqualTotients

variable {n p q k x y N : ℕ}

private theorem missing (n : ℕ) (hn : 0 < n) : ∃ p, p.Prime ∧ ¬p ∣ n := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, h, fun e => by have := Nat.le_of_dvd hn e; omega⟩

/-- The first prime not already present after adjoining the divisors of six. -/
def first (n : ℕ) (hn : 0 < n) := Nat.find (missing (6 * n) (by omega))

private theorem scale_iff (hp : p.Prime) (h : p ∣ x ↔ p ∣ y) :
    (totient (p * x) = totient (p * y)) ↔ totient x = totient y := by
  by_cases hx : p ∣ x
  · rw [totient_mul_of_prime_of_dvd hp hx, totient_mul_of_prime_of_dvd hp (h.mp hx)]
    exact ⟨Nat.eq_of_mul_eq_mul_left hp.pos, congrArg (p * ·)⟩
  · rw [totient_mul_of_prime_of_not_dvd hp hx,
      totient_mul_of_prime_of_not_dvd hp (mt h.mpr hx)]
    exact ⟨Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega), congrArg ((p - 1) * ·)⟩

/-- Multiplying the two arguments by six changes both totients by the same factor. -/
private theorem scale (k n : ℕ) :
    totient (k * (6 * n)) = totient ((k + 6) * (6 * n)) ↔
      totient (k * n) = totient (k * n + 6 * n) := by
  have h₂ : 2 ∣ k * n ↔ 2 ∣ k * n + 6 * n := by omega
  have h₃ : 3 ∣ 2 * (k * n) ↔ 3 ∣ 2 * (k * n + 6 * n) := by omega
  rw [show k * (6 * n) = 3 * (2 * (k * n)) by ring,
    show (k + 6) * (6 * n) = 3 * (2 * (k * n + 6 * n)) by ring,
    scale_iff prime_three h₃, scale_iff prime_two h₂]

private theorem supported (k : ℕ) (h : ∀ q, q.Prime → q ∣ k → q ∣ N) :
    totient (k * N) = k * totient N := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · simp [h0]
    by_cases h1 : k = 1
    · simp [h1]
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
    have hqN := h q hq hd
    obtain ⟨d, rfl⟩ := hd
    have hlt : d < q * d := by
      have hd : 0 < d := Nat.pos_of_ne_zero (fun e => h0 (by rw [e, mul_zero]))
      exact lt_mul_of_one_lt_left hd hq.one_lt
    rw [mul_assoc, totient_mul_of_prime_of_dvd hq (dvd_mul_of_dvd_right hqN d),
      ih d hlt (fun b hb e => h b hb (dvd_mul_of_dvd_right e q)), mul_assoc]

private structure Missing (N p : ℕ) : Prop where
  prime : p.Prime
  absent : ¬p ∣ N
  minimal : ∀ q, q.Prime → ¬q ∣ N → p ≤ q

private theorem first_spec (hn : 0 < n) : Missing (6 * n) (first n hn) := by
  have h := Nat.find_spec (missing (6 * n) (by omega))
  exact ⟨h.1, h.2, fun _ hq he => Nat.find_min' _ ⟨hq, he⟩⟩

private theorem five (h : Missing N p) (hN : 6 ∣ N) : 5 ≤ p := by
  have := h.prime.two_le
  have odd := h.prime.eq_two_or_odd
  have := h.absent
  by_contra! e
  have : p = 2 ∨ p = 3 := by omega
  rcases this with rfl|rfl <;> omega

/-- Below 6p, the loss relative to linear scaling is at most five units of φ(N). -/
private theorem defect (h : Missing N p) (hN : 6 ∣ N) (hk : k < 6 * p) :
    ∃ d ≤ 5, totient (k * N) + d * totient N = k * totient N := by
  by_cases hk0 : k = 0
  · exact ⟨0, by decide, by simp [hk0]⟩
  by_cases hs : ∀ q, q.Prime → q ∣ k → q ∣ N
  · exact ⟨0, by decide, by simp [supported k hs]⟩
  push Not at hs
  obtain ⟨q, hq, ⟨d, rfl⟩, hab⟩ := hs
  have hp := five h hN
  have hpq := h.minimal q hq hab
  have hd : d < 6 := by
    by_contra! e
    have := Nat.mul_le_mul hpq e
    rw [mul_comm p] at this
    omega
  have aux : ∀ b, b.Prime → b ∣ d → b ∣ q * N := by
    intro b hb hbd
    by_cases hbN : b ∣ N
    · exact dvd_mul_of_dvd_right hbN _
    have hpb := h.minimal b hb hbN
    have hz : d ≠ 0 := fun e => hk0 (by simp [e])
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hbd
    have hd' : d = 5 := by omega
    rw [hd', mul_comm] at hk
    have : b = q := by omega
    exact this ▸ dvd_mul_right q N
  refine ⟨d, by omega, ?_⟩
  rw [mul_comm q d, mul_assoc, supported d aux, totient_mul_of_prime_of_not_dvd hq hab]
  have eq := Nat.sub_add_cancel (show 1 ≤ q by have := hq.two_le; omega)
  rw [← mul_assoc, ← add_mul, ← Nat.mul_succ, Nat.succ_eq_add_one, eq]

private theorem first_hit (h : Missing N p) (hN : 6 ∣ N) :
    totient (6 * (p - 1) * N) = totient ((6 * (p - 1) + 6) * N) := by
  have hp := five h hN
  have s : ∀ q, q.Prime → q ∣ p - 1 → q ∣ N := by
    intro q hq e
    by_contra! he
    have := h.minimal q hq he
    have := Nat.le_of_dvd (by omega : 0 < p - 1) e
    omega
  have times_six (z : ℕ) : totient (6 * (z * N)) = 6 * totient (z * N) :=
    supported _ (fun _ _ hq => dvd_mul_of_dvd_right (hq.trans hN) _)
  rw [show 6 * (p - 1) + 6 = 6 * p by omega, mul_assoc, mul_assoc 6 p N,
    times_six, times_six, supported _ s, totient_mul_of_prime_of_not_dvd h.prime h.absent]

private theorem no_earlier (h : Missing N p) (hN : 6 ∣ N) (hpos : 0 < N)
    (hk : k < 6 * (p - 1)) : totient (k * N) < totient ((k + 6) * N) := by
  have hp := five h hN
  obtain ⟨x, _, hx⟩ := defect h hN (show k < 6 * p by omega)
  obtain ⟨y, hy, he⟩ := defect h hN (show k + 6 < 6 * p by omega)
  have hlt := Nat.mul_lt_mul_of_pos_right (show k + y < k + 6 by omega) (totient_pos.mpr hpos)
  rw [add_mul] at hlt
  omega

/-- Least positive multiple in the question, with the exact shift 6n. -/
def LeastHit (n m : ℕ) : Prop :=
  0 < m ∧ n ∣ m ∧ totient m = totient (m + 6 * n) ∧
    ∀ z, 0 < z → n ∣ z → totient z = totient (z + 6 * n) → m ≤ z

theorem minimum (n : ℕ) (hn : 0 < n) :
    LeastHit n (6 * (first n hn - 1) * n) := by
  have h := first_spec hn
  have hN : 6 ∣ 6 * n := dvd_mul_right _ _
  have hp := five h hN
  refine ⟨Nat.mul_pos (by omega) hn, dvd_mul_left _ _, (scale _ _).mp (first_hit h hN), ?_⟩
  rintro z _ ⟨k, rfl⟩ hz
  rw [mul_comm n k] at hz ⊢
  apply Nat.mul_le_mul_right
  by_contra! hk
  exact (no_earlier h hN (by omega) hk).ne ((scale k n).mpr hz)

/-- The two OEIS values and the divisibility claim, for any least witness. -/
theorem quotients {m : ℕ} (hn : 0 < n) (hm : LeastHit n m) :
    m/n = 6 * (first n hn - 1) ∧ 12 ∣ m/n ∧ m/(12 * n) = (first n hn - 1)/2 := by
  have hc := minimum n hn
  have e := (hm.2.2.2 _ hc.1 hc.2.1 hc.2.2.1).antisymm (hc.2.2.2 _ hm.1 hm.2.1 hm.2.2.1)
  have h := first_spec hn
  have hp := five h (dvd_mul_right _ _)
  have odd := h.prime.eq_two_or_odd
  obtain ⟨z, hz⟩ : ∃ z, first n hn - 1 = 2 * z := ⟨(first n hn - 1)/2, by omega⟩
  rw [e, hz, Nat.mul_div_cancel _ hn, show 6 * (2 * z) * n = (12 * n) * z by ring,
    Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨rfl, by omega, rfl⟩

end EqualTotients
