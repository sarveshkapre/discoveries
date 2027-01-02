import Mathlib
import Blocks

/-!
# Arithmetic of trailing zeros

The digit lemmas, factorial identities, linear bounds and tail induction
below are adapted from ryamauchi's proof for a different sequence in which
terms may repeat. Here the scale, list, order and cutoff have changed.
-/

namespace StrictFactorial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
def ds (n : ℕ) : ℕ := (Nat.digits 5 n).sum

theorem ds_zero : ds 0 = 0 := by simp [ds]

theorem ds_step (n : ℕ) : ds n = n % 5 + ds (n / 5) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [ds]
  · have hx : n % 5 ≠ 0 ∨ n / 5 ≠ 0 := by omega
    have e := Nat.digits_add 5 (by norm_num) (n % 5) (n / 5) (Nat.mod_lt _ (by norm_num)) hx
    rw [Nat.mod_add_div] at e
    unfold ds
    rw [e, List.sum_cons]

theorem ds_5 (x d : ℕ) (hd : d < 5) : ds (5 * x + d) = d + ds x := by
  rw [ds_step (5 * x + d)]
  have h1 : (5 * x + d) % 5 = d := by omega
  have h2 : (5 * x + d) / 5 = x := by omega
  rw [h1, h2]

theorem ds_blk : ∀ m u r, r < 5 ^ m → ds (u * 5 ^ m + r) = ds u + ds r := by
  intro m
  induction m with
  | zero =>
    intro u r hr
    have h0 : r = 0 := by simpa using hr
    rw [h0, pow_zero, mul_one, add_zero, ds_zero, add_zero]
  | succ m ih =>
    intro u r hr
    have hr' : r / 5 < 5 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hr
    have e : u * 5 ^ (m + 1) + r = 5 * (u * 5 ^ m + r / 5) + r % 5 := by
      conv_lhs => rw [← Nat.mod_add_div r 5]
      ring
    rw [e, ds_5 _ _ (Nat.mod_lt _ (by norm_num)), ih u (r / 5) hr', ds_step r]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
theorem five_four (N : ℕ) : 4 * padicValNat 5 (Nat.factorial N) = N - ds N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := sub_one_mul_padicValNat_factorial (p := 5) N
  simpa [ds] using this

theorem v25 (N : ℕ) : padicValNat 5 (Nat.factorial N) ≤ padicValNat 2 (Nat.factorial N) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [padicValNat_factorial (p := 5) (b := N + 1) (Nat.lt_succ_of_le (Nat.log_le_self 5 N)),
    padicValNat_factorial (p := 2) (b := N + 1) (Nat.lt_succ_of_le (Nat.log_le_self 2 N))]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (by norm_num) i) (by positivity)

theorem dvd_of_le4 (N e : ℕ) (h : 4 * e ≤ N - ds N) : 10 ^ e ∣ Nat.factorial N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h5 : e ≤ padicValNat 5 (Nat.factorial N) := by have := five_four N; omega
  have hne : Nat.factorial N ≠ 0 := Nat.factorial_ne_zero N
  have d5 : 5 ^ e ∣ Nat.factorial N := (padicValNat_dvd_iff_le hne).2 h5
  have d2 : 2 ^ e ∣ Nat.factorial N := (padicValNat_dvd_iff_le hne).2 (h5.trans (v25 N))
  rw [show (10 : ℕ) ^ e = 2 ^ e * 5 ^ e by rw [← mul_pow]; norm_num]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) d2 d5

theorem le4_of_dvd (N e : ℕ) (h : 10 ^ e ∣ Nat.factorial N) : 4 * e ≤ N - ds N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have d5 : 5 ^ e ∣ Nat.factorial N := (pow_dvd_pow_of_dvd (by norm_num : (5 : ℕ) ∣ 10) e).trans h
  have h1 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero N)).1 d5
  have h2 := five_four N
  omega

theorem ds_le : ∀ D N, N < 5 ^ D → ds N ≤ 4 * D := by
  intro D
  induction D with
  | zero =>
    intro N h
    have h0 : N = 0 := by simpa using h
    rw [h0, ds_zero]
  | succ D ih =>
    intro N h
    rw [ds_step]
    have h1 : N / 5 < 5 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
    have h2 := ih _ h1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
theorem lin_le (a i k : ℕ) (h : 4 * scale ≤ a * i) : 4 * scale * (k / a) ≤ k * i := by
  calc 4 * scale * (k / a) ≤ a * i * (k / a) := Nat.mul_le_mul_right _ h
    _ = i * ((k / a) * a) := by ring
    _ ≤ i * k := Nat.mul_le_mul_left _ (Nat.div_mul_le_self k a)
    _ = k * i := by ring

def floorSum (l : List (ℕ × ℕ)) (k : ℕ) : ℕ := (l.map (fun p => k / p.1)).sum

theorem lin_all : ∀ (l : List (ℕ × ℕ)) (k : ℕ), (∀ p ∈ l, 4 * scale ≤ p.1 * p.2) →
    4 * scale * floorSum l k ≤ k * (l.map Prod.snd).sum
  | [], k, _ => by simp [floorSum]
  | (a, i) :: t, k, h => by
    have h1 := lin_le a i k (h (a, i) (by simp))
    have h2 := lin_all t k (fun p hp => h p (by simp [hp]))
    simp only [floorSum, List.map_cons, List.sum_cons] at h2 ⊢
    nlinarith

/-- The order of summation is immaterial. The scan uses the largest terms first. -/
theorem floorSum_eq (k : ℕ) :
    (choices.map (fun d => k / d)).sum = floorSum weights k := by
  have h : choices = (weights.map Prod.fst).reverse := by decide +kernel
  rw [h, List.map_reverse, List.sum_reverse, List.map_map]
  rfl

theorem weights_valid : ∀ p ∈ weights, 4 * scale ≤ p.1 * p.2 := by decide +kernel

theorem weight_sum : (weights.map Prod.snd).sum + 25829 = scale := by decide +kernel

/-- Rewriting Legendre's formula leaves three spare units in a strict test. -/
def Good (n : ℕ) : Prop := ds n + 4 * floorSum weights (n - 9) ≤ n - 8

theorem strict_test (n : ℕ) (hn : 10 ≤ n)
    (h : ds n + 4 * floorSum weights (n - 9) < (n - 9) + 5) : Good n := by
  have h5 := five_four n
  unfold Good
  omega

theorem scale_pos : 0 < scale := by decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
theorem tail_start : ∀ D, 24 ≤ D → scale * (4 * (D + 1)) ≤ 25829 * (5 ^ D - 9) + scale := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => decide +kernel
  | succ D hD ih =>
    have h5 : 59604644775390625 ≤ 5 ^ D :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 5 > 0) hD)
    rw [pow_succ]
    generalize 5 ^ D = X at *
    unfold scale at *
    omega

theorem tail_one (D : ℕ) (hD : 24 ≤ D) (N : ℕ) (h1 : 5 ^ D ≤ N) (h2 : N < 5 ^ (D + 1)) : Good N := by
  have hds := ds_le (D + 1) N h2
  have hF := tail_start D hD
  have h5 : 59604644775390625 ≤ 5 ^ D :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 5 > 0) hD)
  have hlin := lin_all weights (N - 9) weights_valid
  have hs := weight_sum
  unfold Good
  generalize floorSum weights (N - 9) = T at *
  generalize (weights.map Prod.snd).sum = M at *
  generalize 5 ^ D = X at *
  have e1 : N - 8 = (N - 9) + 1 := by omega
  have e2 : (N - 9) * M + (N - 9) * 25829 = (N - 9) * scale := by rw [← mul_add, hs]
  have e3 : 25829 * (X - 9) ≤ 25829 * (N - 9) := Nat.mul_le_mul_left _ (by omega)
  have e4 : scale * ds N ≤ scale * (4 * (D + 1)) := Nat.mul_le_mul_left _ hds
  have hgoal : scale * (ds N + 4 * T) ≤ scale * ((N - 9) + 1) := by nlinarith
  rw [e1]
  exact Nat.le_of_mul_le_mul_left hgoal scale_pos

theorem tail_le : ∀ D, 24 ≤ D → ∀ N, 5 ^ 24 ≤ N → N < 5 ^ (D + 1) → Good N := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => intro N h1 h2; exact tail_one 24 le_rfl N h1 h2
  | succ D hD ih =>
    intro N h1 h2
    by_cases h : N < 5 ^ (D + 1)
    · exact ih N h1 h
    · exact tail_one (D + 1) (by omega) N (by omega) h2

theorem tail (N : ℕ) (h : 5 ^ 24 ≤ N) : Good N :=
  tail_le (N + 24) (by omega) N h
    (lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega)))

end StrictFactorial
