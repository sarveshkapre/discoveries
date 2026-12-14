import OMAReductions.R_oeis_a248035_R1

namespace OMA.R_oeis_a248035_R1_H2_R1

/-- The remaining composites have a prime divisor occurring just once,
and this prime does not divide the cofactor's totient. -/
def H1 : Prop := ∀ p t : ℕ, p.Prime → 1 < t → 33 < p * t →
  ¬ p ∣ t → ¬ p ∣ t.totient →
  ∃ m : ℕ, 0 < m ∧ m ≤ (p * t)^2 ∧ m + p*t ∣ m.totient^2 + (p*t).totient^2

/-- Criterion for the diagonal witness: prime support suffices even with
arbitrarily large prime-power divisors of the input. -/
def H2 : Prop := ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → p ∣ n.totient) →
  n ∣ n.totient ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a248035_R1.H2 := by
  intro residual diagonal n hn hc
  by_cases h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n.totient
  · refine ⟨n, by omega, by nlinarith, ?_⟩
    simpa [two_mul] using Nat.mul_dvd_mul_left 2 (diagonal n h)
  · push_neg at h
    obtain ⟨p, hp, ⟨t, rfl⟩, hφ⟩ := h
    have ht : 1 < t := by
      by_contra! h
      interval_cases t <;> simp_all
    have hpt : ¬ p ∣ t := fun hd => hφ (by
      rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      exact dvd_mul_right p _)
    have hφt : ¬ p ∣ t.totient := fun hd => hφ
      (hd.trans (Nat.totient_dvd_of_dvd (dvd_mul_left t p)))
    exact residual p t hp ht hn hpt hφt

end OMA.R_oeis_a248035_R1_H2_R1
