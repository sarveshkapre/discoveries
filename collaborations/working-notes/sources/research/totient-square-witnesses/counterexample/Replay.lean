import Candidate

namespace TotientCounterexample

/-- Completeness of the two exhaustive checks with threshold N. -/
theorem of_two_exclusions
    (low : ∀ m, (∀ p : ℕ, p.Prime → p ∣ m → p ≤ N) → ¬ Witness m)
    (high : ∀ t : ℕ, 0 < t → t ≤ N → ∀ q : ℕ, q.Prime → N < q →
      t*q ≤ N^2 → t*q+N ∣ (t*241126)^2+(t.totient*(N+t))^2 → False) :
    ¬ (type_of% @OMA.S_oeis_a248035.main) := by
  apply disproof_of_exclusion
  intro m w
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ N
  · exact low m hs w
  · push Not at hs
    obtain ⟨q,hq,⟨t,rfl⟩,hbig⟩ := hs
    rw [Nat.mul_comm q t] at w
    obtain ⟨hpos,hbound,div⟩ := w
    have ht : 0 < t := by contrapose! hpos; simp [show t=0 by omega]
    have htN : t ≤ N := by
      by_contra! bigger
      have bad := Nat.mul_lt_mul_of_lt_of_le bigger (Nat.le_of_lt hbig) hq.pos
      nlinarith
    have hnot : ¬q ∣ t := fun hd => (by have := Nat.le_of_dvd ht hd; omega)
    have hd := cofactor_divisor hq hnot div
    rw [totient_N] at hd
    exact high t ht htN q hq hbig hbound hd

end TotientCounterexample
#print axioms TotientCounterexample.of_two_exclusions
