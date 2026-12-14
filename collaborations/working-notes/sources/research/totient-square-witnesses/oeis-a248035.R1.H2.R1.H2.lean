import OMAReductions.R_oeis_a248035_R1_H2_R1

namespace TotientDiagonal

theorem main : OMA.R_oeis_a248035_R1_H2_R1.H2 := by
  intro n support
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      rw [pow_one] at hd ⊢
      exact (support p hp hd).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    | succ k =>
      have hφ := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime_pow_succ hp] at hφ
      have hdiv : p ^ (k+1) ∣ n.totient := (dvd_mul_right _ _).trans hφ
      have hpow := pow_dvd_pow_of_dvd hdiv 2
      rw [← pow_mul] at hpow
      exact (pow_dvd_pow p (by omega : k+2 ≤ (k+1)*2)).trans hpow

end TotientDiagonal

theorem OMA.solution : OMA.R_oeis_a248035_R1_H2_R1.H2 := TotientDiagonal.main
