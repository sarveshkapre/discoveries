import PathProducts
import Mathlib.Data.Nat.Choose.Vandermonde

namespace PathWordArithmetic

open Finset DeBruijnTernary.PrimeLocal BalaShiftedBinomial

variable {p : ℕ} [Fact p.Prime]

/-- The weight after contracting a shifted endpoint with its unshifted neighbor. -/
def endpointWeight (S T k : ℕ) : ℕ :=
  T.choose k * (S + T - k - 1).choose (S - 1)

private theorem vandermonde_pair_nat (A B : ℕ) :
    (∑ a ∈ range (A+1), A.choose a * B.choose a) = (A+B).choose A := by
  have h := Nat.add_choose_eq B A A
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have he : ∀ a ∈ range (A+1), B.choose a * A.choose (A-a) = A.choose a * B.choose a := by
    intro a ha
    rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp ha)), mul_comm]
  rw [sum_congr rfl he, Nat.add_comm B A] at h
  exact h.symm

/-- The contraction sums the eliminated cut exactly. -/
theorem endpointWeight_eq_sum {S T k : ℕ} (hS : 0 < S) (hk : k ≤ T) :
    endpointWeight S T k =
      ∑ a ∈ range ((S-1)+1), (S-1).choose a * cutWeight T a k := by
  unfold endpointWeight
  simp_rw [fun a => cutWeight_swap T a k, cutWeight]
  have he (a : ℕ) : (S-1).choose a * (T.choose k * (T-k).choose a) =
      T.choose k * ((S-1).choose a * (T-k).choose a) := by ring
  rw [sum_congr rfl (fun a _ => he a), ← mul_sum, vandermonde_pair_nat]
  rw [show S - 1 + (T-k) = S+T-k-1 by omega]

private theorem choose_predecessor_factor {S B : ℕ} (hS : 0 < S) :
    ((S+B-1).choose (S-1) : ℚ) = (S : ℚ)/(S+B : ℕ) * ((S+B).choose S : ℚ) := by
  have hn := Nat.add_one_mul_choose_eq (S+B-1) (S-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ S+B), Nat.sub_add_cancel hS] at hn
  have hq : ((S+B : ℕ) : ℚ) * ((S+B-1).choose (S-1) : ℚ) =
      ((S+B).choose S : ℚ) * (S : ℚ) := by exact_mod_cast hn
  have hs : ((S+B : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hs).2
  linear_combination hq

private theorem endpointWeight_factor {S T k : ℕ} (hS : 0 < S) (hk : k ≤ T) :
    (endpointWeight S T k : ℚ) =
      (T.choose k : ℚ)*((S : ℚ)/(S+(T-k) : ℕ)) *
        ((S+(T-k)).choose S : ℚ) := by
  unfold endpointWeight
  rw [show S+T-k-1=S+(T-k)-1 by omega, Nat.cast_mul, choose_predecessor_factor hS]
  ring

/-- The matched-binomial ratio bound for a contracted endpoint vertex. -/
theorem endpointWeight_scaled_factor {S T k r h : ℕ} (hp5 : 5 ≤ p)
    (hs : 0 < S) (hk : k ≤ T) (hhr : h ≤ r)
    (hS : p^r ∣ p*S) (hT : p^r ∣ p*T) (hK : p^h ∣ p*k) :
    ∃ factor : ℚ,
      (endpointWeight (p*S) (p*T) (p*k) : ℚ) =
        (endpointWeight S T k : ℚ)*factor ∧
      valGE p ((r : ℤ)+2*h) (factor-1) := by
  have hp := Fact.out (p := p.Prime)
  have hTB : p*(T-k)=p*T-p*k := Nat.mul_sub_left_distrib p T k
  have hB : p^h ∣ p*(T-k) := by
    rw [hTB]
    exact Nat.dvd_sub ((pow_dvd_pow p hhr).trans hT) hK
  have hSB : p^h ∣ p*(S+(T-k)) := by
    rw [Nat.mul_add]
    exact Nat.dvd_add ((pow_dvd_pow p hhr).trans hS) hB
  obtain ⟨a, ha, hva⟩ := choose_scaled_factor_of_dvd (p := p) hp5 hK hB
    (by rwa [Nat.add_sub_of_le hk])
  obtain ⟨b, hb, hvb⟩ := choose_scaled_factor_of_dvd (p := p) hp5 hS hB hSB
  rw [Nat.add_sub_of_le hk] at ha
  refine ⟨a*b, ?_, factor_mul_bound (by omega)
    (valGE_mono (by omega) hva) (valGE_mono (by omega) hvb)⟩
  rw [endpointWeight_factor (Nat.mul_pos hp.pos hs) (Nat.mul_le_mul_left p hk),
    endpointWeight_factor hs hk, ← hTB, ← Nat.mul_add, ha, hb, Nat.cast_mul, scale_div hp.pos (S : ℚ)]
  ring

end PathWordArithmetic

#print axioms PathWordArithmetic.endpointWeight_eq_sum
#print axioms PathWordArithmetic.endpointWeight_scaled_factor
