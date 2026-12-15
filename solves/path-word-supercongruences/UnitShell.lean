import HarmonicBlocks
import PrimeBoundary

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def firstBinomial (N k : ℕ) : ℕ := (N+k-1).choose k
def secondBinomial (N k : ℕ) : ℕ := (2*k-1).choose N
def adjacentBinomial (N k : ℕ) : ℕ := (N+k-1).choose (k-1)

omit [Fact p.Prime] in
theorem cast_summand_pos {A B N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (summand A B N k : ℚ) =
      (firstBinomial N k : ℚ)^A*(secondBinomial N k : ℚ)^B := by
  have h₁ : (N : ℤ)+k-1 = ((N+k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+k),Nat.cast_add,Nat.cast_one]
  have h₂ : 2*(k : ℤ)-1 = ((2*k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  simp [summand,h₁,h₂,firstBinomial,secondBinomial,Ring.choose_natCast]

omit [Fact p.Prime] in
theorem first_eq_quotient {N k : ℕ} (hk : 0 < k) :
    (firstBinomial N k : ℚ) = (N : ℚ)/(k : ℚ)*(adjacentBinomial N k : ℚ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := Nat.choose_succ_right_eq (N+j) j
  rw [Nat.add_sub_cancel_right] at he
  have hq : ((N+j).choose (j+1) : ℚ)*((j+1 : ℕ) : ℚ) =
      ((N+j).choose j : ℚ)*(N : ℚ) := by exact_mod_cast he
  simp only [firstBinomial,adjacentBinomial,Nat.add_succ,Nat.succ_sub_one]
  have hden : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

omit [Fact p.Prime] in
private theorem adjacent_step {N k : ℕ} (hk : 0 < k) :
    (adjacentBinomial N (k+1) : ℚ)-(adjacentBinomial N k : ℚ) =
      (firstBinomial N k : ℚ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := Nat.choose_succ_succ' (N+j) j
  have hq : ((N+j+1).choose (j+1) : ℚ) =
      ((N+j).choose j : ℚ)+((N+j).choose (j+1) : ℚ) := by exact_mod_cast he
  simp only [adjacentBinomial,firstBinomial,Nat.add_succ,Nat.succ_sub_one]
  linarith

omit [Fact p.Prime] in
private theorem choose_pred_eq_quotient {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ((m-1).choose (N-1) : ℚ) = (N : ℚ)/(m : ℚ)*(m.choose N : ℚ) := by
  have he := Nat.add_one_mul_choose_eq (m-1) (N-1)
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hN] at he
  have heq : (m : ℚ)*((m-1).choose (N-1) : ℚ) = (m.choose N : ℚ)*(N : ℚ) := by exact_mod_cast he
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linarith

omit [Fact p.Prime] in
private theorem second_step {N k : ℕ} (hk : 0 < k) (hN : 0 < N) :
    (secondBinomial N (k+1) : ℚ)-(secondBinomial N k : ℚ) =
      ((2*k-1).choose (N-1) : ℚ)+((2*k).choose (N-1) : ℚ) := by
  have he (m : ℕ) : (m+1).choose N = m.choose (N-1)+m.choose N := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact Nat.choose_succ_succ' m n
  have ha := he (2*k-1)
  have hb := he (2*k)
  rw [show 2*k-1+1=2*k by omega] at ha
  have haq : ((2*k).choose N : ℚ) =
      ((2*k-1).choose (N-1) : ℚ)+((2*k-1).choose N : ℚ) := by exact_mod_cast ha
  have hbq : ((2*k+1).choose N : ℚ) =
      ((2*k).choose (N-1) : ℚ)+((2*k).choose N : ℚ) := by exact_mod_cast hb
  unfold secondBinomial
  rw [show 2*(k+1)-1=2*k+1 by omega]
  linarith

private theorem weight_increment_quotient {r N m c z a : ℕ} (hN : p^r ∣ N)
    (hv : ∀ s ≤ padicValNat p m, valGE p (s : ℤ) (harmonic p 2 (c+1)))
    (he : (z : ℚ) = (N : ℚ)/(m : ℚ)*(a : ℚ)) :
    valGE p (r : ℤ) (harmonic p 2 (c+1)*(z : ℚ)) := by
  have hinv : valGE p (-(padicValNat p m : ℤ)) ((m : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  rw [he, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
  have hmul := valGE_mul (valGE_mul (valGE_mul
    (hv (padicValNat p m) le_rfl) (nat_of_pow_dvd hN)) hinv) (nat_integral a)
  convert hmul using 1
  ring

private theorem weight_adjacent_step {r N k : ℕ} (hp5 : 5 ≤ p) (hN : p^r ∣ N) (hk : 0 < k) :
    valGE p (r : ℤ) (harmonic p 2 (k+1)*
      ((adjacentBinomial N (k+1) : ℚ)-(adjacentBinomial N k : ℚ))) := by
  rw [adjacent_step hk]
  apply weight_increment_quotient hN _ (first_eq_quotient hk)
  intro s hs
  exact harmonic_square_prefix s k hp5 (Or.inl ((padicValNat_dvd_iff_le hk.ne').2 hs))

private theorem weight_second_step {r N k : ℕ} (hp5 : 5 ≤ p) (hN : p^r ∣ N)
    (hpos : 0 < N) (hk : 0 < k) :
    valGE p (r : ℤ) (harmonic p 2 (k+1)*
      ((secondBinomial N (k+1) : ℚ)-(secondBinomial N k : ℚ))) := by
  have hp : p.Prime := Fact.out
  have htwo : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hm : 0 < 2*k := by omega
  have hfirst := choose_pred_eq_quotient hm hpos
  have hsecond := choose_pred_eq_quotient (show 0 < 2*k+1 by omega) hpos
  rw [show 2*k+1-1 = 2*k by omega] at hsecond
  rw [second_step hk hpos, mul_add]
  apply valGE_add
  · apply weight_increment_quotient hN _ hfirst
    intro s hs
    rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hk.ne',
      padicValNat.eq_zero_of_not_dvd htwo,zero_add] at hs
    exact harmonic_square_prefix s k hp5 (Or.inl ((padicValNat_dvd_iff_le hk.ne').2 hs))
  · apply weight_increment_quotient hN _ hsecond
    intro s hs
    exact harmonic_square_prefix s k hp5
      (Or.inr ((padicValNat_dvd_iff_le (show 2*k+1 ≠ 0 by omega)).2 hs))

private theorem weighted_power_difference {r : ℤ} {w x y : ℚ} (hx : valGE p 0 x)
    (hy : valGE p 0 y) (hd : valGE p r (w*(x-y))) (B : ℕ) :
    valGE p r (w*(x^B-y^B)) := by
  induction B with
  | zero => simp [valGE]
  | succ B ih =>
    rw [pow_succ,pow_succ, show w*(x^B*x-y^B*y) = (w*(x^B-y^B))*x+(w*(x-y))*y^B by ring]
    have hpow : valGE p 0 (y^B) := by simpa only [mul_zero] using power_valuation hy B
    exact valGE_add (by simpa only [add_zero] using valGE_mul ih hx)
      (by simpa only [add_zero] using valGE_mul hd hpow)

def unitTerm (p A B N k : ℕ) : ℚ :=
  if p ∣ k then 0 else (summand A B N k : ℚ)

private theorem unit_shell_square {B N r : ℕ} (hpos : 0 < N) (hp5 : 5 ≤ p)
    (hN : p^r ∣ N) : valGE p (3*(r : ℤ)) (∑ k ∈ range (N+1), unitTerm p 2 B N k) := by
  let f : ℕ → ℚ := fun k => (adjacentBinomial N k : ℚ)^2*(secondBinomial N k : ℚ)^B
  have hfi (k : ℕ) : valGE p 0 (f k) := by
    dsimp [f]
    simpa only [add_zero,mul_zero] using valGE_mul
      (power_valuation (nat_integral (p := p) (adjacentBinomial N k)) 2)
      (power_valuation (nat_integral (p := p) (secondBinomial N k)) B)
  have hsum := weighted_sum_of_prefix_bounds (p := p) r N f (inverseWeight p 2)
    (hfi N) (harmonic_square_prefix r N hp5 (Or.inl hN)) (fun k _ => by
      change valGE p (r : ℤ) ((f (k+1)-f k)*harmonic p 2 (k+1))
      rw [mul_comm]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [harmonic,valGE]
      have hk' := Nat.pos_of_ne_zero hk
      have hD := weight_adjacent_step hp5 hN hk'
      have hQ := weight_second_step hp5 hN hpos hk'
      have hpowD := weighted_power_difference (nat_integral _) (nat_integral _) hD 2
      have hpowQ := weighted_power_difference (nat_integral _) (nat_integral _) hQ B
      let w := harmonic p 2 (k+1)
      let X₀ : ℚ := (adjacentBinomial N k : ℚ)^2
      let X₁ : ℚ := (adjacentBinomial N (k+1) : ℚ)^2
      let Y₀ : ℚ := (secondBinomial N k : ℚ)^B
      let Y₁ : ℚ := (secondBinomial N (k+1) : ℚ)^B
      have hX₀ : valGE p 0 X₀ := by
        simpa only [mul_zero] using power_valuation (nat_integral (adjacentBinomial N k)) 2
      have hY₁ : valGE p 0 Y₁ := by
        simpa only [mul_zero] using power_valuation (nat_integral (secondBinomial N (k+1))) B
      change valGE p _ (w*(X₁*Y₁-X₀*Y₀))
      rw [show w*(X₁*Y₁-X₀*Y₀) = (w*(X₁-X₀))*Y₁+X₀*(w*(Y₁-Y₀)) by ring]
      exact valGE_add (by simpa only [add_zero] using valGE_mul hpowD hY₁)
        (by simpa only [zero_add] using valGE_mul hX₀ hpowQ))
  have he (k : ℕ) : unitTerm p 2 B N k = (N : ℚ)^2*(f k*inverseWeight p 2 k) := by
    by_cases hk : p ∣ k
    · simp [unitTerm,inverseWeight,hk]
    have hp0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
    rw [unitTerm,if_neg hk,inverseWeight,if_neg hk,cast_summand_pos hpos hp0,first_eq_quotient hp0]
    dsimp [f]
    rw [div_eq_mul_inv]
    ring
  simp_rw [he, ← mul_sum]
  have hh := valGE_mul (power_valuation (nat_of_pow_dvd hN) 2) hsum
  convert hh using 1
  ring

/-- The summands whose lower index is a unit sum to a multiple of the cubic modulus. -/
theorem unit_shell {A B N r : ℕ} (hA : 2 ≤ A) (hpos : 0 < N) (hp5 : 5 ≤ p)
    (hN : p^r ∣ N) :
    valGE p (3*(r : ℤ)) (∑ k ∈ range (N+1), unitTerm p A B N k) := by
  by_cases he : A = 2
  · subst A
    exact unit_shell_square hpos hp5 hN
  apply valGE_sum
  intro k _
  by_cases hk : p ∣ k
  · simp [unitTerm,hk,valGE]
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
  have hinv : valGE p 0 ((k : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hk]
    norm_num
  have hF : valGE p (r : ℤ) (firstBinomial N k : ℚ) := by
    rw [first_eq_quotient hkpos,div_eq_mul_inv]
    simpa only [add_zero] using valGE_mul (valGE_mul (nat_of_pow_dvd hN) hinv)
      (nat_integral (adjacentBinomial N k))
  rw [unitTerm,if_neg hk,cast_summand_pos hpos hkpos]
  have hprod := valGE_mul (power_valuation hF A)
    (power_valuation (nat_integral (p := p) (secondBinomial N k)) B)
  apply valGE_mono _ hprod
  simp only [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg r)

#print axioms unit_shell

end BalaShiftedBinomial
