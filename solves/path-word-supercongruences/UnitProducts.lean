import HarmonicBlocks
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def unitProduct (p L : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ range L, (1+x*inverseWeight p 1 j)

private noncomputable def elementary {L : ℕ} (a : Fin L → ℚ) (m : ℕ) : ℚ :=
  MvPolynomial.aeval a (MvPolynomial.esymm (Fin L) ℚ m)

private theorem elementary_integral {L : ℕ} (a : Fin L → ℚ)
    (ha : ∀ j, valGE p 0 (a j)) (m : ℕ) : valGE p 0 (elementary a m) := by
  classical
  rw [elementary,MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val]
  apply valGE_sum
  intro t _
  have h := valGE_prod (p := p) t a (fun _ => (0 : ℤ)) (fun i _ => ha i)
  simpa using h

omit [Fact p.Prime] in
private theorem newton {L : ℕ} (a : Fin L → ℚ) (m : ℕ) :
    (m : ℚ)*elementary a m = (-1)^(m+1)*
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun ij => ij.1 < m),
        (-1)^ij.1*elementary a ij.1*(∑ j : Fin L, (a j)^ij.2) := by
  have h := congrArg (MvPolynomial.aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin L) ℚ m)
  simpa only [map_mul,map_pow,map_sum,map_neg,map_one,map_natCast,elementary,MvPolynomial.psum,
    MvPolynomial.aeval_X] using h

omit [Fact p.Prime] in
private theorem elementary_one {L : ℕ} (a : Fin L → ℚ) : elementary a 1 = ∑ j, a j := by
  simp [elementary,MvPolynomial.esymm_one]

omit [Fact p.Prime] in
private theorem elementary_two {L : ℕ} (a : Fin L → ℚ) :
    2*elementary a 2 = (∑ j, a j)^2-∑ j, (a j)^2 := by
  have h := newton a 2
  have he : (Finset.HasAntidiagonal.antidiagonal 2).filter (fun ij => ij.1 < 2) = {(0,2),(1,1)} := by decide
  rw [he] at h
  norm_num [elementary_one, show elementary a 0 = 1 by simp [elementary], sum_insert, pow_two] at h ⊢
  linarith

omit [Fact p.Prime] in
private theorem inverse_moment_eq (L m : ℕ) (hm : 0 < m) :
    (∑ j : Fin L, (inverseWeight p 1 (j : ℕ))^m) = harmonic p m L := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (inverseWeight p 1 j)^m)]
  unfold harmonic
  apply sum_congr rfl
  intro j _
  by_cases hj : p ∣ j
  · simp [inverseWeight, hj, hm.ne']
  · simp [inverseWeight, hj]

omit [Fact p.Prime] in
private theorem product_elementary_expansion {L : ℕ} (a : Fin L → ℚ) (x : ℚ) :
    (∏ j, (1+x*a j)) = ∑ m ∈ range (L+1), x^m*elementary a m := by
  classical
  rw [prod_one_add,sum_powerset]
  simp only [card_univ,Fintype.card_fin,elementary,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    esymm_map_val,mul_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

private theorem valGE_div_nat {v : ℤ} {x : ℚ} {m : ℕ}
    (hm : m ≠ 0) (h : valGE p v ((m : ℚ)*x)) :
    valGE p (v-(padicValNat p m : ℤ)) x := by
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hi : valGE p (-(padicValNat p m : ℤ)) ((m : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  have hh := valGE_mul h hi
  rw [show (m : ℚ)*x*(m : ℚ)⁻¹=x by field_simp] at hh
  exact hh

omit [Fact p.Prime] in
private theorem padic_val_le_sub_three (m : ℕ) (hm : 3 ≤ m) (hp5 : 5 ≤ p) :
    padicValNat p m ≤ m-3 := by
  let t := padicValNat p m
  by_cases ht : t = 0
  · change t ≤ _
    omega
  have hpow : p^t ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h5 : 5^t ≤ p^t := Nat.pow_le_pow_left hp5 _
  have hbound (u : ℕ) : u+4 ≤ 5^(u+1) := by
    induction u with
    | zero => decide
    | succ u ih =>
      rw [pow_succ]
      omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero ht
  have hu' := hbound u
  change t ≤ _
  rw [hu] at hpow h5 ⊢
  omega

private theorem elementary_higher {L s m : ℕ} (hs : 0 < s) (hL : p^s ∣ L) (hm : 0 < m) :
    valGE p ((s : ℤ)-1-padicValNat p m)
      (elementary (fun j : Fin L => inverseWeight p 1 j) m) := by
  let a : Fin L → ℚ := fun j => inverseWeight p 1 j
  apply valGE_div_nat hm.ne'
  rw [newton]
  have hsign (k : ℕ) : valGE p 0 ((-1 : ℚ)^k) := by
    simpa only [mul_zero] using power_valuation (by simp [valGE] : valGE p 0 (-1 : ℚ)) k
  have hmom (k : ℕ) (hk : 0 < k) : valGE p ((s : ℤ)-1) (∑ j : Fin L, (a j)^k) := by
    rw [inverse_moment_eq (p := p) L k hk]
    obtain ⟨M,rfl⟩ := hL
    exact harmonic_moment_bound k s M hs
  have hsum : valGE p ((s : ℤ)-1)
      (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun ij => ij.1 < m),
        (-1)^ij.1*elementary a ij.1*(∑ j : Fin L, (a j)^ij.2)) := by
    apply valGE_sum
    intro ij hij
    have hmem := mem_filter.mp hij
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem.1
    have hpos : 0 < ij.2 := by omega
    have hE := elementary_integral a (fun j => inverseWeight_integral 1 j) ij.1
    simpa only [zero_add] using valGE_mul (valGE_mul (hsign ij.1) hE) (hmom ij.2 hpos)
  simpa only [zero_add] using valGE_mul (hsign (m+1)) hsum

private theorem elementary_first {L s : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p) (hL : p^s ∣ L) :
    valGE p (2*(s : ℤ)) (elementary (fun j : Fin L => inverseWeight p 1 j) 1) := by
  rw [elementary_one]
  have he : (∑ j : Fin L, inverseWeight p 1 j) = harmonic p 1 L := by
    simpa only [pow_one] using inverse_moment_eq (p := p) L 1 (by decide)
  rw [he]
  exact harmonic_first_bound hs hp5 hL

private theorem elementary_second {L s : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p) (hL : p^s ∣ L) :
    valGE p (s : ℤ) (elementary (fun j : Fin L => inverseWeight p 1 j) 2) := by
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hh : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd htwo
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hS := harmonic_square_prefix s L hp5 (Or.inl hL)
  unfold harmonic at hS
  rw [sum_range_succ, inverseWeight, if_pos hpL, add_zero] at hS
  have h1 := harmonic_first_bound hs hp5 hL
  have h1' := valGE_mono (by omega : (s : ℤ) ≤ 2*(2*(s : ℤ)))
    (power_valuation h1 2)
  have h2 := valGE_sub h1' hS
  have hm : valGE p (s : ℤ) (2*elementary (fun j : Fin L => inverseWeight p 1 j) 2) := by
    rw [elementary_two, inverse_moment_eq (p := p) L 2 (by decide)]
    have he : (∑ j : Fin L, inverseWeight p 1 j) = harmonic p 1 L := by
      simpa only [pow_one] using inverse_moment_eq (p := p) L 1 (by decide)
    simpa only [he,harmonic] using h2
  simpa only [hh,Nat.cast_zero,sub_zero,Nat.cast_ofNat] using
    valGE_div_nat (m := 2) (by decide) hm

/-- Unit-factor product estimate at independently chosen numerator and block depths. -/
theorem unit_product_bound {L s u : ℕ} {x : ℚ}
    (hs : 0 < s) (hu : 0 < u) (hp5 : 5 ≤ p) (hL : p^s ∣ L)
    (hx : valGE p (u : ℤ) x) :
    valGE p (min ((u : ℤ)+2*s) (2*(u : ℤ)+s)) (unitProduct p L x-1) := by
  let a : Fin L → ℚ := fun j => inverseWeight p 1 j
  let bound : ℤ := min ((u : ℤ)+2*s) (2*(u : ℤ)+s)
  have he : unitProduct p L x = ∑ m ∈ range (L+1), x^m*elementary a m := by
    rw [← product_elementary_expansion]
    unfold unitProduct
    symm
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => 1+x*inverseWeight p 1 j) L
  rw [he,sum_range_succ']
  simp only [pow_zero,elementary,MvPolynomial.esymm_zero,map_one,mul_one,add_sub_cancel_right]
  change valGE p bound (∑ k ∈ range L, x^(k+1)*elementary a (k+1))
  apply valGE_sum
  intro k _
  let m := k+1
  change valGE p bound (x^m*elementary a m)
  have hpow := power_valuation hx m
  by_cases h1 : m = 1
  · rw [h1] at hpow ⊢
    apply valGE_mono _ (valGE_mul hpow (elementary_first hs hp5 hL))
    simp [bound]
  by_cases h2 : m = 2
  · rw [h2] at hpow ⊢
    apply valGE_mono _ (valGE_mul hpow (elementary_second hs hp5 hL))
    simp [bound]
  have hm : 3 ≤ m := by dsimp [m] at *; omega
  have hM := elementary_higher hs hL (show 0 < m by omega)
  apply valGE_mono _ (valGE_mul hpow hM)
  have hval := padic_val_le_sub_three m hm hp5
  have hval' : (padicValNat p m : ℤ) ≤ (m : ℤ)-3 := by omega
  have hprod : (m : ℤ)-2 ≤ ((m : ℤ)-2)*(u : ℤ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ u by omega) (by omega : 0 ≤ (m : ℤ)-2)
  exact (min_le_right _ _).trans (by linarith)

#print axioms unit_product_bound

end BalaShiftedBinomial
