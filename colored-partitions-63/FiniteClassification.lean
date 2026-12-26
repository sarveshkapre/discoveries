module

public import ColoredDigitSections
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace CompositePartitions

private theorem powerDividesIffValuation {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp hn

open PowerSeries

private theorem baseUnit {R : Type*} [CommRing R] :
    IsUnit (1 - X : PowerSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private theorem factor_as_digit {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) :
    oneColorFactor R p = (digitPolynomial R p : PowerSeries R) * geometric R ^ (p - 1) := by
  have he := expand_base (R := R) p hp.ne'
  rw [map_sub, map_one, PowerSeries.expand_X] at he
  rw [oneColorFactor, he]
  have hh : geometric R ^ p = geometric R ^ (p - 1) * geometric R := by
    nth_rw 1 [show p = p - 1 + 1 by omega]
    rw [pow_succ]
  rw [hh]
  linear_combination ((digitPolynomial R p : PowerSeries R) * geometric R ^ (p - 1)) *
    geometric_mul_base (R := R)

private theorem factor_defect_as_rational {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) :
    oneColorFactor R p - 1 =
      ((digitPolynomial R p - (1 - Polynomial.X) ^ (p - 1) : Polynomial R) : PowerSeries R) *
        geometric R ^ (p - 1) := by
  rw [factor_as_digit p hp, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, sub_mul, ← mul_pow, geometric_mul_base, one_pow]

private theorem factor_defect_multiple (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] :
    (p : PowerSeries R) ∣ oneColorFactor R p - 1 := by
  let N : Polynomial ℤ := 1 - Polynomial.X ^ p - (1 - Polynomial.X) ^ p
  have hN : (Polynomial.C (p : ℤ)) ∣ N := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (N.coeff i) p).mp
    have hz : N.map (Int.castRingHom (ZMod p)) = 0 := by
      simp only [N, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
      rw [sub_pow_char, one_pow, sub_self]
    change Int.castRingHom (ZMod p) (N.coeff i) = 0
    rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero]
  let B : PowerSeries R := 1 - X
  obtain ⟨P, hP⟩ := hN
  have hmap := congrArg (fun Q : Polynomial ℤ =>
    ((Q.map (Int.castRingHom R) : Polynomial R) : PowerSeries R)) hP
  have hf : oneColorFactor R p - 1 =
      C (p : R) * ((P.map (Int.castRingHom R) : Polynomial R) : PowerSeries R) * geometric R ^ p := by
    apply ((baseUnit (R := R)).pow p).mul_left_cancel
    have he : B ^ p * geometric R ^ p = 1 := by
      rw [← mul_pow, geometric_mul_base, one_pow]
    let P₀ : PowerSeries R := (P.map (Int.castRingHom R) : Polynomial R)
    have hc : (((p : ℕ) : Polynomial R) : PowerSeries R) = C (p : R) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.coe_C]
    have hN' : 1 - X ^ p - B ^ p = C (p : R) * P₀ := by
      simpa only [N, B, P₀, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.C_eq_natCast, Polynomial.map_natCast, Polynomial.coe_sub,
        Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul,
        map_natCast, hc] using hmap
    change B ^ p * _ = B ^ p * (C (p : R) * P₀ * geometric R ^ p)
    calc
      _ = 1 - X ^ p - B ^ p := by
        rw [oneColorFactor, mul_sub, mul_one]
        linear_combination (1 - X ^ p) * he
      _ = C (p : R) * P₀ := hN'
      _ = _ := by linear_combination -(C (p : R) * P₀) * he
  exact ⟨((P.map (Int.castRingHom R) : Polynomial R) : PowerSeries R) * geometric R ^ p,
    by rw [hf, mul_assoc, map_natCast]⟩

private theorem factor_defect_nilpotent (p K : ℕ) [hp : Fact p.Prime] :
    (oneColorFactor (ZMod (p ^ K)) p - 1) ^ K = 0 := by
  obtain ⟨V, hV⟩ := factor_defect_multiple p (ZMod (p ^ K))
  rw [hV, mul_pow, ← Nat.cast_pow, ← map_natCast (C (R := ZMod (p ^ K))), ZMod.natCast_self,
    map_zero, zero_mul]

private theorem addUnit_power_gain {R : Type*} [CommRing R] (p r : ℕ) (hr : 0 < r) (V : R) :
    (p : R) ^ (r + 1) ∣ (1 + (p : R) ^ r * V) ^ p - 1 := by
  rw [add_comm 1, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro j _
  by_cases hj : j = 0
  · rw [hj, zero_add, pow_one, Nat.choose_one_right, pow_succ]
    exact ⟨V, by ring⟩
  · rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow (p : R) (by rw [Nat.mul_succ]; have := Nat.mul_pos hr (by omega : 0 < j); omega)) _) _

private theorem factor_power_divisibility (p t : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (p : PowerSeries R) ^ (t + 1) ∣ oneColorFactor R p ^ (p ^ t) - 1 := by
  induction t with
  | zero => simpa only [zero_add, pow_zero, pow_one] using factor_defect_multiple p R
  | succ t ih =>
    obtain ⟨V, hV⟩ := ih
    have h : oneColorFactor R p ^ (p ^ t) = 1 + (p : PowerSeries R) ^ (t + 1) * V := by
      linear_combination hV
    rw [pow_succ p t, pow_mul, h]
    exact addUnit_power_gain p (t + 1) (by omega) V

/-- The digit-section criterion depends on the color only modulo p^(K-1). -/
theorem dilation_color_period (p m K : ℕ) [Fact p.Prime] (hK : 0 < K) :
    oneColorFactor (ZMod (p ^ K)) p ^ m =
      oneColorFactor (ZMod (p ^ K)) p ^ (m % p ^ (K - 1)) := by
  apply pow_eq_pow_mod
  obtain ⟨V, hV⟩ := factor_power_divisibility p (K - 1) (ZMod (p ^ K))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K), ← Nat.cast_pow,
    ← map_natCast (C (R := ZMod (p ^ K))), ZMod.natCast_self, map_zero, zero_mul,
    sub_eq_zero] at hV
  exact hV

private theorem hasDenominator_mul {R : Type*} [CommRing R] {a b : ℕ}
    {F G : PowerSeries R} (hF : HasDenominator a F) (hG : HasDenominator b G) :
    HasDenominator (a + b) (F * G) := by
  obtain ⟨P, hp, rfl⟩ := hF
  obtain ⟨Q, hq, rfl⟩ := hG
  exact ⟨P * Q, Polynomial.natDegree_mul_le_of_le hp hq, by
    rw [Polynomial.coe_mul, pow_add]
    ring⟩

private theorem hasDenominator_add {R : Type*} [CommRing R] {a : ℕ}
    {F G : PowerSeries R} (hF : HasDenominator a F) (hG : HasDenominator a G) :
    HasDenominator a (F + G) := by
  obtain ⟨P, hp, rfl⟩ := hF
  obtain ⟨Q, hq, rfl⟩ := hG
  exact ⟨P + Q, Polynomial.natDegree_add_le_of_degree_le hp hq, by
    rw [Polynomial.coe_add, add_mul]⟩

private theorem hasDenominator_natScalar {R : Type*} [CommRing R] {a : ℕ}
    (u : ℕ) {F : PowerSeries R} (hF : HasDenominator a F) :
    HasDenominator a ((u : PowerSeries R) * F) := by
  obtain ⟨P, hp, rfl⟩ := hF
  exact ⟨Polynomial.C (u : R) * P, (Polynomial.natDegree_C_mul_le _ _).trans hp, by
    rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, map_natCast]⟩

private theorem hasDenominator_sum {R : Type*} [CommRing R] {a : ℕ}
    (s : Finset ℕ) (F : ℕ → PowerSeries R) (hF : ∀ i ∈ s, HasDenominator a (F i)) :
    HasDenominator a (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasDenominator_add (hF i (Finset.mem_insert_self ..))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

private theorem hasDenominator_pow {R : Type*} [CommRing R] {a : ℕ}
    {F : PowerSeries R} (hF : HasDenominator a F) (j : ℕ) : HasDenominator (a * j) (F ^ j) := by
  induction j with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ j ih => simpa only [pow_succ, Nat.mul_succ] using hasDenominator_mul ih hF

private theorem power_hasUniformDenominator (p m K : ℕ) [hp : Fact p.Prime] :
    HasDenominator ((p - 1) * (K - 1)) (oneColorFactor (ZMod (p ^ K)) p ^ m) := by
  let H := oneColorFactor (ZMod (p ^ K)) p
  let F := H - 1
  have hF : HasDenominator (p - 1) F := by
    refine ⟨_, ?_, factor_defect_as_rational p hp.out.pos⟩
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (digit_degree_le _ _) ?_)
    have hd : (1 - Polynomial.X : Polynomial (ZMod (p ^ K))).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    simpa only [Nat.mul_one] using Polynomial.natDegree_pow_le_of_le (p - 1) hd
  classical
  have hsum : H ^ m = ∑ j ∈ (Finset.range (m + 1)).filter (· < K),
      (m.choose j : PowerSeries (ZMod (p ^ K))) * F ^ j := by
    have hh : H = F + 1 := by simp [F]
    have hz : F ^ K = 0 := factor_defect_nilpotent p K
    conv_lhs => rw [hh, add_pow]
    simp only [one_pow, mul_one, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < K
    · simp [hj, mul_comm]
    · have hkj : K ≤ j := le_of_not_gt hj
      rw [if_neg hj, ← Nat.add_sub_of_le hkj, pow_add, hz, zero_mul, zero_mul]
  rw [hsum]
  apply hasDenominator_sum
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  apply hasDenominator_mono (Nat.mul_le_mul_left (p - 1) (by omega : j ≤ K - 1))
  exact hasDenominator_natScalar _ (hasDenominator_pow hF j)

private theorem hasDenominator_eq_one_of_prefix {R : Type*} [CommRing R] {D : ℕ}
    {F : PowerSeries R} (hF : HasDenominator D F)
    (hcoeff : ∀ i ≤ D, coeff i F = coeff i (1 : PowerSeries R)) : F = 1 := by
  obtain ⟨P, hdeg, rfl⟩ := hF
  have hp : (P : PowerSeries R) = (1 - X) ^ D := by
    let B := (1 - X : PowerSeries R) ^ D
    have hclear : (P : PowerSeries R) * geometric R ^ D * B = (P : PowerSeries R) := by
      dsimp only [B]
      rw [mul_assoc, ← mul_pow, mul_comm (geometric R), geometric_mul_base, one_pow, mul_one]
    ext i
    by_cases hi : i ≤ D
    · change coeff i (P : PowerSeries R) = coeff i B
      calc
        _ = coeff i (((P : PowerSeries R) * geometric R ^ D) * B) := congrArg (coeff i) hclear.symm
        _ = coeff i ((1 : PowerSeries R) * B) := by
          rw [coeff_mul, coeff_mul]
          apply Finset.sum_congr rfl
          intro pair hp
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [hcoeff pair.1 (by omega)]
        _ = _ := by rw [one_mul]
    · have hzero : P.coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
      rw [Polynomial.coeff_coe, hzero, ← Polynomial.coe_X, ← Polynomial.coe_one,
        ← Polynomial.coe_sub, ← Polynomial.coe_pow, Polynomial.coeff_coe]
      symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hd : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
      have hD : ((1 - Polynomial.X : Polynomial R) ^ D).natDegree ≤ D := by
        simpa only [Nat.mul_one] using Polynomial.natDegree_pow_le_of_le D hd
      exact hD.trans_lt (by omega)
  rw [hp, ← mul_pow, geometric_mul_base, one_pow]

/-- Decide the source's all-index congruence by a prefix whose length is
linear in the exponent of the modulus and independent of the color parameter. -/
theorem primeDilation_congruence_iff_prefix (p m K : ℕ) [hp : Fact p.Prime] :
    (∀ n : ℕ, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      ∀ n ≤ (p - 1) * (K - 1), (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) =
        count p hp.out.two_le m n := by
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  let R := ZMod (p ^ K)
  let S := sourceSeries R p hp.out.two_le m
  let F := sectionSeries p 0 (oneColorFactor R p ^ m)
  have hs : sectionSeries p 0 S = F * S := by
    simpa only [one_mul, F, S] using
      colored_section_source p 0 m hp.out.two_le hp.out.pos (1 : PowerSeries R)
  have hF : HasDenominator ((p - 1) * (K - 1)) F :=
    section_hasDenominator p 0 _ hp.out.ne_zero hp.out.pos (power_hasUniformDenominator p m K)
  have hcoeff : ∀ i ≤ (p - 1) * (K - 1), coeff i F = coeff i (1 : PowerSeries R) := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hS : coeff i (F * S) = coeff i S := by
        rw [← hs, coeff_sectionSeries, add_zero]
        simpa only [S, source_coeff_cast] using h i hi
      have hS₁ : coeff i (F * S) = coeff i ((1 : PowerSeries R) * S) := by
        simpa only [one_mul] using hS
      have hS₀ : coeff 0 S = 1 := by simp [S, coeff_zero_eq_constantCoeff]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.sub_self, hS₀, mul_one, mul_one] at hS₁
      have tail : (∑ j ∈ Finset.range i, coeff j F * coeff (i - j) S) =
          ∑ j ∈ Finset.range i, coeff j (1 : PowerSeries R) * coeff (i - j) S := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hi)]
      exact add_left_cancel (by simpa only [tail] using hS₁)
  have he := hasDenominator_eq_one_of_prefix hF hcoeff
  rw [he, one_mul] at hs
  have hn := congrArg (coeff n) hs
  simpa only [S, coeff_sectionSeries, add_zero, source_coeff_cast] using hn

private theorem signedBinomial_coefficient {R : Type*} [CommRing R] (m j : ℕ) :
    coeff j ((1 - X : PowerSeries R) ^ m) = (-1 : R) ^ j * (m.choose j : R) := by
  rw [show (1 - X : PowerSeries R) = -X + 1 by ring, add_pow, map_sum]
  have hterm (i : ℕ) : (-X : PowerSeries R) ^ i * 1 ^ (m - i) * (m.choose i : PowerSeries R) =
      C ((-1 : R) ^ i * (m.choose i : R)) * X ^ i := by
    rw [one_pow, mul_one, show (-X : PowerSeries R) = C (-1 : R) * X by simp,
      mul_pow, map_mul, map_pow, map_natCast, mul_right_comm]
  simp only [hterm, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    have hm : m < j := by simpa using hj
    simp [Nat.choose_eq_zero_of_lt hm]

/-- A finite binomial sum for the coefficient of the zero-digit section. -/
def dilationTest (R : Type*) [CommRing R] (p m n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : R) ^ j * (m.choose j : R) *
      ((p * (n - j) + (p * m - 1)).choose (p * m - 1) : R)

theorem section_coefficient_eq_dilationTest {R : Type*} [CommRing R] (p m n : ℕ)
    (hp : 0 < p) (hm : 0 < m) :
    coeff n (sectionSeries p 0 (oneColorFactor R p ^ m)) = dilationTest R p m n := by
  have he : expand p hp.ne' ((1 - X : PowerSeries R) ^ m) = (1 - X ^ p) ^ m := by
    rw [map_pow, map_sub, map_one, PowerSeries.expand_X]
  rw [oneColorFactor, mul_pow, ← pow_mul, ← he,
    section_expand_factor p 0 hp.ne' hp, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold dilationTest
  have hpm : p * m = p * m - 1 + 1 := by
    have := Nat.mul_pos hp hm
    omega
  apply Finset.sum_congr rfl
  intro j _
  rw [signedBinomial_coefficient, coeff_sectionSeries, add_zero]
  nth_rw 1 [hpm]
  rw [coeff_geometric_pow_succ]

private theorem congruence_iff_section_eq_one (p m K : ℕ) [hp : Fact p.Prime] :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      sectionSeries p 0 (oneColorFactor (ZMod (p ^ K)) p ^ m) = 1 := by
  let R := ZMod (p ^ K)
  let F := sectionSeries p 0 (oneColorFactor R p ^ m)
  let S := sourceSeries R p hp.out.two_le m
  have hs : sectionSeries p 0 S = F * S := by
    simpa only [one_mul, F, S] using
      colored_section_source p 0 m hp.out.two_le hp.out.pos (1 : PowerSeries R)
  have hu : IsUnit S := isUnit_iff_constantCoeff.mpr (by simp [S])
  change _ ↔ F = 1
  refine ⟨fun h => ?_, fun h n _ => ?_⟩
  · apply hu.mul_right_cancel
    rw [← hs, one_mul]
    ext n
    simp only [coeff_sectionSeries, add_zero, S, source_coeff_cast]
    by_cases hn : 0 < n
    · exact h n hn
    · simp [show n = 0 by omega]
  · rw [h, one_mul] at hs
    simpa only [S, coeff_sectionSeries, add_zero, source_coeff_cast] using congrArg (coeff n) hs

/-- For every modulus exponent, a bounded list of explicit binomial sums
decides the congruence at every positive index of the source sequence. -/
theorem primeDilation_congruence_iff_binomial (p m K : ℕ) [hp : Fact p.Prime]
    (hm : 0 < m) :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      ∀ n > 0, n ≤ (p - 1) * (K - 1) → dilationTest (ZMod (p ^ K)) p m n = 0 := by
  let R := ZMod (p ^ K)
  let F := sectionSeries p 0 (oneColorFactor R p ^ m)
  have hconstant : coeff 0 F = 1 := by
    simp [F, oneColorFactor, coeff_zero_eq_constantCoeff, hp.out.ne_zero]
  rw [congruence_iff_section_eq_one]
  change F = 1 ↔ _
  refine ⟨fun he n hn _ => ?_, fun h => ?_⟩
  · have ht := section_coefficient_eq_dilationTest (R := R) p m n hp.out.pos hm
    change coeff n F = _ at ht
    simpa only [he, coeff_one, if_neg hn.ne'] using ht.symm
  · apply hasDenominator_eq_one_of_prefix
      (section_hasDenominator p 0 _ hp.out.ne_zero hp.out.pos (power_hasUniformDenominator p m K))
    intro n hn
    by_cases hpos : 0 < n
    · rw [coeff_one, if_neg hpos.ne']
      exact (section_coefficient_eq_dilationTest p m n hp.out.pos hm).trans (h n hpos hn)
    · simpa [show n = 0 by omega, F] using hconstant

/-- At each fixed modulus, classify the colors by their residue modulo
p^(K-1). A zero residue always passes. The other residues use the same finite test. -/
theorem primeDilation_congruence_iff_colorResidue (p m K : ℕ) [hp : Fact p.Prime]
    (hK : 0 < K) :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      let a := m % p ^ (K - 1)
      a = 0 ∨ ∀ n > 0, n ≤ (p - 1) * (K - 1) → dilationTest (ZMod (p ^ K)) p a n = 0 := by
  rw [congruence_iff_section_eq_one, dilation_color_period p m K hK]
  dsimp only
  set a := m % p ^ (K - 1)
  by_cases ha : a = 0
  · have hS : sectionSeries p 0 (1 : PowerSeries (ZMod (p ^ K))) = 1 := by
      ext n
      simp [coeff_one, hp.out.ne_zero]
    simp [ha, hS]
  · rw [← congruence_iff_section_eq_one]
    simpa only [ha, false_or] using primeDilation_congruence_iff_binomial p a K (Nat.pos_of_ne_zero ha)

/-- The literal exponent in Ulas and Żmija's Problem 6.3 is v₂(m) + k. -/
theorem ulasZmija_problem63 (p m k : ℕ) [hp : Fact p.Prime] (hm : 0 < m) :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ (padicValNat 2 m + k))) =
      count p hp.out.two_le m n) ↔
      ∀ n > 0, n ≤ (p - 1) * (padicValNat 2 m + k - 1) →
        dilationTest (ZMod (p ^ (padicValNat 2 m + k))) p m n = 0 :=
  primeDilation_congruence_iff_binomial p m _ hm

theorem printedExponent_example_fails :
    ¬ ∀ n > 0, (count 5 (by decide) 24 (5 * n) : ZMod (5 ^ (padicValNat 2 24 + 5))) =
      count 5 (by decide) 24 n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hv : padicValNat 2 24 = 3 := by
    have h₃ := (powerDividesIffValuation (p := 2) (k := 3) (by decide : 2 ≠ 1)
      (by decide : 24 ≠ 0)).mp (by decide)
    have h₄ (h : 4 ≤ padicValNat 2 24) : False :=
      (by decide : ¬ 2 ^ 4 ∣ (24 : ℕ)) ((powerDividesIffValuation (by decide : 2 ≠ 1)
        (by decide : 24 ≠ 0)).mpr h)
    exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge h₄)).antisymm h₃
  have hb : 1 ≤ (5 - 1) * (padicValNat 2 24 + 5 - 1) := by rw [hv]; decide
  have ht := (ulasZmija_problem63 5 24 5 (by decide)).mp h 1 (by decide) hb
  rw [hv] at ht
  have hchoose : (124 : ℕ).choose 119 = (124 : ℕ).choose 5 :=
    Nat.choose_symm (n := 124) (k := 5) (by decide)
  have hvalue : (124 : ℕ).choose 5 = 225150024 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have htest : dilationTest (ZMod (5 ^ (3 + 5))) 5 24 1 ≠ 0 := by
    simp only [dilationTest, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.choose_one_right, Nat.choose_self, mul_one]
    change (((124 : ℕ).choose 119 : ℕ) : ZMod (5 ^ (3 + 5))) + (-1) * 24 ≠ 0
    rw [hchoose, hvalue]
    decide
  exact htest ht

end CompositePartitions
