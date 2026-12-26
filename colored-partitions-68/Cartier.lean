module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace CompositePartitions

open Polynomial

private theorem pow_add_dvd {R : Type*} [CommRing R] (a b : R)
    (h : ℕ) (ha : a ^ h = 0) (d e : ℕ) (he : h + d ≤ e + 1) :
    b ^ d ∣ (a + b) ^ e := by
  rw [add_pow]
  apply Finset.dvd_sum
  intro j hj
  by_cases hjh : h ≤ j
  · obtain ⟨q, hq⟩ := pow_dvd_pow a hjh
    rw [hq, ha, zero_mul, zero_mul, zero_mul]
    exact dvd_zero _
  · have hjd : d ≤ e - j := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow b hjd) _) _

/-- The geometric sum polynomial for the digits of base `k`. -/
noncomputable def digitPolynomial (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range k, X ^ j

/-- Over the residue ring modulo `k^precision`, the rational function that enters
a Cartier step can be expressed with the fixed denominator `(1-X^k)^D`. -/
theorem digit_denominator_divides (k m precision D : ℕ)
    (hD : precision + (k - 1) * m ≤ (D + m) + 1) :
    (1 - X : (ZMod (k ^ precision))[X]) ^ ((k - 1) * m) ∣
      digitPolynomial (ZMod (k ^ precision)) k ^ (D + m) := by
  let R := ZMod (k ^ precision)
  let A : R[X] := digitPolynomial R k
  let c : R[X] := C (k : R)
  have heval : A.eval 1 = (k : R) := by simp [A, digitPolynomial]
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := A) (a := (1 : R))
  rw [heval, C_1] at hQ
  have he : A = c + (1 - X) * (-Q) := by
    have h := hQ
    change A - c = (X - 1) * Q at h
    calc
      A = c + (A - c) := by ring
      _ = _ := by rw [h]; ring
  have hc : c ^ precision = 0 := by
    change C (k : R) ^ precision = 0
    rw [← map_pow, ← Nat.cast_pow]
    exact (congrArg C (ZMod.natCast_self (k ^ precision))).trans C_0
  rw [show digitPolynomial R k = A from rfl, he]
  exact (pow_dvd_pow_of_dvd (dvd_mul_right (1 - X) (-Q)) _).trans
    (pow_add_dvd c ((1 - X) * (-Q)) precision hc ((k - 1) * m) (D + m) hD)

/-- Taking a digit section commutes with extracting a factor whose exponents
are all multiples of the base. -/
theorem section_mul_expand {R : Type*} [CommRing R]
    (k d : ℕ) (hk : k ≠ 0) (hd : d < k) (F G : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (k * n + d) (F * PowerSeries.expand k hk G) =
      PowerSeries.coeff n ((PowerSeries.mk fun j => PowerSeries.coeff (k * j + d) F) * G) := by
  classical
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let S := (Finset.antidiagonal (k * n + d)).filter (fun p : ℕ × ℕ => k ∣ p.2)
  let f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 F *
    PowerSeries.coeff p.2 (PowerSeries.expand k hk G)
  have coordinates (p : ℕ × ℕ) (hp : p ∈ S) :
      k * (p.1 / k) + d = p.1 ∧ k * (p.2 / k) = p.2 := by
    have h := Finset.mem_filter.mp hp
    have hs := Finset.mem_antidiagonal.mp h.1
    have he : (p.1 + p.2) % k = (k * n + d) % k := congrArg (fun x => x % k) hs
    have hd' : p.1 % k = d := by
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd h.2, add_zero, Nat.mod_mod,
        Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hd] using he
    exact ⟨hd' ▸ Nat.div_add_mod p.1 k, Nat.mul_div_cancel' h.2⟩
  calc
    _ = ∑ p ∈ S, f p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hnd : ¬ k ∣ p.2 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      simp only [f, PowerSeries.coeff_expand_of_not_dvd k hk G hnd, mul_zero]
    _ = _ := by
      refine Finset.sum_bij (fun p _ => (p.1 / k, p.2 / k)) ?_ ?_ ?_ ?_
      · intro p hp
        have h := Finset.mem_filter.mp hp
        have hs := Finset.mem_antidiagonal.mp h.1
        obtain ⟨h₁, h₂⟩ := coordinates p hp
        have heq : k * (p.1 / k + p.2 / k) = k * n := by rw [mul_add]; omega
        exact Finset.mem_antidiagonal.mpr (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) heq)
      · intro a ha b hb hab
        have h₁ := congrArg Prod.fst hab
        have h₂ := congrArg Prod.snd hab
        change a.1 / k = b.1 / k at h₁
        change a.2 / k = b.2 / k at h₂
        obtain ⟨ha₁, ha₂⟩ := coordinates a ha
        obtain ⟨hb₁, hb₂⟩ := coordinates b hb
        exact Prod.ext (ha₁.symm.trans (h₁ ▸ hb₁)) (ha₂.symm.trans (h₂ ▸ hb₂))
      · intro p hp
        have hp' := Finset.mem_antidiagonal.mp hp
        refine ⟨(k * p.1 + d, k * p.2), Finset.mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩, ?_⟩
        · apply Finset.mem_antidiagonal.mpr
          rw [← hp', mul_add]
          ring
        · congr 1
          · rw [Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt hd, add_zero]
          · exact Nat.mul_div_cancel_left p.2 (Nat.pos_of_ne_zero hk)
      · intro p hp
        simp only [f, PowerSeries.coeff_expand k hk G, if_pos (Finset.mem_filter.mp hp).2,
          PowerSeries.coeff_mk, (coordinates p hp).1]

theorem denominator_degree {R : Type*} [CommRing R] [Nontrivial R]
    (c : ℕ) (Q : R[X]) (hQ : Q ≠ 0) :
    (((1 - X) ^ c) * Q).natDegree = c + Q.natDegree := by
  have hX : (1 - X : R[X]) = C (-1) * (X - C 1) := by rw [C_neg, C_1, neg_one_mul]; ring
  have hu : IsUnit ((-1 : R) ^ c) := isUnit_one.neg.pow c
  have hm : (((X - C 1 : R[X]) ^ c)).Monic := (monic_X_sub_C (1 : R)).pow c
  rw [hX, mul_pow, ← map_pow, mul_assoc, natDegree_C_mul_of_isUnit hu]
  rw [natDegree_mul' (by rw [hm, one_mul]; exact leadingCoeff_ne_zero.mpr hQ)]
  rw [(monic_X_sub_C (1 : R)).natDegree_pow, natDegree_X_sub_C, mul_one]

/-- The numerator in the Cartier transition has the degree needed for closure
on polynomials of degree at most `D`. -/
theorem exists_transition_polynomial (k m precision D : ℕ)
    (hk : 2 ≤ k) (hp : 1 ≤ precision)
    (hD : precision + (k - 1) * m ≤ (D + m) + 1) :
    ∃ Q : (ZMod (k ^ precision))[X], Q.natDegree ≤ (k - 1) * D ∧
      (1 - X) ^ ((k - 1) * m) * Q = digitPolynomial (ZMod (k ^ precision)) k ^ (D + m) := by
  let R := ZMod (k ^ precision)
  have hmod : 1 < k ^ precision := one_lt_pow₀ (by omega) (by omega)
  let factModulus : Fact (1 < k ^ precision) := ⟨hmod⟩
  have nontrivialRing : Nontrivial R := ZMod.nontrivial (k ^ precision)
  obtain ⟨Q, hQ⟩ := digit_denominator_divides k m precision D hD
  refine ⟨Q, ?_, hQ.symm⟩
  by_cases hz : Q = 0
  · simp [hz]
  have hsum : (digitPolynomial R k).natDegree ≤ k - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_X_pow_le j).trans (by have := Finset.mem_range.mp hj; omega)
  have hpow := natDegree_pow_le_of_le (D + m) hsum
  rw [hQ, denominator_degree _ _ hz, Nat.mul_comm (D + m), Nat.mul_add] at hpow
  omega

private theorem lift_factor {R : Type*} [CommRing R] (k m D : ℕ) (hk : k ≠ 0)
    (Q : R[X]) (H G : PowerSeries R)
    (hQ : (1 - X) ^ ((k - 1) * m) * Q = digitPolynomial R k ^ (D + m))
    (hG : (1 - PowerSeries.X) ^ D * G = H)
    (hH : (1 - PowerSeries.X) ^ ((k - 1) * m) * H =
      (digitPolynomial R k : PowerSeries R) ^ m * PowerSeries.expand k hk H) :
    G = (Q : PowerSeries R) * PowerSeries.expand k hk G := by
  let B := (1 - PowerSeries.X : PowerSeries R)
  let A := (digitPolynomial R k : PowerSeries R)
  let c := (k - 1) * m
  let e := PowerSeries.expand k hk (R := R)
  change B ^ c * H = A ^ m * e H at hH
  change B ^ D * G = H at hG
  have hQ' : B ^ c * (Q : PowerSeries R) = A ^ (D + m) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X] using
      congrArg (fun P : R[X] => (P : PowerSeries R)) hQ
  have he : e B = A * B := by
    have hg : digitPolynomial R k * (1 - X) = 1 - X ^ k := geom_sum_mul_neg X k
    have hg' : A * B = 1 - PowerSeries.X ^ k := by
      simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X] using
        congrArg (fun P : R[X] => (P : PowerSeries R)) hg
    simpa only [e, B, map_sub, map_one, PowerSeries.expand_X] using hg'.symm
  have hu : IsUnit (B ^ (c + D)) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B])).pow _
  apply hu.mul_left_cancel
  calc
    B ^ (c + D) * G = B ^ c * H := by rw [pow_add, mul_assoc, hG]
    _ = A ^ m * e H := hH
    _ = A ^ m * (e B ^ D * e G) := by rw [← hG, map_mul, map_pow]
    _ = B ^ (c + D) * ((Q : PowerSeries R) * e G) := by
      rw [he, mul_pow, pow_add]
      calc
        _ = (A ^ (D + m)) * (B ^ D * e G) := by rw [pow_add]; ring
        _ = (B ^ c * (Q : PowerSeries R)) * (B ^ D * e G) := by rw [hQ']
        _ = _ := by ring

/-- The digit transition, represented as a polynomial of degree at most `D`. -/
noncomputable def transition {R : Type*} [CommRing R]
    (k d D : ℕ) (Q P : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (D + 1), monomial j ((P * Q).coeff (k * j + d))

theorem transition_degree {R : Type*} [CommRing R]
    (k d D : ℕ) (Q P : R[X]) : (transition k d D Q P).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj; omega)

theorem transition_coeff_of_degree {R : Type*} [CommRing R]
    (k d D : ℕ) (hk : k ≠ 0) (Q P : R[X])
    (hbound : (P * Q).natDegree ≤ k * D) (j : ℕ) :
    (transition k d D Q P).coeff j = (P * Q).coeff (k * j + d) := by
  unfold transition
  rw [finsetSum_coeff]
  by_cases hj : j ≤ D
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [coeff_monomial, hb]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · have hn : k * D < k * j + d :=
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hk)).trans_le (Nat.le_add_right _ _)
    rw [coeff_eq_zero_of_natDegree_lt (hbound.trans_lt hn)]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
    simp [coeff_monomial, hbj]

theorem transition_coeff {R : Type*} [CommRing R]
    (k d D : ℕ) (hk : k ≠ 0) (Q P : R[X])
    (hQ : Q.natDegree ≤ (k - 1) * D) (hP : P.natDegree ≤ D) (j : ℕ) :
    (transition k d D Q P).coeff j = (P * Q).coeff (k * j + d) := by
  apply transition_coeff_of_degree k d D hk Q P _ j
  have h := natDegree_mul_le_of_le hP hQ
  rwa [show D + (k - 1) * D = k * D from by
    calc
      _ = (1 + (k - 1)) * D := by rw [add_mul, one_mul]
      _ = _ := congrArg (· * D) (by omega)] at h

/-- Every digit section acts on the same finite-dimensional numerator space. -/
theorem exists_digit_representation (k m precision D : ℕ) (hk : 2 ≤ k) (hp : 1 ≤ precision)
    (hD : precision + (k - 1) * m ≤ (D + m) + 1)
    (H : PowerSeries (ZMod (k ^ precision)))
    (hH : (1 - PowerSeries.X) ^ ((k - 1) * m) * H =
      (digitPolynomial (ZMod (k ^ precision)) k : PowerSeries (ZMod (k ^ precision))) ^ m *
        PowerSeries.expand k (by omega : k ≠ 0) H) :
    ∃ (Q : (ZMod (k ^ precision))[X]) (G : PowerSeries (ZMod (k ^ precision))),
      (1 - PowerSeries.X) ^ D * G = H ∧ Q.natDegree ≤ (k - 1) * D ∧
      ∀ (P : (ZMod (k ^ precision))[X]), P.natDegree ≤ D → ∀ d < k,
        (transition k d D Q P).natDegree ≤ D ∧ ∀ n : ℕ,
          PowerSeries.coeff (k * n + d) ((P : PowerSeries (ZMod (k ^ precision))) * G) =
            PowerSeries.coeff n ((transition k d D Q P : PowerSeries (ZMod (k ^ precision))) * G) := by
  let R := ZMod (k ^ precision)
  let B := (1 - PowerSeries.X : PowerSeries R) ^ D
  let G := PowerSeries.invOfUnit B 1 * H
  have hB : PowerSeries.constantCoeff B = 1 := by simp [B]
  have hG : B * G = H := by
    unfold G
    rw [← mul_assoc, PowerSeries.mul_invOfUnit B 1 (by simpa using hB), one_mul]
  obtain ⟨Q, hQdeg, hQ⟩ := exists_transition_polynomial k m precision D hk hp hD
  have hGexp := lift_factor k m D (by omega) Q H G hQ hG hH
  refine ⟨Q, G, hG, hQdeg, fun P hP d hd => ⟨transition_degree _ _ _ _ _, ?_⟩⟩
  intro n
  change PowerSeries.coeff (k * n + d) ((P : PowerSeries R) * G) =
    PowerSeries.coeff n ((transition k d D Q P : PowerSeries R) * G)
  conv_lhs => rw [hGexp, ← mul_assoc, ← Polynomial.coe_mul]
  rw [section_mul_expand k d (by omega) hd]
  congr 2
  ext j
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, transition_coeff k d D (by omega) Q P hQdeg hP]

end CompositePartitions
