module

public import RationalDigits
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace CompositePartitions

open PowerSeries

private theorem expand_geometric_power {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (hb : expand p hp (1 - X : PowerSeries R) = (1 - X) ^ p) :
    expand p hp (geometric R) = geometric R ^ p := by
  have hu : IsUnit ((1 - X : PowerSeries R) ^ p) :=
    (isUnit_iff_constantCoeff.mpr (by simp)).pow _
  apply hu.mul_left_cancel
  calc
    _ = expand p hp ((1 - X) * geometric R) := by rw [map_mul, hb]
    _ = _ := by rw [geometric_mul_base, map_one, ← mul_pow, geometric_mul_base, one_pow]

private theorem factored_digit {R : Type*} [CommRing R] (p u : ℕ) (hp : p ≠ 0)
    (hu : u ≠ 0) (hpu : p * u = 6)
    (hb : expand p hp (1 - X : PowerSeries R) = (1 - X) ^ p) :
    (digitPolynomial R 6 : PowerSeries R) =
      expand p hp (digitPolynomial R u : PowerSeries R) * (1 - X) ^ (p - 1) := by
  have hunit : IsUnit (1 - X : PowerSeries R) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_right_cancel
  calc
    _ = expand 6 (by decide) (1 - X : PowerSeries R) := (expand_base 6 (by decide)).symm
    _ = expand p hp (expand u hu (1 - X : PowerSeries R)) := by
      simpa only [hpu] using (expand_mul p hp u hu (1 - X : PowerSeries R))
    _ = _ := by
      rw [expand_base u hu, map_mul, hb, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ p)]

/-- A prime Frobenius identity makes a digit step decrease the required
denominator. The second section uses the remaining factor of the base. -/
theorem lower_denominator {R : Type*} [CommRing R] (p u d e : ℕ)
    (hp : p ≠ 0) (hu : u ≠ 0) (hpu : p * u = 6)
    (hb : expand p hp (1 - X : PowerSeries R) = (1 - X) ^ p)
    (he : d + p * (u - 1) ≤ p * e)
    {F : PowerSeries R} (hF : HasDenominator d F) :
    HasDenominator e (rationalStep F) := by
  obtain ⟨P, hP, rfl⟩ := hF
  let Y := geometric R
  let A : PowerSeries R := digitPolynomial R u
  let gap := p * e - (d + p * (u - 1))
  have hgap : gap + (d + p * (u - 1)) = p * e := Nat.sub_add_cancel he
  have hbase : p * (u - 1) = 6 - p := by rw [Nat.mul_sub, hpu, mul_one]
  have hp' : p ≤ 6 := by
    have h := Nat.mul_le_mul_left p (show 1 ≤ u by omega)
    rwa [mul_one, hpu] at h
  have hsum : (p - 1) + (6 - p) = 5 := by omega
  have he' : u - 1 ≤ e := Nat.le_of_mul_le_mul_left
    (by omega : p * (u - 1) ≤ p * e) (Nat.pos_of_ne_zero hp)
  let P₀ := P * (1 - Polynomial.X) ^ gap
  have hP₀ : P₀.natDegree ≤ p * (e - (u - 1)) := by
    have hdeg : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    have h := Polynomial.natDegree_mul_le_of_le hP (Polynomial.natDegree_pow_le_of_le gap hdeg)
    have heq : d + gap = p * (e - (u - 1)) := by
      rw [Nat.mul_sub]
      omega
    exact h.trans_eq (by simpa only [mul_one] using heq)
  have hy : expand p hp (Y ^ e) = Y ^ (p * e) := by
    rw [map_pow, expand_geometric_power p hp hb, pow_mul]
  have hQ : ((P₀ : Polynomial R) : PowerSeries R) * expand p hp (A * Y ^ e) =
      (P : PowerSeries R) * Y ^ d * ((digitPolynomial R 6 : PowerSeries R) * Y ^ 5) := by
    rw [map_mul, hy, factored_digit p u hp hu hpu hb]
    simp only [P₀, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, mul_assoc]
    have hY₁ : (1 - X) ^ gap * Y ^ (p * e) = Y ^ (d + (6 - p)) := by
      rw [← hbase, ← hgap, base_pow_cancel_geometric]
    have hY₂ : (1 - X) ^ (p - 1) * Y ^ 5 = Y ^ (6 - p) := by
      rw [← hsum, base_pow_cancel_geometric]
    calc
      _ = (P : PowerSeries R) * expand p hp A * ((1 - X) ^ gap * Y ^ (p * e)) := by ring
      _ = _ := by rw [hY₁, pow_add, hY₂]; ring
  have hd₁ : 2 % p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp)
  have hd₂ : 2 / p < u := Nat.div_lt_of_lt_mul (by rw [hpu]; decide)
  have hsection : HasDenominator e
      (sectionSeries p (2 % p)
        ((P : PowerSeries R) * Y ^ d * ((digitPolynomial R 6 : PowerSeries R) * Y ^ 5))) := by
    rw [← hQ, section_expand_factor p _ hp hd₁, section_coe p _ _ hp P₀ hP₀]
    let Q := transition p (2 % p) (e - (u - 1)) 1 P₀
    refine ⟨Q * digitPolynomial R u, ?_, ?_⟩
    · exact (Polynomial.natDegree_mul_le_of_le (transition_degree _ _ _ _ _)
        (digit_degree_le R u)).trans (by omega)
    · simp only [Q, A, Y, Polynomial.coe_mul, mul_assoc]
  have hh := section_hasDenominator u (2 / p) e hu hd₂ hsection
  rw [section_comp, hpu, Nat.div_add_mod] at hh
  exact hh

private theorem expand_base_two :
    expand 2 (by decide) (1 - X : PowerSeries (ZMod 2)) = (1 - X) ^ 2 := by
  rw [map_sub, map_one, expand_X]
  have h : (2 : PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (fun a : ZMod 2 => PowerSeries.C a) (show (2 : ZMod 2) = 0 by decide)
  linear_combination (X - X ^ 2) * h

private theorem expand_base_three :
    expand 3 (by decide) (1 - X : PowerSeries (ZMod 3)) = (1 - X) ^ 3 := by
  rw [map_sub, map_one, expand_X]
  have h : (3 : PowerSeries (ZMod 3)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (fun a : ZMod 3 => PowerSeries.C a) (show (3 : ZMod 3) = 0 by decide)
  linear_combination (X - X ^ 2) * h

theorem step_reduces_two (d : ℕ) {F : PowerSeries (ZMod 2)} (hF : HasDenominator d F) :
    HasDenominator (max 5 (d - 1)) (rationalStep F) := by
  apply hasDenominator_mono (d := (d + 5) / 2) (by omega)
  exact lower_denominator 2 3 d ((d + 5) / 2) (by decide) (by decide) (by decide)
    expand_base_two (by omega) hF

theorem step_reduces_three (d : ℕ) {F : PowerSeries (ZMod 3)} (hF : HasDenominator d F) :
    HasDenominator (max 2 (d - 1)) (rationalStep F) := by
  apply hasDenominator_mono (d := (d + 5) / 3) (by omega)
  exact lower_denominator 3 2 d ((d + 5) / 3) (by decide) (by decide) (by decide)
    expand_base_three (by omega) hF

/-- After at most the original denominator degree many digit steps, only the
bounded denominator remains. -/
theorem iterate_reduces {R : Type*} [CommRing R] (target D t : ℕ)
    (step : ∀ d : ℕ, ∀ F : PowerSeries R, HasDenominator d F →
      HasDenominator (max target (d - 1)) (rationalStep F))
    {F : PowerSeries R} (hF : HasDenominator D F) :
    HasDenominator (max target (D - t)) ((rationalStep^[t]) F) := by
  induction t with
  | zero => exact hasDenominator_mono (by simp) hF
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hasDenominator_mono (by omega) (step _ _ ih)

end CompositePartitions
