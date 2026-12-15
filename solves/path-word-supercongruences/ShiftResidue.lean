import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace PathWordArithmetic

open MvPolynomial

noncomputable section

abbrev DigitPolynomial := MvPolynomial (Fin 2) ℤ

private def X₀ : DigitPolynomial := X 0
private def X₁ : DigitPolynomial := X 1

/-- The signed binomial substitution associated with one shifted vertex. -/
def shiftDigitTransform : DigitPolynomial →+* DigitPolynomial :=
  eval₂Hom C ![-X₁, X₀ + X₁]

private theorem transform_x₀ : shiftDigitTransform X₀ = -X₁ := by
  simp [X₀, shiftDigitTransform]

private theorem transform_x₁ : shiftDigitTransform X₁ = X₀ + X₁ := by
  simp [X₁, shiftDigitTransform]

/-- Each row of the signed binomial matrix is a homogeneous monomial image. -/
theorem shiftDigitTransform_basis (n u : ℕ) :
    shiftDigitTransform (X₀ ^ u * X₁ ^ (n - u)) =
      (-X₁) ^ u * (X₀ + X₁) ^ (n - u) := by
  simp [transform_x₀, transform_x₁]

private theorem transform_cube_x₀ :
    shiftDigitTransform (shiftDigitTransform (shiftDigitTransform X₀)) = -X₀ := by
  simp [transform_x₀, transform_x₁]

private theorem transform_cube_x₁ :
    shiftDigitTransform (shiftDigitTransform (shiftDigitTransform X₁)) = -X₁ := by
  simp [transform_x₀, transform_x₁]

/-- The cube of the substitution is the identity on every even-degree basis monomial. -/
theorem shiftDigitTransform_cube_basis (n u : ℕ) (hu : u ≤ n) (hn : Even n) :
    let f := X₀ ^ u * X₁ ^ (n - u)
    shiftDigitTransform (shiftDigitTransform (shiftDigitTransform f)) = f := by
  simp only [map_mul, map_pow, transform_cube_x₀, transform_cube_x₁]
  calc
    (-X₀) ^ u * (-X₁) ^ (n - u) =
        (-1 : DigitPolynomial) ^ (u + (n - u)) * (X₀ ^ u * X₁ ^ (n - u)) := by
      rw [← neg_one_mul X₀, ← neg_one_mul X₁, mul_pow, mul_pow, pow_add]
      ac_rfl
    _ = X₀ ^ u * X₁ ^ (n - u) := by
      rw [Nat.add_sub_of_le hu, hn.neg_one_pow, one_mul]

/-- The first two iterates of the zero-cut basis vector. -/
theorem shiftDigitTransform_zero_cut (n : ℕ) :
    shiftDigitTransform (X₁ ^ n) = (X₀ + X₁) ^ n ∧
      shiftDigitTransform (shiftDigitTransform (X₁ ^ n)) = X₀ ^ n := by
  constructor
  · simp [transform_x₁]
  · simp [transform_x₀, transform_x₁]

private theorem choose_split_digit {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (i j : ℕ) (ha : a < p) (hb : b < p) :
    (p * i + a).choose (p * j + b) ≡ a.choose b * i.choose j [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : (p * i + a) / p = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add]
  have hj : (p * j + b) / p = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add]
  simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hi, hj]
    using (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p * i + a) (k := p * j + b))

/-- Lucas splitting of the two cut counts at a shifted vertex, including digit carries. -/
theorem shifted_cut_digit_split {p : ℕ} [Fact p.Prime]
    (i j q u v : ℕ) (hu : u < p) (hv : v < p) :
    let top := p * (i + q) + (p - 1)
    let left := p * i + u
    let right := p * j + v
    top.choose left * (top - left).choose right ≡
      ((i + q).choose i * q.choose j) * ((p - 1).choose u * (p - 1 - u).choose v)
      [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrem : p * (i + q) + (p - 1) - (p * i + u) = p * q + (p - 1 - u) := by
    rw [Nat.mul_add]
    omega
  dsimp
  rw [hrem]
  have hleft := choose_split_digit (p := p) (i + q) i (a := p - 1) (b := u)
    (by omega) hu
  have hright := choose_split_digit (p := p) q j (a := p - 1 - u) (b := v)
    (by omega) hv
  convert hleft.mul hright using 1
  ac_rfl

/-- The row multiplier in the low-digit binomial matrix becomes the alternating sign. -/
theorem choose_prime_sub_one_sign {p : ℕ} [Fact p.Prime] (u : ℕ) (hu : u < p) :
    ((p - 1).choose u : ZMod p) = (-1 : ZMod p) ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
      have hlt : u < p := Nat.lt_of_succ_lt hu
      have hs := Nat.choose_succ_right_eq (p - 1) u
      have hstep := congrArg (fun x : ℕ => (x : ZMod p)) hs
      simp only [Nat.cast_mul] at hstep
      rw [ih hlt] at hstep
      have hsum : (↑(p - 1 - u) : ZMod p) + ↑(u + 1) = 0 := by
        rw [← Nat.cast_add, show p - 1 - u + (u + 1) = p by omega, ZMod.natCast_self]
      rw [eq_neg_iff_add_eq_zero.mpr hsum] at hstep
      have hne : (↑(u + 1) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hu
      apply mul_right_cancel₀ hne
      simpa only [pow_succ, mul_neg, mul_neg_one, neg_mul, mul_one] using hstep

private theorem alternating_choose_positive_block (n a b : ℕ) :
    (∑ t ∈ Finset.range (b + 1), (-1 : ℤ) ^ t * (n + 1).choose (a + t + 1)) =
      (-1 : ℤ) ^ b * n.choose (a + b + 1) + n.choose a := by
  induction b with
  | zero =>
      simp [Nat.choose_succ_succ, Nat.cast_add, add_comm]
  | succ b ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      have h₁ : a + (b + 1) = a + b + 1 := by omega
      simp only [h₁]
      ring

/-- An alternating binomial block of odd size reduces to its two endpoints. -/
theorem alternating_choose_even_block (n a b : ℕ) (hb : Even b) :
    (∑ t ∈ Finset.range (b + 1), (-1 : ℤ) ^ t * (n + 1).choose (a + t)) =
      (n.choose (a + b) : ℤ) + if a = 0 then 0 else n.choose (a - 1) := by
  cases a with
  | zero =>
      simpa [hb.neg_one_pow] using
        (Int.alternating_sum_range_choose_eq_choose (n := n) (m := b))
  | succ a =>
      have h := alternating_choose_positive_block n a b
      simp only [hb.neg_one_pow, one_mul] at h
      simpa only [Nat.succ_add, Nat.add_succ, Nat.succ_ne_zero, if_false,
        Nat.succ_sub_one] using h

end

end PathWordArithmetic
