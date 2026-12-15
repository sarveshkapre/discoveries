import Mathlib

/-!
# A quartic obstruction for the single-tail sector of Erdős Problem #307

This file isolates the reciprocity step behind the new single-tail
certificate.  The arithmetic-derivative reduction supplies the congruence
`4*A*q^2 ≡ y^2 (mod x)`, with `x`, `q`, and `y` pairwise coprime as used
below.  The theorem proves that the square root `x` has Jacobi symbol `+1`
modulo `A` whenever `A = 1 (mod 4)`.
-/

open NumberTheorySymbols

namespace Erdos307SingleTail

/-- A square-root congruence coming from the two single-tail square equations
forces the root to have Jacobi symbol `+1` modulo a coefficient congruent to
one modulo four. -/
theorem jacobi_root_one_of_tail_congruence
    {A q x y : ℕ}
    (A_mod_four : A % 4 = 1)
    (x_odd : Odd x)
    (q_coprime_x : Nat.Coprime q x)
    (y_coprime_x : Nat.Coprime y x)
    (tail_congruence :
      (((4 * A * q ^ 2 : ℕ) : ℤ) % x) = (((y ^ 2 : ℕ) : ℤ) % x)) :
    jacobiSym (x : ℤ) A = 1 := by
  have q_gcd : Int.gcd (q : ℤ) x = 1 := by
    simpa [Int.gcd_natCast_natCast] using q_coprime_x
  have y_gcd : Int.gcd (y : ℤ) x = 1 := by
    simpa [Int.gcd_natCast_natCast] using y_coprime_x
  have symbol_congruence :
      jacobiSym (((4 * A * q ^ 2 : ℕ) : ℤ)) x =
        jacobiSym (((y ^ 2 : ℕ) : ℤ)) x :=
    jacobiSym.mod_left' tail_congruence
  have coefficient_symbol : jacobiSym (A : ℤ) x = 1 := by
    simpa [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
      jacobiSym.at_four x_odd, jacobiSym.sq_one' q_gcd,
      jacobiSym.sq_one' y_gcd] using symbol_congruence
  rw [← coefficient_symbol]
  exact (jacobiSym.quadratic_reciprocity_one_mod_four A_mod_four x_odd).symm

/-- For a prime coefficient, the preceding Jacobi conclusion and Euler's
criterion say exactly that `D` is a fourth power modulo `A`. -/
theorem quartic_residue_of_tail_congruence
    {A D q x y : ℕ} [Fact A.Prime]
    (A_mod_four : A % 4 = 1)
    (x_odd : Odd x)
    (q_coprime_x : Nat.Coprime q x)
    (y_coprime_x : Nat.Coprime y x)
    (tail_congruence :
      (((4 * A * q ^ 2 : ℕ) : ℤ) % x) = (((y ^ 2 : ℕ) : ℤ) % x))
    (root_relation : ((x : ZMod A) ^ 2) = (D : ZMod A)) :
    (D : ZMod A) ^ ((A - 1) / 4) = 1 := by
  have root_jacobi : jacobiSym (x : ℤ) A = 1 :=
    jacobi_root_one_of_tail_congruence A_mod_four x_odd q_coprime_x
      y_coprime_x tail_congruence
  have root_legendre : legendreSym A (x : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact root_jacobi
  have root_euler : (x : ZMod A) ^ (A / 2) = 1 := by
    have criterion := legendreSym.eq_pow A (x : ℤ)
    rw [root_legendre] at criterion
    simpa using criterion.symm
  have exponent_identity : A / 2 = 2 * ((A - 1) / 4) := by
    omega
  calc
    (D : ZMod A) ^ ((A - 1) / 4) = ((x : ZMod A) ^ 2) ^ ((A - 1) / 4) := by
      rw [root_relation]
    _ = (x : ZMod A) ^ (2 * ((A - 1) / 4)) := by rw [pow_mul]
    _ = (x : ZMod A) ^ (A / 2) := by rw [exponent_identity]
    _ = 1 := root_euler

/-- End-to-end form of the obstruction for the two single-tail square
equations.  Here `A - B = 4D` is written without natural-number subtraction
as `A = B + 4D`. -/
theorem quartic_residue_of_single_tail_equations
    {A B D q x y : ℕ} [Fact A.Prime]
    (A_mod_four : A % 4 = 1)
    (x_odd : Odd x)
    (q_coprime_x : Nat.Coprime q x)
    (y_coprime_x : Nat.Coprime y x)
    (coefficient_relation : A = B + 4 * D)
    (x_square : x ^ 2 = A * q + D)
    (y_square : y ^ 2 = B * q + D) :
    (D : ZMod A) ^ ((A - 1) / 4) = 1 := by
  have arithmetic_identity :
      4 * A * q ^ 2 + x ^ 2 = y ^ 2 + 4 * q * x ^ 2 := by
    nlinarith
  have tail_congruence :
      (((4 * A * q ^ 2 : ℕ) : ℤ) % x) = (((y ^ 2 : ℕ) : ℤ) % x) := by
    have reduced := congrArg (fun n : ℕ => ((n : ℤ) % x)) arithmetic_identity
    simpa [pow_two, Nat.cast_add, Nat.cast_mul, Int.add_emod, Int.mul_emod]
      using reduced
  have root_relation : ((x : ZMod A) ^ 2) = (D : ZMod A) := by
    have reduced := congrArg (fun n : ℕ => (n : ZMod A)) x_square
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using reduced
  exact quartic_residue_of_tail_congruence A_mod_four x_odd q_coprime_x
    y_coprime_x tail_congruence root_relation

/-- The negative companion congruence determines the fourth-power sign at a
prime coefficient `B = 1 (mod 4)`.  Unlike the `A`-side theorem, its right
side records the residue class of the actual root `y` modulo four. -/
theorem signed_quartic_residue_of_second_tail_congruence
    {B D q x y : ℕ} [Fact B.Prime]
    (B_mod_four : B % 4 = 1)
    (y_odd : Odd y)
    (q_coprime_y : Nat.Coprime q y)
    (x_coprime_y : Nat.Coprime x y)
    (tail_congruence :
      (((4 * B * q ^ 2 : ℕ) : ℤ) % y) = ((-((x ^ 2 : ℕ) : ℤ)) % y))
    (root_relation : ((y : ZMod B) ^ 2) = (D : ZMod B)) :
    (D : ZMod B) ^ ((B - 1) / 4) = (jacobiSym (-1) y : ZMod B) := by
  have q_gcd : Int.gcd (q : ℤ) y = 1 := by
    simpa [Int.gcd_natCast_natCast] using q_coprime_y
  have x_gcd : Int.gcd (x : ℤ) y = 1 := by
    simpa [Int.gcd_natCast_natCast] using x_coprime_y
  have symbol_congruence :
      jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y =
      jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y :=
    jacobiSym.mod_left' tail_congruence
  have left_symbol :
      jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y = jacobiSym (B : ℤ) y := by
    simp [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
      jacobiSym.at_four y_odd, jacobiSym.sq_one' q_gcd]
  have negative_square_symbol :
      jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y = jacobiSym (-1) y := by
    rw [show -((x ^ 2 : ℕ) : ℤ) = -((x : ℤ) ^ 2) by norm_num]
    rw [jacobiSym.neg _ y_odd, jacobiSym.sq_one' x_gcd,
      jacobiSym.at_neg_one y_odd, mul_one]
  have coefficient_symbol : jacobiSym (B : ℤ) y = jacobiSym (-1) y := by
    calc
      jacobiSym (B : ℤ) y =
          jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y := left_symbol.symm
      _ = jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y := symbol_congruence
      _ = jacobiSym (-1) y := negative_square_symbol
  have root_jacobi : jacobiSym (y : ℤ) B = jacobiSym (-1) y := by
    calc
      jacobiSym (y : ℤ) B = jacobiSym (B : ℤ) y :=
        (jacobiSym.quadratic_reciprocity_one_mod_four B_mod_four y_odd).symm
      _ = jacobiSym (-1) y := coefficient_symbol
  have root_legendre : legendreSym B (y : ℤ) = jacobiSym (-1) y := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact root_jacobi
  have root_euler :
      (y : ZMod B) ^ (B / 2) = (jacobiSym (-1) y : ZMod B) := by
    have criterion := legendreSym.eq_pow B (y : ℤ)
    rw [root_legendre] at criterion
    simpa using criterion.symm
  have exponent_identity : B / 2 = 2 * ((B - 1) / 4) := by
    omega
  calc
    (D : ZMod B) ^ ((B - 1) / 4) = ((y : ZMod B) ^ 2) ^ ((B - 1) / 4) := by
      rw [root_relation]
    _ = (y : ZMod B) ^ (2 * ((B - 1) / 4)) := by rw [pow_mul]
    _ = (y : ZMod B) ^ (B / 2) := by rw [exponent_identity]
    _ = (jacobiSym (-1) y : ZMod B) := root_euler

/-- When the prime companion coefficient is `3 (mod 4)`, the negative tail
congruence forces the actual root `y` to be a quadratic residue modulo `B`.
The two reciprocity signs cancel. -/
theorem quadratic_root_of_second_tail_congruence_three_mod_four
    {B q x y : ℕ} [Fact B.Prime]
    (B_mod_four : B % 4 = 3)
    (y_odd : Odd y)
    (q_coprime_y : Nat.Coprime q y)
    (x_coprime_y : Nat.Coprime x y)
    (tail_congruence :
      (((4 * B * q ^ 2 : ℕ) : ℤ) % y) = ((-((x ^ 2 : ℕ) : ℤ)) % y)) :
    legendreSym B (y : ℤ) = 1 := by
  have q_gcd : Int.gcd (q : ℤ) y = 1 := by
    simpa [Int.gcd_natCast_natCast] using q_coprime_y
  have x_gcd : Int.gcd (x : ℤ) y = 1 := by
    simpa [Int.gcd_natCast_natCast] using x_coprime_y
  have symbol_congruence :
      jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y =
      jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y :=
    jacobiSym.mod_left' tail_congruence
  have left_symbol :
      jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y = jacobiSym (B : ℤ) y := by
    simp [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
      jacobiSym.at_four y_odd, jacobiSym.sq_one' q_gcd]
  have negative_square_symbol :
      jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y = jacobiSym (-1) y := by
    rw [show -((x ^ 2 : ℕ) : ℤ) = -((x : ℤ) ^ 2) by norm_num]
    rw [jacobiSym.neg _ y_odd, jacobiSym.sq_one' x_gcd,
      jacobiSym.at_neg_one y_odd, mul_one]
  have coefficient_symbol : jacobiSym (B : ℤ) y = jacobiSym (-1) y := by
    calc
      jacobiSym (B : ℤ) y =
          jacobiSym (((4 * B * q ^ 2 : ℕ) : ℤ)) y := left_symbol.symm
      _ = jacobiSym (-((x ^ 2 : ℕ) : ℤ)) y := symbol_congruence
      _ = jacobiSym (-1) y := negative_square_symbol
  have B_odd : Odd B := by
    exact Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three B_mod_four)
  have root_jacobi : jacobiSym (y : ℤ) B = 1 := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp y_odd) with y_mod_four | y_mod_four
    · calc
        jacobiSym (y : ℤ) B = jacobiSym (B : ℤ) y :=
          jacobiSym.quadratic_reciprocity_one_mod_four y_mod_four B_odd
        _ = jacobiSym (-1) y := coefficient_symbol
        _ = 1 := by
          rw [jacobiSym.at_neg_one y_odd, ZMod.χ₄_nat_one_mod_four y_mod_four]
    · have reciprocity :=
        jacobiSym.quadratic_reciprocity_three_mod_four B_mod_four y_mod_four
      have negative_root : -jacobiSym (y : ℤ) B = -1 := by
        calc
          -jacobiSym (y : ℤ) B = jacobiSym (B : ℤ) y := reciprocity.symm
          _ = jacobiSym (-1) y := coefficient_symbol
          _ = -1 := by
            rw [jacobiSym.at_neg_one y_odd,
              ZMod.χ₄_nat_three_mod_four y_mod_four]
      omega
  rw [jacobiSym.legendreSym.to_jacobiSym]
  exact root_jacobi

/-- For `B = 3 (mod 4)`, the root selected by the coupled equations is the
unique quadratic-residue square root `D^((B+1)/4)` modulo `B`. -/
theorem canonical_root_of_second_tail_congruence_three_mod_four
    {B D q x y : ℕ} [Fact B.Prime]
    (B_mod_four : B % 4 = 3)
    (y_odd : Odd y)
    (q_coprime_y : Nat.Coprime q y)
    (x_coprime_y : Nat.Coprime x y)
    (tail_congruence :
      (((4 * B * q ^ 2 : ℕ) : ℤ) % y) = ((-((x ^ 2 : ℕ) : ℤ)) % y))
    (root_relation : ((y : ZMod B) ^ 2) = (D : ZMod B)) :
    (y : ZMod B) = (D : ZMod B) ^ ((B + 1) / 4) := by
  have root_legendre : legendreSym B (y : ℤ) = 1 :=
    quadratic_root_of_second_tail_congruence_three_mod_four B_mod_four y_odd
      q_coprime_y x_coprime_y tail_congruence
  have root_euler : (y : ZMod B) ^ (B / 2) = 1 := by
    have criterion := legendreSym.eq_pow B (y : ℤ)
    rw [root_legendre] at criterion
    simpa using criterion.symm
  have exponent_identity : 2 * ((B + 1) / 4) = B / 2 + 1 := by
    omega
  calc
    (y : ZMod B) = 1 * (y : ZMod B) := by rw [one_mul]
    _ = (y : ZMod B) ^ (B / 2) * (y : ZMod B) := by rw [root_euler]
    _ = (y : ZMod B) ^ (B / 2 + 1) := by rw [pow_succ]
    _ = (y : ZMod B) ^ (2 * ((B + 1) / 4)) := by rw [exponent_identity]
    _ = ((y : ZMod B) ^ 2) ^ ((B + 1) / 4) := by rw [pow_mul]
    _ = (D : ZMod B) ^ ((B + 1) / 4) := by rw [root_relation]

/-- End-to-end signed `B`-side quartic law from the two single-tail square
equations and `A - B = 4D`. -/
theorem signed_quartic_residue_of_single_tail_equations
    {A B D q x y : ℕ} [Fact B.Prime]
    (B_mod_four : B % 4 = 1)
    (y_odd : Odd y)
    (q_coprime_y : Nat.Coprime q y)
    (x_coprime_y : Nat.Coprime x y)
    (coefficient_relation : A = B + 4 * D)
    (x_square : x ^ 2 = A * q + D)
    (y_square : y ^ 2 = B * q + D) :
    (D : ZMod B) ^ ((B - 1) / 4) = (jacobiSym (-1) y : ZMod B) := by
  have arithmetic_identity :
      4 * B * q ^ 2 + x ^ 2 = (4 * q + 1) * y ^ 2 := by
    nlinarith
  have sum_zero :
      (((4 * B * q ^ 2 + x ^ 2 : ℕ) : ℤ)) ≡ 0 [ZMOD y] := by
    rw [Int.modEq_zero_iff_dvd]
    use (((4 * q + 1) * y : ℕ) : ℤ)
    have reduced := congrArg (fun n : ℕ => (n : ℤ)) arithmetic_identity
    simpa [pow_two, Nat.cast_add, Nat.cast_mul, mul_assoc, mul_left_comm,
      mul_comm] using reduced
  have tail_mod :
      (((4 * B * q ^ 2 : ℕ) : ℤ)) ≡ -((x ^ 2 : ℕ) : ℤ) [ZMOD y] := by
    apply Int.ModEq.add_right_cancel' (((x ^ 2 : ℕ) : ℤ))
    simpa [Nat.cast_add] using sum_zero
  have root_relation : ((y : ZMod B) ^ 2) = (D : ZMod B) := by
    have reduced := congrArg (fun n : ℕ => (n : ZMod B)) y_square
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using reduced
  exact signed_quartic_residue_of_second_tail_congruence B_mod_four y_odd
    q_coprime_y x_coprime_y tail_mod.eq root_relation

/-- End-to-end canonical-root law for a prime companion coefficient
`B = 3 (mod 4)`. -/
theorem canonical_root_of_single_tail_equations_three_mod_four
    {A B D q x y : ℕ} [Fact B.Prime]
    (B_mod_four : B % 4 = 3)
    (y_odd : Odd y)
    (q_coprime_y : Nat.Coprime q y)
    (x_coprime_y : Nat.Coprime x y)
    (coefficient_relation : A = B + 4 * D)
    (x_square : x ^ 2 = A * q + D)
    (y_square : y ^ 2 = B * q + D) :
    (y : ZMod B) = (D : ZMod B) ^ ((B + 1) / 4) := by
  have arithmetic_identity :
      4 * B * q ^ 2 + x ^ 2 = (4 * q + 1) * y ^ 2 := by
    nlinarith
  have sum_zero :
      (((4 * B * q ^ 2 + x ^ 2 : ℕ) : ℤ)) ≡ 0 [ZMOD y] := by
    rw [Int.modEq_zero_iff_dvd]
    use (((4 * q + 1) * y : ℕ) : ℤ)
    have reduced := congrArg (fun n : ℕ => (n : ℤ)) arithmetic_identity
    simpa [pow_two, Nat.cast_add, Nat.cast_mul, mul_assoc, mul_left_comm,
      mul_comm] using reduced
  have tail_mod :
      (((4 * B * q ^ 2 : ℕ) : ℤ)) ≡ -((x ^ 2 : ℕ) : ℤ) [ZMOD y] := by
    apply Int.ModEq.add_right_cancel' (((x ^ 2 : ℕ) : ℤ))
    simpa [Nat.cast_add] using sum_zero
  have root_relation : ((y : ZMod B) ^ 2) = (D : ZMod B) := by
    have reduced := congrArg (fun n : ℕ => (n : ZMod B)) y_square
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using reduced
  exact canonical_root_of_second_tail_congruence_three_mod_four B_mod_four
    y_odd q_coprime_y x_coprime_y tail_mod.eq root_relation

/-- At a prime `p = 1 (mod 4)`, the fourth-power sign of `D` is the
Legendre symbol of any square root `x` of `D`. -/
theorem quartic_power_eq_legendre_root
    {p D x : ℕ} [Fact p.Prime]
    (p_mod_four : p % 4 = 1)
    (root_relation : ((x : ZMod p) ^ 2) = (D : ZMod p)) :
    (D : ZMod p) ^ ((p - 1) / 4) = (legendreSym p (x : ℤ) : ZMod p) := by
  have exponent_identity : p / 2 = 2 * ((p - 1) / 4) := by
    omega
  have criterion := legendreSym.eq_pow p (x : ℤ)
  calc
    (D : ZMod p) ^ ((p - 1) / 4) = ((x : ZMod p) ^ 2) ^ ((p - 1) / 4) := by
      rw [root_relation]
    _ = (x : ZMod p) ^ (2 * ((p - 1) / 4)) := by rw [pow_mul]
    _ = (x : ZMod p) ^ (p / 2) := by rw [exponent_identity]
    _ = (legendreSym p (x : ℤ) : ZMod p) := by simpa using criterion.symm

/-- If `A` is the product of two primes and the two root characters multiply
to `-1`, the Jacobi conclusion forced by the single-tail congruence is
impossible.  `quartic_power_eq_legendre_root` turns exact fourth-power
computations into the two character signs used here. -/
theorem no_two_factor_root_of_negative_legendre_product
    {A p r q x y : ℕ} [Fact p.Prime] [Fact r.Prime]
    (A_mod_four : A % 4 = 1)
    (A_factorization : A = p * r)
    (x_odd : Odd x)
    (q_coprime_x : Nat.Coprime q x)
    (y_coprime_x : Nat.Coprime y x)
    (tail_congruence :
      (((4 * A * q ^ 2 : ℕ) : ℤ) % x) = (((y ^ 2 : ℕ) : ℤ) % x))
    (negative_product :
      legendreSym p (x : ℤ) * legendreSym r (x : ℤ) = -1) : False := by
  have root_jacobi : jacobiSym (x : ℤ) A = 1 :=
    jacobi_root_one_of_tail_congruence A_mod_four x_odd q_coprime_x
      y_coprime_x tail_congruence
  have p_ne_zero : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have r_ne_zero : r ≠ 0 := (Fact.out : r.Prime).ne_zero
  have split_jacobi :
      jacobiSym (x : ℤ) (p * r) =
        legendreSym p (x : ℤ) * legendreSym r (x : ℤ) := by
    rw [jacobiSym.mul_right' (x : ℤ) p_ne_zero r_ne_zero]
    rw [← jacobiSym.legendreSym.to_jacobiSym,
      ← jacobiSym.legendreSym.to_jacobiSym]
  rw [A_factorization, split_jacobi, negative_product] at root_jacobi
  omega

/-- The archimedean half of the root-return obstruction. If `D = m b`,
`x = b + b'`, and the complementary-base derivative mass satisfies
`D b' ≤ N b`, then the tail-side base product obeys `m x ≤ D + N`.

This division-free statement is used by the finite certificate: for a known
positive root `x`, only divisors `m ∣ D` with
`m ≤ floor ((D + N) / x)` can occur. -/
theorem tail_base_mul_root_le
    {D N m b bPrime x : ℕ}
    (b_pos : 0 < b)
    (D_factorization : D = m * b)
    (root_return : x = b + bPrime)
    (derivative_mass_bound : D * bPrime ≤ N * b) :
    m * x ≤ D + N := by
  have reduced_times_b : (m * bPrime) * b ≤ N * b := by
    rw [D_factorization] at derivative_mass_bound
    simpa [mul_assoc, mul_left_comm, mul_comm] using derivative_mass_bound
  have reduced : m * bPrime ≤ N :=
    Nat.le_of_mul_le_mul_right reduced_times_b b_pos
  calc
    m * x = m * b + m * bPrime := by rw [root_return, Nat.mul_add]
    _ ≤ m * b + N := Nat.add_le_add_left reduced (m * b)
    _ = D + N := by rw [D_factorization]

/-- The return root lies in the least-residue interval for the coefficient
`A=N+2D`. This is the finiteness bridge used by the prime-`A` certificate. -/
theorem tail_root_lt_coefficient
    {A D N m b bPrime x : ℕ}
    (m_pos : 0 < m)
    (b_pos : 0 < b)
    (coefficient_relation : A = N + 2 * D)
    (D_factorization : D = m * b)
    (root_return : x = b + bPrime)
    (derivative_mass_bound : D * bPrime ≤ N * b) :
    x < A := by
  have bounded := tail_base_mul_root_le b_pos D_factorization root_return
    derivative_mass_bound
  have x_le : x ≤ D + N := by
    have x_le_mul : x ≤ m * x := by
      simpa [one_mul] using Nat.mul_le_mul_right x (Nat.succ_le_iff.mpr m_pos)
    exact x_le_mul.trans bounded
  have D_pos : 0 < D := by
    rw [D_factorization]
    exact Nat.mul_pos m_pos b_pos
  omega

/-- Over a prime modulus, one known square root accounts for both roots of a
nonzero quadratic congruence: every other root is it or its negative. -/
theorem zmod_square_root_pair
    {A D x r : ℕ} [Fact A.Prime]
    (x_root : ((x : ZMod A) ^ 2) = (D : ZMod A))
    (r_root : ((r : ZMod A) ^ 2) = (D : ZMod A)) :
    (x : ZMod A) = (r : ZMod A) ∨ (x : ZMod A) = -(r : ZMod A) := by
  have factorization :
      ((x : ZMod A) - (r : ZMod A)) *
          ((x : ZMod A) + (r : ZMod A)) = 0 := by
    calc
      ((x : ZMod A) - (r : ZMod A)) *
          ((x : ZMod A) + (r : ZMod A)) =
          (x : ZMod A) ^ 2 - (r : ZMod A) ^ 2 := by ring
      _ = 0 := by rw [x_root, r_root, sub_self]
  rcases mul_eq_zero.mp factorization with difference_zero | sum_zero
  · exact Or.inl (sub_eq_zero.mp difference_zero)
  · exact Or.inr (eq_neg_of_add_eq_zero_left sum_zero)

/-- Difference-root analogue of `tail_base_mul_root_le`. If `y=|b-b'|`,
the base mass is at least two, and `D=mb`, then `m y ≤ N-D`, written without
natural subtraction as `m y + D ≤ N`. This is the archimedean bound used by
the prime-`B` return certificate. -/
theorem tail_base_mul_difference_root_add_le
    {D N m b bPrime y : ℕ}
    (b_pos : 0 < b)
    (base_mass : 2 * D ≤ N)
    (D_factorization : D = m * b)
    (difference_return : bPrime = b + y ∨ b = bPrime + y)
    (derivative_mass_bound : D * bPrime ≤ N * b) :
    m * y + D ≤ N := by
  have reduced_times_b : (m * bPrime) * b ≤ N * b := by
    rw [D_factorization] at derivative_mass_bound
    simpa [mul_assoc, mul_left_comm, mul_comm] using derivative_mass_bound
  have reduced : m * bPrime ≤ N :=
    Nat.le_of_mul_le_mul_right reduced_times_b b_pos
  rcases difference_return with grows | shrinks
  · calc
      m * y + D = m * (b + y) := by
        rw [D_factorization, mul_add, add_comm]
      _ = m * bPrime := by rw [grows]
      _ ≤ N := reduced
  · have difference_identity : m * y + m * bPrime = D := by
      rw [D_factorization, shrinks, mul_add, add_comm]
    have difference_le : m * y ≤ D := by omega
    omega

/-- Eliminating the tail prime from the two derivative-cycle equations gives
the exact partition-return equation tested by the finite certificates. -/
theorem tail_partition_return_equation
    {D m b mPrime bPrime q : ℕ}
    (D_factorization : D = m * b)
    (outgoing_cycle : b = m + q * mPrime)
    (return_cycle : bPrime = q * m) :
    mPrime * bPrime + m ^ 2 = D := by
  rw [D_factorization, outgoing_cycle, return_cycle]
  ring

/-- Eliminating the complement derivative and the tail prime leaves a
necessary equation involving only the tail-side base divisor `m`, its
arithmetic derivative `mPrime`, and the fixed base data `D,N`. -/
theorem tail_single_subset_equation
    {D N m b mPrime bPrime q : ℕ}
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (outgoing_cycle : b = m + q * mPrime)
    (return_cycle : bPrime = q * m) :
    m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2) := by
  rw [D_factorization, base_derivative, outgoing_cycle, return_cycle]
  ring

/-- The same elimination has a quotient form: the tail prime is the exact
quotient of `N - m*mPrime` by the positive quadratic form
`m^2 + mPrime^2`.  Unlike the quartic equation, this form keeps the tail
visible and exposes divisibility, primality, and support-ordering tests. -/
theorem tail_quotient_identity
    {N m b mPrime bPrime q : ℕ}
    (base_derivative : N = mPrime * b + m * bPrime)
    (outgoing_cycle : b = m + q * mPrime)
    (return_cycle : bPrime = q * m) :
    N = m * mPrime + q * (m ^ 2 + mPrime ^ 2) := by
  rw [base_derivative, outgoing_cycle, return_cycle]
  ring

/-- The quotient identity transfers the Jacobi numerator from the fixed base
derivative `N` to the subset coordinate `m*mPrime` modulo its quadratic
denominator.  The later parity lemmas may therefore simplify the latter
symbol without retaining the unknown tail quotient. -/
theorem jacobi_numerator_eq_product_of_tail_quotient
    {N m mPrime q : ℕ}
    (quotient_identity :
      N = m * mPrime + q * (m ^ 2 + mPrime ^ 2)) :
    jacobiSym (N : ℤ) (m ^ 2 + mPrime ^ 2) =
      jacobiSym (((m * mPrime : ℕ) : ℤ)) (m ^ 2 + mPrime ^ 2) := by
  apply jacobiSym.mod_left'
  rw [quotient_identity]
  push_cast
  simp [Int.add_emod, Int.mul_emod]

/-- The one-subset equation is not merely necessary for the integer return:
with the product and derivative identities for the fixed base, it recovers
the exact partition-return equation. Positivity of `m` is the only condition
needed to cancel the common `m^2` factor. -/
theorem tail_single_subset_equation_implies_partition_return
    {D N m b mPrime bPrime : ℕ}
    (m_pos : 0 < m)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (single_subset :
      m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2)) :
    mPrime * bPrime + m ^ 2 = D := by
  have scaled :
      m ^ 2 * (mPrime * bPrime + m ^ 2) = m ^ 2 * D := by
    rw [D_factorization] at single_subset ⊢
    rw [base_derivative] at single_subset
    ring_nf at single_subset ⊢
    have arranged :
        m * mPrime ^ 2 * b +
            (m ^ 2 * mPrime * bPrime + m ^ 4) =
          m * mPrime ^ 2 * b + m ^ 3 * b := by
      simpa [add_assoc] using single_subset
    exact Nat.add_left_cancel arranged
  exact Nat.eq_of_mul_eq_mul_left (pow_pos m_pos 2) scaled

/-- If the subset product is coprime to its derivative (as it is for a
squarefree product), the one-subset equation reconstructs an integer tail
`q` and both derivative-cycle return identities. Tail positivity, primality,
and support ordering remain separate obligations. -/
theorem tail_single_subset_equation_recovers_integer_tail
    {D N m b mPrime bPrime : ℕ}
    (m_pos : 0 < m)
    (m_coprime_derivative : Nat.Coprime m mPrime)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (single_subset :
      m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2)) :
    ∃ q : ℕ, bPrime = m * q ∧ b = m + q * mPrime := by
  have return_equation : mPrime * bPrime + m ^ 2 = D :=
    tail_single_subset_equation_implies_partition_return m_pos
      D_factorization base_derivative single_subset
  have sum_divisible : m ∣ mPrime * bPrime + m ^ 2 := by
    rw [return_equation, D_factorization]
    exact Nat.dvd_mul_right m b
  have square_divisible : m ∣ m ^ 2 := by
    exact dvd_pow_self m (by omega)
  have product_divisible : m ∣ mPrime * bPrime :=
    (Nat.dvd_add_iff_left square_divisible).mpr sum_divisible
  have tail_divisible : m ∣ bPrime :=
    m_coprime_derivative.dvd_of_dvd_mul_left product_divisible
  obtain ⟨q, bPrime_factorization⟩ := tail_divisible
  refine ⟨q, bPrime_factorization, ?_⟩
  have scaled : m * (m + q * mPrime) = m * b := by
    calc
      m * (m + q * mPrime) = mPrime * bPrime + m ^ 2 := by
        rw [bPrime_factorization]
        ring
      _ = D := return_equation
      _ = m * b := D_factorization
  exact (Nat.eq_of_mul_eq_mul_left m_pos scaled).symm

/-- Every selected base factor divides the complementary arithmetic
derivative.  The prefix-conditioned congruence certificate uses this
consequence before the full subset has been enumerated. -/
theorem selected_factor_dvd_complement_derivative
    {D N m b mPrime bPrime r : ℕ}
    (m_pos : 0 < m)
    (m_coprime_derivative : Nat.Coprime m mPrime)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (single_subset :
      m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2))
    (r_dvd_m : r ∣ m) :
    r ∣ bPrime := by
  obtain ⟨q, bPrime_factorization, _outgoing_cycle⟩ :=
    tail_single_subset_equation_recovers_integer_tail m_pos
      m_coprime_derivative D_factorization base_derivative single_subset
  obtain ⟨c, m_factorization⟩ := r_dvd_m
  refine ⟨c * q, ?_⟩
  rw [bPrime_factorization, m_factorization]
  ring

/-- Complement-side modular consequence of the one-subset equation. If a
support prime `r` divides `D` but not the selected factor `m`, and `N` reduces
to the complementary cofactor `c = D/r` modulo `r`, then the selected product
and derivative obey `m^3 + c*m' = 0 (mod r)`.  Dividing once more by `m`
gives the product-square/reciprocal-mass congruence used by the experimental
prefix certificate. -/
theorem complement_factor_cubic_congruence
    {D N m mPrime r c : ℕ} [Fact r.Prime]
    (single_subset :
      m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2))
    (D_zero : (D : ZMod r) = 0)
    (N_cofactor : (N : ZMod r) = (c : ZMod r))
    (m_nonzero : (m : ZMod r) ≠ 0) :
    (m : ZMod r) ^ 3 + (c : ZMod r) * (mPrime : ZMod r) = 0 := by
  have reduced := congrArg (fun n : ℕ => (n : ZMod r)) single_subset
  have factored :
      (m : ZMod r) *
          ((m : ZMod r) ^ 3 + (c : ZMod r) * (mPrime : ZMod r)) = 0 := by
    calc
      (m : ZMod r) *
            ((m : ZMod r) ^ 3 + (c : ZMod r) * (mPrime : ZMod r)) =
          (m : ZMod r) ^ 4 +
            (N : ZMod r) * (m : ZMod r) * (mPrime : ZMod r) := by
              rw [N_cofactor]
              ring
      _ = (D : ZMod r) *
            ((m : ZMod r) ^ 2 + (mPrime : ZMod r) ^ 2) := by
              simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using reduced
      _ = 0 := by rw [D_zero, zero_mul]
  exact (mul_eq_zero.mp factored).resolve_left m_nonzero

/-- The coarse bounds available in the level-60 search put the partition
return sum strictly between zero and `2D`.  The identity
`N^2 - 4D*m'*b' = (m'*b-m*b')^2` controls the derivative product; the weak
mass bound `N/D < 5/2` and `3m^2 < D` already suffice. -/
theorem partition_return_sum_lt_two_mul
    {D N m b mPrime bPrime : ℚ}
    (D_pos : 0 < D)
    (N_nonneg : 0 ≤ N)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (product_pressure : 3 * m ^ 2 < D)
    (mass_bound : 2 * N < 5 * D) :
    m ^ 2 + mPrime * bPrime < 2 * D := by
  have square_nonneg : 0 ≤ (mPrime * b - m * bPrime) ^ 2 := sq_nonneg _
  have discriminant_identity :
      N ^ 2 - 4 * D * mPrime * bPrime =
        (mPrime * b - m * bPrime) ^ 2 := by
    rw [D_factorization, base_derivative]
    ring
  have derivative_product_bound : 4 * D * mPrime * bPrime ≤ N ^ 2 := by
    nlinarith
  have positive_conjugate : 0 < 5 * D + 2 * N := by
    nlinarith
  have mass_square_bound : 4 * N ^ 2 < 25 * D ^ 2 := by
    have product_pos := mul_pos (sub_pos.mpr mass_bound) positive_conjugate
    nlinarith
  nlinarith

/-- A very weak form of the usual tail-cardinality pressure supplies the
`3m^2<D` hypothesis used by the short interval certificate.  In the active
`k=13` search the available pressure is much stronger than `2m<q*m'`. -/
theorem three_mul_square_lt_of_tail_pressure
    {D m b q mPrime : ℕ}
    (m_pos : 0 < m)
    (D_factorization : D = m * b)
    (outgoing_cycle : b = m + q * mPrime)
    (tail_pressure : 2 * m < q * mPrime) :
    3 * m ^ 2 < D := by
  have b_lower : 3 * m < b := by
    rw [outgoing_cycle]
    omega
  rw [D_factorization]
  have scaled := Nat.mul_lt_mul_of_pos_left b_lower m_pos
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using scaled

/-- Every unit modulo three has square one. -/
theorem square_mod_three_eq_one_of_not_dvd
    {m : ℕ}
    (three_not_dvd : ¬3 ∣ m) :
    m ^ 2 % 3 = 1 := by
  have remainder_ne : m % 3 ≠ 0 := by
    intro remainder_zero
    exact three_not_dvd (Nat.dvd_of_mod_eq_zero remainder_zero)
  have remainder_lt : m % 3 < 3 := Nat.mod_lt _ (by omega)
  have remainder_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases remainder_cases with remainder_one | remainder_two
  · simp [Nat.pow_mod, remainder_one]
  · simp [Nat.pow_mod, remainder_two]

/-- When three is on the omitted side of a squarefree support split, the
quadratic product term in its local return congruence is constant.  The
remaining condition is therefore linear in the selected reciprocal mass. -/
theorem omitted_three_return_is_linear
    {m cofactor mass : ℕ}
    (three_not_dvd : ¬3 ∣ m) :
    (m ^ 2 + cofactor * mass) % 3 =
      (1 + cofactor * mass) % 3 := by
  rw [Nat.add_mod, square_mod_three_eq_one_of_not_dvd three_not_dvd]
  omega

/-- A positive multiple of `D` strictly below `2D` is exactly `D`.  Terminal
all-support congruence certificates use this elementary interval bridge after
showing that every support prime divides the partition-return sum. -/
theorem eq_of_dvd_of_pos_of_lt_two_mul
    {D x : ℕ}
    (D_pos : 0 < D)
    (x_pos : 0 < x)
    (D_dvd_x : D ∣ x)
    (x_lt_two : x < 2 * D) :
    x = D := by
  obtain ⟨c, rfl⟩ := D_dvd_x
  have c_pos : 0 < c := by
    by_contra c_not_pos
    have c_zero : c = 0 := Nat.eq_zero_of_not_pos c_not_pos
    simp [c_zero] at x_pos
  have c_lt_two : c < 2 := by
    apply (Nat.mul_lt_mul_left D_pos).mp
    simpa [mul_comm] using x_lt_two
  have c_one : c = 1 := by omega
  simp [c_one]

/-- Divisibility by every distinct prime in a finite support combines to
divisibility by their product.  This is the local-to-global CRT step used by
the all-support return certificate. -/
theorem prime_support_product_dvd_of_local
    {support : Finset ℕ} {x : ℕ}
    (all_prime : ∀ r ∈ support, Nat.Prime r)
    (local_divisibility : ∀ r ∈ support, r ∣ x) :
    support.prod id ∣ x := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | @insert a support a_not_mem induction_hypothesis =>
      rw [Finset.prod_insert a_not_mem]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.coprime_prod_right_iff.mpr
        intro r r_mem
        exact (Nat.coprime_primes
          (all_prime a (by simp))
          (all_prime r (by simp [r_mem]))).mpr
            (ne_of_mem_of_not_mem r_mem a_not_mem).symm
      · exact local_divisibility a (by simp)
      · exact induction_hypothesis
          (fun r r_mem => all_prime r (by simp [r_mem]))
          (fun r r_mem => local_divisibility r (by simp [r_mem]))

/-- If the product of all support primes divides the positive partition sum,
the preceding interval estimate forces the exact return equation. -/
theorem partition_return_of_support_divisibility
    {D m mPrime bPrime : ℕ}
    (D_pos : 0 < D)
    (m_pos : 0 < m)
    (support_divisibility : D ∣ mPrime * bPrime + m ^ 2)
    (sum_lt_two : mPrime * bPrime + m ^ 2 < 2 * D) :
    mPrime * bPrime + m ^ 2 = D := by
  apply eq_of_dvd_of_pos_of_lt_two_mul D_pos
  · positivity
  · exact support_divisibility
  · exact sum_lt_two

/-- End-to-end local-congruence form of the terminal return certificate.  If
every prime in the squarefree support divides the positive return sum, and
the coarse analytic bounds put that sum below `2D`, then it equals `D`.
The individual local divisibilities may be supplied by selected-side or
complement-side congruence tests. -/
theorem partition_return_of_all_support_congruences
    {support : Finset ℕ} {D m mPrime bPrime : ℕ}
    (all_prime : ∀ r ∈ support, Nat.Prime r)
    (D_factorization : D = support.prod id)
    (D_pos : 0 < D)
    (m_pos : 0 < m)
    (local_divisibility :
      ∀ r ∈ support, r ∣ mPrime * bPrime + m ^ 2)
    (sum_lt_two : mPrime * bPrime + m ^ 2 < 2 * D) :
    mPrime * bPrime + m ^ 2 = D := by
  apply partition_return_of_support_divisibility D_pos m_pos
  · rw [D_factorization]
    exact prime_support_product_dvd_of_local all_prime local_divisibility
  · exact sum_lt_two

/-- Consequently the one-subset equation reconstructs the exact quotient
identity as well as the two return identities.  This is the form used by the
factorization-free exact search. -/
theorem tail_single_subset_equation_recovers_tail_quotient
    {D N m b mPrime bPrime : ℕ}
    (m_pos : 0 < m)
    (m_coprime_derivative : Nat.Coprime m mPrime)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (single_subset :
      m ^ 4 + N * m * mPrime = D * (m ^ 2 + mPrime ^ 2)) :
    ∃ q : ℕ,
      bPrime = m * q ∧
      b = m + q * mPrime ∧
      N = m * mPrime + q * (m ^ 2 + mPrime ^ 2) := by
  obtain ⟨q, bPrime_factorization, outgoing_cycle⟩ :=
    tail_single_subset_equation_recovers_integer_tail m_pos
      m_coprime_derivative D_factorization base_derivative single_subset
  refine ⟨q, bPrime_factorization, outgoing_cycle, ?_⟩
  rw [base_derivative, outgoing_cycle, bPrime_factorization]
  ring

/-- Abstract bridge for the level-60 cardinality certificate.  If at least
33 tail-side support primes make `q*mPrime` exceed `33*m`, a certified lower
bound `M` for the subset product and upper bound `Dmax` for the full base
product are incompatible as soon as `Dmax < 34*M^2`. -/
theorem no_tail_return_of_cardinality_pressure
    {D m b q mPrime M Dmax : ℕ}
    (m_pos : 0 < m)
    (D_factorization : D = m * b)
    (outgoing_cycle : b = m + q * mPrime)
    (thirty_three_pressure : 33 * m < q * mPrime)
    (subset_product_lower : M ≤ m)
    (base_product_upper : D ≤ Dmax)
    (numeric_gap : Dmax < 34 * M ^ 2) : False := by
  have b_lower : 34 * m < b := by
    rw [outgoing_cycle]
    omega
  have product_lower : 34 * m ^ 2 < D := by
    rw [D_factorization]
    have scaled := Nat.mul_lt_mul_of_pos_left b_lower m_pos
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using scaled
  have square_lower : 34 * M ^ 2 ≤ 34 * m ^ 2 := by
    exact Nat.mul_le_mul_left 34 (by
      simpa [pow_two] using Nat.mul_self_le_mul_self subset_product_lower)
  omega

/-- Exact extrema emitted independently by the Python and Go Pareto
certificate checkers. -/
def level60BaseProductUpper : ℕ :=
  249211845335253536162549357936426973083311729133247949698668054382266962280491642528532382154487011724828123952090

def lowMassCard33ProductLower : ℕ :=
  2574255103255491807647299838026762532981254198747668188105

def unrestrictedCard35ProductLower : ℕ :=
  1492182350939279320058875736615841068547583863326864530410

/-- Lean checks the two final large-integer comparisons used by the
cardinality-pressure bridge.  The extremality of the constants is certified
by the independent finite enumerators. -/
theorem level60_cardinality_numeric_gaps :
    level60BaseProductUpper < 34 * lowMassCard33ProductLower ^ 2 ∧
    level60BaseProductUpper < 34 * unrestrictedCard35ProductLower ^ 2 := by
  norm_num [level60BaseProductUpper, lowMassCard33ProductLower,
    unrestrictedCard35ProductLower]

/-- Clearing the fixed support denominator in the one-subset target
`1-(N/D)s+s^2`, with `s=u/D`, gives the integer polynomial used by the direct
prefix certificates. -/
theorem common_denominator_target_identity
    {D N u : ℚ} (D_ne_zero : D ≠ 0) :
    4 * D ^ 2 * (1 - (N / D) * (u / D) + (u / D) ^ 2) =
      4 * D ^ 2 - 4 * N * u + 4 * u ^ 2 := by
  field_simp [D_ne_zero]

/-- The same denominator clearing turns the tail-order function into the
integer concave quadratic checked at prefix endpoints and its vertex. -/
theorem common_denominator_tail_order_identity
    {D N u L : ℚ} (D_ne_zero : D ≠ 0) :
    4 * D ^ 2 *
        (N / D - u / D - L * (1 - (N / D) * (u / D) + (u / D) ^ 2)) =
      4 * D * (N - u) - L * (4 * D ^ 2 - 4 * N * u + 4 * u ^ 2) := by
  field_simp [D_ne_zero]

/-- Polynomial form of the tail-order constraint used by the exact
high-mass search.  After substituting both quotient identities, the apparent
quadratic mass expression is exactly `(q-L)*m^4`; its sign therefore records
whether the tail exceeds the base bound `L`. -/
theorem tail_order_polynomial_identity
    {D N m mPrime q L : ℤ}
    (product_identity : D = m ^ 2 + q * m * mPrime)
    (quotient_identity :
      N = m * mPrime + q * (m ^ 2 + mPrime ^ 2)) :
    -L * D * mPrime ^ 2 + (L * N - D) * mPrime * m +
        (N - L * D) * m ^ 2 =
      (q - L) * m ^ 4 := by
  rw [product_identity, quotient_identity]
  ring

/-- Any certified lower bound `ell ≤ q` for the recovered tail makes the
tail-order polynomial nonnegative. The least prime strictly above the base
support maximum is one such bound when `q` is the required larger prime. -/
theorem tail_order_polynomial_nonnegative_of_lower_bound
    {D N m mPrime q ell : ℤ}
    (product_identity : D = m ^ 2 + q * m * mPrime)
    (quotient_identity :
      N = m * mPrime + q * (m ^ 2 + mPrime ^ 2))
    (tail_lower : ell ≤ q) :
    0 ≤ -ell * D * mPrime ^ 2 + (ell * N - D) * mPrime * m +
        (N - ell * D) * m ^ 2 := by
  rw [tail_order_polynomial_identity product_identity quotient_identity]
  exact mul_nonneg (sub_nonneg.mpr tail_lower) (by positivity)

/-- If `ell` is certified to be no larger than every prime strictly above
`L`, then a prime tail `q > L` satisfies the lower-bound hypothesis of the
tail-order polynomial.  This isolates the exact finite certificate supplied
by the checker's deterministic next-prime computation. -/
theorem tail_order_polynomial_nonnegative_of_least_prime_above
    {D N m mPrime : ℤ} {L ell q : ℕ}
    (product_identity : D = m ^ 2 + (q : ℤ) * m * mPrime)
    (quotient_identity :
      N = m * mPrime + (q : ℤ) * (m ^ 2 + mPrime ^ 2))
    (ell_le_every_prime_above :
      ∀ p : ℕ, p.Prime → L < p → ell ≤ p)
    (q_prime : q.Prime)
    (tail_above_support : L < q) :
    0 ≤ -(ell : ℤ) * D * mPrime ^ 2 + ((ell : ℤ) * N - D) * mPrime * m +
        (N - (ell : ℤ) * D) * m ^ 2 := by
  apply tail_order_polynomial_nonnegative_of_lower_bound
      product_identity quotient_identity
  exact_mod_cast ell_le_every_prime_above q q_prime tail_above_support

/-- The normalized tail-order function used by the exact box certificate is
antitone on the high-mass branch once its quadratic vertex lies below one.
The hypotheses are written without division so exact rational checkers can
instantiate the lemma directly. -/
theorem tail_order_function_antitone_on_high_mass
    {R L s t : ℚ}
    (L_pos : 0 < L)
    (vertex_below_one : L * R - 1 < 2 * L)
    (one_le_s : 1 ≤ s)
    (s_le_t : s ≤ t) :
    R - t - L * (1 - R * t + t ^ 2) ≤
      R - s - L * (1 - R * s + s ^ 2) := by
  have one_le_t : 1 ≤ t := one_le_s.trans s_le_t
  have slope_pos : 0 < 1 - L * R + L * (s + t) := by
    have excess_nonneg : 0 ≤ (s - 1) + (t - 1) := by linarith
    have scaled_excess_nonneg : 0 ≤ L * ((s - 1) + (t - 1)) :=
      mul_nonneg L_pos.le excess_nonneg
    nlinarith
  have interval_nonneg : 0 ≤ t - s := sub_nonneg.mpr s_le_t
  nlinarith [mul_nonneg interval_nonneg slope_pos.le]

/-- Subtractive form of the orientation-independent difference-root bound. -/
theorem tail_base_mul_difference_root_le
    {D N m b bPrime y : ℕ}
    (b_pos : 0 < b)
    (base_mass : 2 * D ≤ N)
    (D_factorization : D = m * b)
    (difference_return : bPrime = b + y ∨ b = bPrime + y)
    (derivative_mass_bound : D * bPrime ≤ N * b) :
    m * y ≤ N - D := by
  exact Nat.le_sub_of_add_le (tail_base_mul_difference_root_add_le b_pos
    base_mass D_factorization difference_return derivative_mass_bound)

/-- If `r` is a positive lower bound for the actual difference root `y`, then
the tail-side base divisor lies in the finite region `m*r ≤ N-D`.  For prime
`B`, the least positive member of the pair of roots of `D mod B` supplies
exactly such an `r`. -/
theorem tail_base_mul_least_difference_root_le
    {D N m b bPrime y r : ℕ}
    (b_pos : 0 < b)
    (base_mass : 2 * D ≤ N)
    (D_factorization : D = m * b)
    (difference_return : bPrime = b + y ∨ b = bPrime + y)
    (derivative_mass_bound : D * bPrime ≤ N * b)
    (root_lower : r ≤ y) :
    m * r ≤ N - D := by
  exact (Nat.mul_le_mul_left m root_lower).trans
    (tail_base_mul_difference_root_le b_pos base_mass D_factorization
      difference_return derivative_mass_bound)

/-- A square equation modulo a coefficient remains a square-root relation
modulo every divisor of that coefficient. This is the local bridge allowing a
single proven prime factor of `A` or `B` to drive a return certificate without
factoring the complementary cofactor. -/
theorem square_root_mod_coefficient_factor
    {C D q x p : ℕ}
    (factor : p ∣ C)
    (square_equation : x ^ 2 = C * q + D) :
    ((x : ZMod p) ^ 2) = (D : ZMod p) := by
  obtain ⟨k, rfl⟩ := factor
  have reduced := congrArg (fun n : ℕ ↦ (n : ZMod p)) square_equation
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using reduced

/-- At a support prime placed with the tail, the first cycle equation fixes
the tail residue. Written without division, the tail times the square of the
selected cofactor equals the corresponding support cofactor. -/
theorem selected_tail_product_residue
    {r m0 b mPrime q : ℕ}
    (cycle_equation : b = r * m0 + q * mPrime)
    (derivative_residue : (mPrime : ZMod r) = (m0 : ZMod r)) :
    (q : ZMod r) * (m0 : ZMod r) ^ 2 =
      (m0 : ZMod r) * (b : ZMod r) := by
  have reduced := congrArg (fun n : ℕ ↦ (n : ZMod r)) cycle_equation
  simp [Nat.cast_add, Nat.cast_mul] at reduced
  rw [derivative_residue] at reduced
  rw [reduced]
  ring

/-- At a support prime placed on the complementary side, the second cycle
equation gives the same square-weighted tail residue formula. -/
theorem omitted_tail_product_residue
    {r m b0 bPrime q : ℕ}
    (cycle_equation : bPrime = q * m)
    (derivative_residue : (bPrime : ZMod r) = (b0 : ZMod r)) :
    (q : ZMod r) * (m : ZMod r) ^ 2 =
      (m : ZMod r) * (b0 : ZMod r) := by
  have reduced0 := congrArg (fun n : ℕ ↦ (n : ZMod r)) cycle_equation
  have reduced : (bPrime : ZMod r) = (q : ZMod r) * (m : ZMod r) := by
    simpa only [Nat.cast_mul] using reduced0
  rw [derivative_residue] at reduced
  rw [reduced]
  ring

/-- The single-tail equation puts the tail strictly below the complementary
support product as soon as both factors are positive. -/
theorem tail_lt_complement_of_cycle_equation
    {b m mPrime q : ℕ}
    (m_pos : 0 < m)
    (mPrime_pos : 0 < mPrime)
    (cycle_equation : b = m + q * mPrime) :
    q < b := by
  rw [cycle_equation]
  nlinarith

/-- Once CRT gives one residue class modulo D, the representative below D is
unique. This is the archimedean endpoint of the tail-CRT floor. -/
theorem eq_of_mod_eq_of_lt
    {D q c : ℕ}
    (q_lt : q < D)
    (c_lt : c < D)
    (same_residue : q % D = c % D) :
    q = c := by
  simpa [Nat.mod_eq_of_lt q_lt, Nat.mod_eq_of_lt c_lt] using same_residue

end Erdos307SingleTail
