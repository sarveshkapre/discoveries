import SingleTailQuartic

/-!
# Jacobi laws for the single-tail quotient denominator

This file formalizes the reciprocity simplifications exposed by

`N = m * mPrime + q * (m^2 + mPrime^2)`.

The even case uses the squarefree decomposition `m = 2*v`.  The odd case
uses the odd half-denominator `e = (m^2 + mPrime^2)/2`.
-/

open NumberTheorySymbols

namespace Erdos307SingleTail

/-- If the selected squarefree product is `2*v`, with `v` and `u` odd and
coprime, then the Jacobi symbol of `(2*v)*u` modulo its sum-of-squares
denominator is exactly the supplementary symbol of `2`.

The explicit `d % 4 = 1` hypothesis is the parity fact supplied by
`d = (2*v)^2 + u^2`; keeping it explicit makes the reciprocity core reusable.
-/
theorem jacobi_product_eq_two_of_even_squarefree
    {v u d : ℕ}
    (v_odd : Odd v)
    (u_odd : Odd u)
    (v_coprime_u : Nat.Coprime v u)
    (denominator : d = (2 * v) ^ 2 + u ^ 2)
    (d_mod_four : d % 4 = 1) :
    jacobiSym ((((2 * v) * u : ℕ) : ℤ)) d = jacobiSym 2 d := by
  have d_odd : Odd d :=
    Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one d_mod_four)
  have two_v_coprime_u : Nat.Coprime (2 * v) u := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨u_odd.coprime_two_left, v_coprime_u⟩
  have v_gcd : Int.gcd (u : ℤ) v = 1 := by
    simpa [Int.gcd_natCast_natCast] using v_coprime_u.symm
  have two_v_gcd : Int.gcd ((2 * v : ℕ) : ℤ) u = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact two_v_coprime_u
  have v_symbol : jacobiSym (v : ℤ) d = 1 := by
    calc
      jacobiSym (v : ℤ) d = jacobiSym (d : ℤ) v :=
        (jacobiSym.quadratic_reciprocity_one_mod_four d_mod_four v_odd).symm
      _ = jacobiSym (((u ^ 2 : ℕ) : ℤ)) v := by
        apply jacobiSym.mod_left'
        have congruence :
            ((d : ℤ) ≡ ((u ^ 2 : ℕ) : ℤ) [ZMOD v]) := by
          rw [Int.modEq_iff_dvd]
          use -(4 * (v : ℤ))
          rw [denominator]
          push_cast
          ring
        exact congruence.eq
      _ = 1 := jacobiSym.sq_one' v_gcd
  have u_symbol : jacobiSym (u : ℤ) d = 1 := by
    calc
      jacobiSym (u : ℤ) d = jacobiSym (d : ℤ) u :=
        jacobiSym.quadratic_reciprocity_one_mod_four' u_odd d_mod_four
      _ = jacobiSym (((2 * v : ℕ) : ℤ) ^ 2) u := by
        apply jacobiSym.mod_left'
        have congruence :
            ((d : ℤ) ≡ (((2 * v : ℕ) : ℤ) ^ 2) [ZMOD u]) := by
          rw [Int.modEq_iff_dvd]
          use -(u : ℤ)
          rw [denominator]
          push_cast
          ring
        exact congruence.eq
      _ = 1 := jacobiSym.sq_one' two_v_gcd
  calc
    jacobiSym ((((2 * v) * u : ℕ) : ℤ)) d =
        jacobiSym (((2 * v : ℕ) : ℤ)) d * jacobiSym (u : ℤ) d := by
          rw [Nat.cast_mul, jacobiSym.mul_left]
    _ = (jacobiSym 2 d * jacobiSym (v : ℤ) d) *
        jacobiSym (u : ℤ) d := by
          rw [Nat.cast_mul, jacobiSym.mul_left]
          norm_num
    _ = jacobiSym 2 d := by rw [v_symbol, u_symbol, mul_one, mul_one]

/-- End-to-end even-squarefree law: the quotient identity transfers the fixed
base derivative `N` to the product coordinate, and reciprocity removes that
coordinate entirely. -/
theorem jacobi_numerator_eq_two_of_even_squarefree_quotient
    {N q v u d : ℕ}
    (v_odd : Odd v)
    (u_odd : Odd u)
    (v_coprime_u : Nat.Coprime v u)
    (denominator : d = (2 * v) ^ 2 + u ^ 2)
    (d_mod_four : d % 4 = 1)
    (quotient_identity : N = (2 * v) * u + q * d) :
    jacobiSym (N : ℤ) d = jacobiSym 2 d := by
  calc
    jacobiSym (N : ℤ) d =
        jacobiSym ((((2 * v) * u : ℕ) : ℤ)) d := by
      apply jacobiSym.mod_left'
      have congruence :
          ((N : ℤ) ≡ (((2 * v) * u : ℕ) : ℤ) [ZMOD d]) := by
        rw [Int.modEq_iff_dvd]
        use -(q : ℤ)
        rw [quotient_identity]
        push_cast
        ring
      exact congruence.eq
    _ = jacobiSym 2 d :=
      jacobi_product_eq_two_of_even_squarefree v_odd u_odd
        v_coprime_u denominator d_mod_four

/-- For coprime odd `m,u`, if `2*e=m^2+u^2` and `e=1 (mod 4)`, then the
Jacobi symbol of `m*u` modulo `e` is the product of the two supplementary
symbols of `2`.
-/
theorem jacobi_product_half_denominator_of_odd_odd
    {m u e : ℕ}
    (m_odd : Odd m)
    (u_odd : Odd u)
    (m_coprime_u : Nat.Coprime m u)
    (twice_half_denominator : 2 * e = m ^ 2 + u ^ 2)
    (e_mod_four : e % 4 = 1) :
    jacobiSym (((m * u : ℕ) : ℤ)) e =
      jacobiSym 2 m * jacobiSym 2 u := by
  have two_coprime_m : Nat.Coprime 2 m := m_odd.coprime_two_left
  have two_coprime_u : Nat.Coprime 2 u := u_odd.coprime_two_left
  have u_gcd_m : Int.gcd (u : ℤ) m = 1 := by
    simpa [Int.gcd_natCast_natCast] using m_coprime_u.symm
  have m_gcd_u : Int.gcd (m : ℤ) u = 1 := by
    simpa [Int.gcd_natCast_natCast] using m_coprime_u
  have two_gcd_m : Int.gcd (2 : ℤ) m = 1 := by
    simpa only [Nat.cast_ofNat] using (Int.gcd_natCast_natCast (2 : ℕ) m).trans two_coprime_m
  have two_gcd_u : Int.gcd (2 : ℤ) u = 1 := by
    simpa only [Nat.cast_ofNat] using (Int.gcd_natCast_natCast (2 : ℕ) u).trans two_coprime_u
  have m_relation :
      jacobiSym 2 m * jacobiSym (e : ℤ) m = 1 := by
    have congruence :
        jacobiSym (((2 * e : ℕ) : ℤ)) m =
          jacobiSym (((u ^ 2 : ℕ) : ℤ)) m := by
      apply jacobiSym.mod_left'
      have modular_relation :
          ((((2 * e : ℕ) : ℤ)) ≡ ((u ^ 2 : ℕ) : ℤ) [ZMOD m]) := by
        rw [Int.modEq_iff_dvd]
        use -(m : ℤ)
        rw [twice_half_denominator]
        push_cast
        ring
      exact modular_relation.eq
    simpa [Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.sq_one' u_gcd_m] using congruence
  have u_relation :
      jacobiSym 2 u * jacobiSym (e : ℤ) u = 1 := by
    have congruence :
        jacobiSym (((2 * e : ℕ) : ℤ)) u =
          jacobiSym (((m ^ 2 : ℕ) : ℤ)) u := by
      apply jacobiSym.mod_left'
      have modular_relation :
          ((((2 * e : ℕ) : ℤ)) ≡ ((m ^ 2 : ℕ) : ℤ) [ZMOD u]) := by
        rw [Int.modEq_iff_dvd]
        use -(u : ℤ)
        rw [twice_half_denominator]
        push_cast
        ring
      exact modular_relation.eq
    simpa [Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.sq_one' m_gcd_u] using congruence
  have two_square_m : jacobiSym 2 m * jacobiSym 2 m = 1 := by
    simpa only [pow_two, jacobiSym.mul_left] using
      jacobiSym.sq_one' two_gcd_m
  have two_square_u : jacobiSym 2 u * jacobiSym 2 u = 1 := by
    simpa only [pow_two, jacobiSym.mul_left] using
      jacobiSym.sq_one' two_gcd_u
  have m_symbol : jacobiSym (m : ℤ) e = jacobiSym 2 m := by
    calc
      jacobiSym (m : ℤ) e = jacobiSym (e : ℤ) m :=
        jacobiSym.quadratic_reciprocity_one_mod_four' m_odd e_mod_four
      _ = 1 * jacobiSym (e : ℤ) m := by rw [one_mul]
      _ = (jacobiSym 2 m * jacobiSym 2 m) * jacobiSym (e : ℤ) m := by
        rw [two_square_m]
      _ = jacobiSym 2 m *
          (jacobiSym 2 m * jacobiSym (e : ℤ) m) := by ring
      _ = jacobiSym 2 m := by rw [m_relation, mul_one]
  have u_symbol : jacobiSym (u : ℤ) e = jacobiSym 2 u := by
    calc
      jacobiSym (u : ℤ) e = jacobiSym (e : ℤ) u :=
        jacobiSym.quadratic_reciprocity_one_mod_four' u_odd e_mod_four
      _ = 1 * jacobiSym (e : ℤ) u := by rw [one_mul]
      _ = (jacobiSym 2 u * jacobiSym 2 u) * jacobiSym (e : ℤ) u := by
        rw [two_square_u]
      _ = jacobiSym 2 u *
          (jacobiSym 2 u * jacobiSym (e : ℤ) u) := by ring
      _ = jacobiSym 2 u := by rw [u_relation, mul_one]
  calc
    jacobiSym (((m * u : ℕ) : ℤ)) e =
        jacobiSym (m : ℤ) e * jacobiSym (u : ℤ) e := by
          rw [Nat.cast_mul, jacobiSym.mul_left]
    _ = jacobiSym 2 m * jacobiSym 2 u := by rw [m_symbol, u_symbol]

/-- End-to-end odd-odd law for the quotient identity.  Since its full
denominator is `2*e`, reduction modulo `e` removes the unknown quotient and
the preceding reciprocity lemma determines the remaining character. -/
theorem jacobi_numerator_half_denominator_of_odd_odd_quotient
    {N q m u e : ℕ}
    (m_odd : Odd m)
    (u_odd : Odd u)
    (m_coprime_u : Nat.Coprime m u)
    (twice_half_denominator : 2 * e = m ^ 2 + u ^ 2)
    (e_mod_four : e % 4 = 1)
    (quotient_identity : N = m * u + q * (2 * e)) :
    jacobiSym (N : ℤ) e = jacobiSym 2 m * jacobiSym 2 u := by
  calc
    jacobiSym (N : ℤ) e = jacobiSym (((m * u : ℕ) : ℤ)) e := by
      apply jacobiSym.mod_left'
      have congruence :
          ((N : ℤ) ≡ ((m * u : ℕ) : ℤ) [ZMOD e]) := by
        rw [Int.modEq_iff_dvd]
        use -(2 * (q : ℤ))
        rw [quotient_identity]
        push_cast
        ring
      exact congruence.eq
    _ = jacobiSym 2 m * jacobiSym 2 u :=
      jacobi_product_half_denominator_of_odd_odd m_odd u_odd
        m_coprime_u twice_half_denominator e_mod_four

/-- The one-subset equation fixes the Jacobi character of its quadratic
denominator modulo the odd base derivative.  This form uses only coprimality;
the parity needed to evaluate a classical Jacobi symbol is supplied by the
squarefree base application.
-/
theorem jacobi_denominator_eq_base_product_of_single_subset
    {D N m u : ℕ}
    (m_coprime_N : Nat.Coprime m N)
    (D_coprime_N : Nat.Coprime D N)
    (single_subset :
      m ^ 4 + N * m * u = D * (m ^ 2 + u ^ 2)) :
    jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N = jacobiSym (D : ℤ) N := by
  have m_square_gcd : Int.gcd (((m : ℤ) ^ 2)) N = 1 := by
    simpa only [Nat.cast_pow] using (Int.gcd_natCast_natCast (m ^ 2) N).trans (m_coprime_N.pow_left 2)
  have D_gcd : Int.gcd (D : ℤ) N = 1 := by
    simpa only [Int.gcd_natCast_natCast] using D_coprime_N
  have symbol_congruence :
      jacobiSym (((m ^ 4 : ℕ) : ℤ)) N =
        jacobiSym (((D * (m ^ 2 + u ^ 2) : ℕ) : ℤ)) N := by
    apply jacobiSym.mod_left'
    have congruence :
        ((((m ^ 4 : ℕ) : ℤ)) ≡
          ((D * (m ^ 2 + u ^ 2) : ℕ) : ℤ) [ZMOD N]) := by
      rw [Int.modEq_iff_dvd]
      use ((m * u : ℕ) : ℤ)
      have cast_equation := congrArg (fun value : ℕ => (value : ℤ)) single_subset
      push_cast at cast_equation ⊢
      nlinarith
    exact congruence.eq
  have product_symbol :
      jacobiSym (D : ℤ) N *
          jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N = 1 := by
    have fourth_symbol : jacobiSym (((m ^ 4 : ℕ) : ℤ)) N = 1 := by
      simpa only [Nat.cast_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul] using
        jacobiSym.sq_one' m_square_gcd
    simpa only [Nat.cast_mul, jacobiSym.mul_left, fourth_symbol] using
      symbol_congruence.symm
  have D_square : jacobiSym (D : ℤ) N * jacobiSym (D : ℤ) N = 1 := by
    simpa only [pow_two, jacobiSym.mul_left] using jacobiSym.sq_one' D_gcd
  calc
    jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N =
        1 * jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N := by rw [one_mul]
    _ = (jacobiSym (D : ℤ) N * jacobiSym (D : ℤ) N) *
        jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N := by rw [D_square]
    _ = jacobiSym (D : ℤ) N *
        (jacobiSym (D : ℤ) N *
          jacobiSym (((m ^ 2 + u ^ 2 : ℕ) : ℤ)) N) := by ring
    _ = jacobiSym (D : ℤ) N := by rw [product_symbol, mul_one]

/-- Every divisor of the fixed derivative `N` sees the product of `D` and the
quadratic denominator as the explicit fourth power `m^4`.  Prime factors
congruent to one modulo four can therefore supply a strictly stronger local
test than the aggregate Jacobi character.
-/
theorem fourth_power_mod_derivative_factor_of_single_subset
    {D N m u ell : ℕ}
    (factor : ell ∣ N)
    (single_subset :
      m ^ 4 + N * m * u = D * (m ^ 2 + u ^ 2)) :
    (D : ZMod ell) * ((m : ZMod ell) ^ 2 + (u : ZMod ell) ^ 2) =
      (m : ZMod ell) ^ 4 := by
  obtain ⟨cofactor, rfl⟩ := factor
  have reduced := congrArg (fun value : ℕ => (value : ZMod ell)) single_subset
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_assoc] using reduced.symm

/-- After dividing the selected derivative by its product, the exact
derivative-factor law needs only the selected product and its logarithmic
derivative state.  This is stronger than testing whether the uncancelled left
side is merely some fourth power. -/
theorem derivative_factor_log_state_of_single_subset
    {D N m u ell s : ℕ}
    (factor : ell ∣ N)
    (single_subset :
      m ^ 4 + N * m * u = D * (m ^ 2 + u ^ 2))
    (m_unit : IsUnit (m : ZMod ell))
    (log_derivative : (u : ZMod ell) = (m : ZMod ell) * (s : ZMod ell)) :
    (D : ZMod ell) * (1 + (s : ZMod ell) ^ 2) =
      (m : ZMod ell) ^ 2 := by
  have factor_identity :=
    fourth_power_mod_derivative_factor_of_single_subset factor single_subset
  have multiplied :
      (m : ZMod ell) ^ 2 *
          ((D : ZMod ell) * (1 + (s : ZMod ell) ^ 2)) =
        (m : ZMod ell) ^ 2 * (m : ZMod ell) ^ 2 := by
    calc
      (m : ZMod ell) ^ 2 *
          ((D : ZMod ell) * (1 + (s : ZMod ell) ^ 2)) =
          (D : ZMod ell) *
            ((m : ZMod ell) ^ 2 + (u : ZMod ell) ^ 2) := by
              rw [log_derivative]
              ring
      _ = (m : ZMod ell) ^ 4 := factor_identity
      _ = (m : ZMod ell) ^ 2 * (m : ZMod ell) ^ 2 := by ring
  exact (m_unit.pow 2).mul_left_cancel multiplied

/-- The full fixed derivative is itself an admissible modulus.  Thus the
product/log-derivative state does not depend on finding a proper factor of
`N`; coprimality supplies the cancellation unit directly. -/
theorem fixed_derivative_log_state_of_single_subset
    {D N m u s : ℕ}
    (single_subset :
      m ^ 4 + N * m * u = D * (m ^ 2 + u ^ 2))
    (m_coprime_N : Nat.Coprime m N)
    (log_derivative : (u : ZMod N) = (m : ZMod N) * (s : ZMod N)) :
    (D : ZMod N) * (1 + (s : ZMod N) ^ 2) = (m : ZMod N) ^ 2 := by
  exact derivative_factor_log_state_of_single_subset dvd_rfl single_subset
    ((ZMod.isUnit_iff_coprime m N).mpr m_coprime_N) log_derivative

end Erdos307SingleTail
