import SingleInput

open Polynomial PEqualNP.Outside.L_gct_234.SparseCubes
open scoped BigOperators

namespace BinomialOrder
noncomputable section

private theorem inactive (c : Arm) (r : ℝ) (hr : r ≠ 0)
    (hz : c.value r = 0) (hw : c.vanWeight r = 0) : c.poly = 0 := by
  have h : c.leftMass r * ((c.left : ℝ) - c.right) = 0 :=
    by
      by_contra h
      exact (pow_ne_zero 3 h) hw
  rcases mul_eq_zero.mp h with hl|he
  · have ha : c.A = 0 := (mul_eq_zero.mp hl).resolve_right (pow_ne_zero _ hr)
    have hb : c.rightMass r = 0 := by simpa [Arm.value,hl] using hz
    have hb' : c.B = 0 := (mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hr)
    simp [Arm.poly, ha, hb']
  · have e : c.left = c.right := by exact_mod_cast sub_eq_zero.mp he
    rw [Arm.value, Arm.leftMass, Arm.rightMass, e, ← add_mul] at hz
    have hsum := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hr)
    rw [Arm.poly, e, ← add_mul, ← map_add, hsum, map_zero, zero_mul]

/-- For exactly one vanishing input, place it in slot 2.
The vanishing binomial may even be the zero polynomial. -/
theorem order_le_seven_single (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hs : ∀ i, s i ≠ 0) (hP : total s g ≠ 0)
    (ha : (g 0).value r ≠ 0) (hb : (g 1).value r ≠ 0)
    (hc : (g 2).value r = 0) : (total s g).rootMultiplicity r ≤ 7 := by
  by_cases hw : (g 2).vanWeight r = 0
  · have hz := inactive _ _ hr hc hw
    let t : Fin 3 → ℝ := ![s 0/2, s 1, s 0/2]
    let f : Fin 3 → Arm := ![g 0, g 1, g 0]
    have ht : ∀ i, t i ≠ 0 := by
      intro i
      fin_cases i <;> simp [t, hs]
    have hf : ∀ i, (f i).value r ≠ 0 := by
      intro i
      fin_cases i <;> simp [f, ha, hb]
    have dup : ¬Function.Injective (fun i => (f i).mean r) :=
      fun h => (by decide : (0 : Fin 3) ≠ 2) (h (show (f 0).mean r = (f 2).mean r from rfl))
    have eq : total t f = total s g := by
      simp [total, Fin.sum_univ_three, t, f, hz]
      have half : C (s 0 / 2) + C (s 0 / 2) = (C (s 0) : ℝ[X]) := by
        rw [← map_add, add_halves]
      rw [add_right_comm, ← add_mul, half]
    have h := EqualMean.order_le_six_of_mean_collision t f r hr ht hf (by rwa [eq]) dup
    rw [eq] at h
    omega
  by_contra! large
  apply single_input_excludes_eight (g 0) (g 1) (g 2) (s 0) (s 1) (s 2)
    r ha hb hc (hs 0) (hs 1) (mul_ne_zero (hs 2) hw)
  intro n hn t
  have low : (∑ i, s i * moment (3*t) r n ((g i).poly^3)) = 0 := by
    simpa only [total, moment_sum, moment_C_mul] using
      moment_eq_zero_of_lt_rootMultiplicity (3*t) r (total s g) (show n < _ by omega)
  simpa only [Fin.sum_univ_three] using low

#print axioms order_le_seven_single

/-- The order-seven polynomial is maxkieff's earlier example.
The quotient by (X-1)^7 evaluates to 2925. -/
theorem maxkieff_order :
    (2250*(X^3-X^2)^3-125*(X^4-X)^3+9*(X^5-1)^3 : ℝ[X]).rootMultiplicity 1 = 7 := by
  let Q : ℝ[X] :=
    9+63*X+252*X^2+631*X^3+1015*X^4+631*X^5+252*X^6+63*X^7+9*X^8
  have h : Q.eval 1 = 2925 := by norm_num [Q]
  have ne : Q ≠ 0 := by intro h0; rw [h0,eval_zero] at h; norm_num at h
  have nr : ¬IsRoot Q 1 := by rw [IsRoot.def, h]; norm_num
  have eq : 2250*(X^3-X^2)^3-125*(X^4-X)^3+9*(X^5-1)^3 = Q*(X-C 1)^7 := by
    dsimp [Q]
    rw [map_one]
    ring
  rw [eq, rootMultiplicity_mul_X_sub_C_pow ne, rootMultiplicity_eq_zero nr, zero_add]

#print axioms maxkieff_order
end
end BinomialOrder
