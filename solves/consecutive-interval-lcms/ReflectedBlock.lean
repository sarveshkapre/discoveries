import Mathlib

/-! Bounds for the factorial ratio by reflecting a block about its midpoint. -/
namespace IntervalLCM
open Finset

private theorem pair_le {x y u : ℕ} (h : x+y ≤ 2*u) : x*y ≤ u*u := by
  have h1 := Nat.pow_le_pow_left h 2
  have h2 : 2*x*y ≤ x^2+y^2 := by
    have hx : 2*(x:ℤ)*y ≤ (x:ℤ)^2+(y:ℤ)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast hx
  nlinarith

theorem centered_block {a d c L : ℕ} (h : c*(2*a+d+1) ≤ 2*L) :
    c^d * (a+d).factorial ≤ a.factorial * L^d := by
  let f (j : ℕ) := c*(a+1+j)
  have pair : (∏ j ∈ range d, f j * f (d-1-j)) ≤ ∏ _ ∈ range d, L*L := by
    apply prod_le_prod
    intro j hj
    apply pair_le
    unfold f
    rw [← mul_add]
    have := mem_range.mp hj
    rw [show a+1+j + (a+1+(d-1-j)) = 2*a+d+1 by omega]
    exact h
  rw [prod_mul_distrib,prod_range_reflect,prod_const,card_range,mul_pow,
      ← sq,← sq] at pair
  have hle := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp pair
  unfold f at hle
  rw [prod_mul_distrib,prod_const,card_range,← Nat.ascFactorial_eq_prod_range] at hle
  rw [← Nat.factorial_mul_ascFactorial,mul_left_comm]
  exact Nat.mul_le_mul_left _ hle

theorem single_block {k a c L : ℕ} (ha : a<k) (hc : c ≤ L) (h : c*(k+a) ≤ 2*L) :
    c^(k-a) * (k-1).factorial ≤ a.factorial * L^(k-a) := by
  let d := k-a-1
  have ee : k-a = d+1 := by unfold d;omega
  have hc' : c*(2*a+d+1) ≤ 2*L := by
    rw [show 2*a+d+1=k+a by unfold d;omega]
    exact h
  have hb := centered_block hc'
  rw [show a+d=k-1 by unfold d;omega] at hb
  rw [ee,pow_succ,pow_succ,mul_right_comm,← mul_assoc a.factorial]
  exact Nat.mul_le_mul hb hc

theorem two_blocks {k a : ℕ} (hk : 1000000000 ≤ k) (ha : a ≤ 1+(k-1)/10) :
    100^(k-a) * (k-1).factorial ≤ a.factorial * (51*k)^(k-a) := by
  let d := (k-a)/2
  have h1 : 100*(2*a+d+1) ≤ 2*(33*k) := by unfold d;omega
  have h2 : 100*(2*(a+d)+d+1) ≤ 2*(78*k) := by unfold d;omega
  have hc : 33*k*(78*k) ≤ 51*k*(51*k) := by nlinarith [Nat.zero_le (k*k)]
  have hfac := Nat.factorial_le (show k-1 ≤ a+d+d by unfold d;omega)
  have hb : 100^(d+d) * (k-1).factorial ≤ a.factorial * (51*k)^(d+d) := by
    calc
      _ ≤ 100^d * (100^d * (a+d+d).factorial) := by
        rw [pow_add,mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
      _ ≤ 100^d * ((a+d).factorial * (78*k)^d) :=
        Nat.mul_le_mul_left _ (centered_block h2)
      _ ≤ a.factorial * ((33*k)^d * (78*k)^d) := by
        rw [← mul_assoc,← mul_assoc]
        exact Nat.mul_le_mul_right _ (centered_block h1)
      _ ≤ a.factorial * (51*k)^(d+d) := by
        rw [pow_add,← mul_pow,← mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  rw [show k-a = d+d+(k-a-(d+d)) by unfold d;omega,pow_add,pow_add (51*k) (d+d),mul_right_comm,
      ← mul_assoc a.factorial]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega) _)

end IntervalLCM
#print axioms IntervalLCM.centered_block
#print axioms IntervalLCM.single_block
#print axioms IntervalLCM.two_blocks
