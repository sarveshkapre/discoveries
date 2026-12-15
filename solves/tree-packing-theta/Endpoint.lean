import Std

/-!
Exact arithmetic endpoint for a reverse Minkowski mass estimate.

This file does NOT formalize lattices, Gaussian sums, or the analytic theorem.
It proves a denominator-cleared Bernoulli inequality and its 3/2 endpoint,
using only the Lean 4 standard library.
-/

namespace ReverseMinkowski

theorem homogeneousBernoulli (n a b : Nat) :
    (a + b) ^ (n + 1) ≤
      (a + b) * b ^ n + n * a * (a + b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.mul_le_mul_left b ih
    have h2 := Nat.mul_le_mul_left (n * a * (a + b) ^ n)
      (Nat.le_add_left b a)
    simp only [Nat.mul_add, Nat.add_mul, Nat.pow_succ,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one] at h1 h2 ⊢
    omega

theorem threeHalvesEndpointAdd (n a b : Nat)
    (hpos : 0 < a + b) (hsmall : 3 * n * a ≤ a + b) :
    2 * (a + b) ^ n ≤ 3 * b ^ n := by
  have h1 := Nat.mul_le_mul_left 3 (homogeneousBernoulli n a b)
  have h2 := Nat.mul_le_mul_right ((a + b) ^ n) hsmall
  have h1' : 3 * ((a + b) * (a + b) ^ n) ≤
      3 * ((a + b) * b ^ n) + (3 * n * a) * (a + b) ^ n := by
    calc
      3 * ((a + b) * (a + b) ^ n) = 3 * (a + b) ^ (n + 1) := by
        simp [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 3 * ((a + b) * b ^ n + n * a * (a + b) ^ n) := h1
      _ = 3 * ((a + b) * b ^ n) + (3 * n * a) * (a + b) ^ n := by
        simp only [Nat.mul_add, Nat.mul_assoc]
  have h3' : 2 * ((a + b) * (a + b) ^ n) ≤
      3 * ((a + b) * b ^ n) := by omega
  have h3 : (a + b) * (2 * (a + b) ^ n) ≤
      (a + b) * (3 * b ^ n) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h3'

  exact Nat.le_of_mul_le_mul_left h3 hpos

/--
For q = a / d, the conclusion is precisely (1 - q)^n >= 2/3.
The fraction interpretation is informal; the proved statement uses only Nat.
-/
theorem threeHalvesEndpoint (n a d : Nat)
    (hn : 1 ≤ n) (hd : 0 < d) (hsmall : 3 * n * a ≤ d) :
    2 * d ^ n ≤ 3 * (d - a) ^ n := by
  have ha : a ≤ d := by
    have h := Nat.mul_le_mul_right a hn
    simp only [Nat.one_mul] at h
    have h' : n * a ≤ 3 * n * a := by
      have ht := Nat.mul_le_mul_left (n * a) (show 1 ≤ 3 by omega)
      simpa only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ht
    omega
  have hsum : a + (d - a) = d := Nat.add_sub_cancel' ha
  have h := threeHalvesEndpointAdd n a (d - a)
  simpa only [hsum] using h (by omega) (by omega)

theorem threeHalvesCriticalDenominator (n : Nat) (hn : 1 ≤ n) :
    2 * (3 * n) ^ n ≤ 3 * (3 * n - 1) ^ n := by
  apply threeHalvesEndpoint n 1 (3 * n) hn (by omega)
  simp

end ReverseMinkowski

#print axioms ReverseMinkowski.homogeneousBernoulli
#print axioms ReverseMinkowski.threeHalvesEndpointAdd
#print axioms ReverseMinkowski.threeHalvesEndpoint
#print axioms ReverseMinkowski.threeHalvesCriticalDenominator
