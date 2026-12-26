module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. RegistryClaim names its proposition.

/-!
# OEIS A365029: supercongruences for Sum_k binomial(n+k-1,k)^2 binomial(2k-1,n)

Source: https://oeis.org/A365029
Credit: Sudharsan Rajendiran

A365029(n) = `Sum_{k = 0..n} binomial(n+k-1, k)^2 * binomial(2k-1, n)` (offset 0; Peter Bala,
Aug 2023). The entry conjectures that for all primes `p ≥ 5`:
1) `a(p - 1) ≡ a(0) (mod p^3)`;
2) `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all positive integers `n` and `r`.
We state both as a conjunction.

Conventions: the binomial coefficients have possibly negative upper argument (`binomial(-1, k)`
occurs for `n = 0` or `k = 0`), and are the generalized binomial coefficients
`binomial(x, k) = x (x-1) ... (x-k+1) / k!`, i.e. `Ring.choose` on `ℤ`; e.g. `binomial(-1, n) = (-1)^n`.
This convention reproduces the OEIS data `1, 0, 28, 1035, 44876, ...` (with `binomial(-1, 1) = -1`,
`a(1) = -1 + 1 = 0`).
-/

namespace OMA.S_oeis_a365029

/-- A365029(n) = Sum_{k=0..n} binomial(n+k-1, k)^2 binomial(2k-1, n) (generalized binomials). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    Ring.choose ((n : ℤ) + k - 1) k ^ 2 * Ring.choose (2 * (k : ℤ) - 1) n

abbrev RegistryClaim : Prop :=
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      (a (p - 1) ≡ a 0 [ZMOD (p : ℤ) ^ 3]) ∧
      (∀ n r : ℕ, 1 ≤ n → 1 ≤ r → a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)])

end OMA.S_oeis_a365029

/-- At primes p at least five the binomial sum of A365029 satisfies a congruence at p−1 modulo p³ and a tower of congruences modulo p raised to 3r. -/
theorem OMA.solution : OMA.S_oeis_a365029.RegistryClaim := by
  sorry
