import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum

/-!
# A counterexample to OEIS A374034

The digit sums are defined by the minimum number of primorials, including 1.
A certificate for this minimum counts how much each carry can save.
-/

namespace PrimorialComparison

open Finset

/-- A276085. At a prime the weight is the product of all smaller primes. -/
def primLog (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * primorial (p - 1)

/-- A328768, using the prime factor formula with n/p inside the sum. -/
def deriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * primorial (p - 1) * (n / p)

private lemma factors : (14288400 : ℕ).factorization =
    Finsupp.single 2 4 + Finsupp.single 3 6 + Finsupp.single 5 2 + Finsupp.single 7 2 := by
  rw [show 14288400 = 2 ^ 4 * 3 ^ 6 * 5 ^ 2 * 7 ^ 2 by decide]
  have h₅ : Nat.Prime 5 := by decide
  have h₇ : Nat.Prime 7 := by decide
  rw [Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    h₅.factorization_pow, h₇.factorization_pow]

private lemma primes : (14288400 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [show 14288400 = 2 ^ 4 * 3 ^ 6 * 5 ^ 2 * 7 ^ 2 by decide]
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide)]
  simp only [Nat.primeFactors_pow _ (by decide : 4 ≠ 0),
    Nat.primeFactors_pow _ (by decide : 6 ≠ 0), Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    (show Nat.Prime 5 by decide).primeFactors, (show Nat.Prime 7 by decide).primeFactors]
  decide

theorem values : primLog 14288400 = 88 ∧ deriv 14288400 = 242494560 := by
  unfold primLog deriv
  rw [primes]
  norm_num [factors, Finsupp.single_apply, show primorial 4 = 6 by decide,
    show primorial 6 = 30 by decide]

/-- Savings from successive carries, stopping after the place 23#. -/
private def savings (m : ℕ) :=
  ∑ p ∈ (range 24).filter Nat.Prime, (p - 1) * (m / primorial p)

private lemma combine (m n : ℕ) : savings m + savings n ≤ savings (m + n) := by
  unfold savings
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ Nat.div_add_div_le_add_div

private lemma coin (k : ℕ) (h : primorial k ≤ 242494560) :
    primorial k ≤ savings (primorial k) + 1 := by
  have hk : k < 29 := by
    by_contra! hl
    exact (show 242494560 < primorial 29 by decide).not_ge ((primorial_mono hl).trans h)
  exact (show ∀ i : Fin 29, primorial i ≤ savings (primorial i) + 1 by
    decide +kernel) ⟨k, hk⟩

/-- Any list of primorial indices gives one representation of a sum. -/
private def amount (l : List ℕ) := (l.map primorial).sum

private lemma length_bound (l : List ℕ) (hl : amount l ≤ 242494560) :
    amount l ≤ savings (amount l) + l.length := by
  induction l with
  | nil => simp [amount]
  | cons k l ih =>
    have h : amount (k :: l) = primorial k + amount l := by simp [amount]
    rw [h] at hl ⊢
    rw [List.length_cons]
    have hk := coin k (by omega)
    have hs := combine (primorial k) (amount l)
    specialize ih (by omega)
    omega

private lemma representation (m : ℕ) : ∃ k, ∃ l, amount l = m ∧ l.length = k := by
  refine ⟨m, List.replicate m 0, ?_, List.length_replicate ..⟩
  simp [amount]

open scoped Classical in
/-- A276150, using the minimum-length definition. Repetitions are allowed. -/
noncomputable def digitSum (m : ℕ) := Nat.find (representation m)

private lemma certify {m k : ℕ} (hm : m ≤ 242494560) (hk : savings m + k = m)
    (l : List ℕ) (hl : amount l = m) (hlen : l.length = k) : digitSum m = k := by
  classical
  apply le_antisymm
  · exact Nat.find_min' (representation m) ⟨l, hl, hlen⟩
  · obtain ⟨s, hs, hlen'⟩ := Nat.find_spec (representation m)
    have h := length_bound s (hs.trans_le hm)
    rw [hs, hlen'] at h
    unfold digitSum
    omega

theorem digit_sums : digitSum 88 = 8 ∧ digitSum 242494560 = 4 := by
  constructor
  · exact certify (by decide) (by decide +kernel) [2, 2, 3, 3, 3, 3, 5, 5] (by decide) rfl
  · exact certify (by decide) (by decide +kernel) [11, 19, 19, 23] (by decide +kernel) rfl

/-- The observed inequality reverses at n = 2⁴ · 3⁶ · 5² · 7². -/
theorem counterexample :
    ¬ ∀ n ≥ 1, digitSum (Nat.gcd (primLog n) (deriv n)) ≤ digitSum (deriv n) := by
  intro h
  specialize h 14288400 (by decide)
  rw [values.1, values.2, show Nat.gcd 88 242494560 = 88 by decide,
    digit_sums.1, digit_sums.2] at h
  exact (by decide : ¬ 8 ≤ 4) h

end PrimorialComparison
