import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Cancellation of low-degree vector-valued Boolean polynomials

A Boolean vertex is represented here by the finite subset of coordinates that
are true. A squarefree monomial with support `s` evaluates to its vector
coefficient when all coordinates in `s` are true, and to zero otherwise.

The file proves that the full alternating sum vanishes for any finite linear
combination of monomials missing at least one coordinate. This is the algebraic
degree-to-finite-difference bridge. It does not formalize the statement that a
quantum query algorithm has low-degree amplitudes.
-/

namespace MerkleROM.CubeCancellation

open scoped BigOperators

variable {ι κ E : Type*} [DecidableEq ι] [AddCommGroup E]

/-- Full alternating finite difference, with subsets encoding Boolean vertices. -/
def alternatingSum (ambient : Finset ι) (f : Finset ι → E) : E :=
  ∑ t ∈ ambient.powerset, (-1 : ℤ) ^ t.card • f t

/-- Pairing vertices that differ only in one unused coordinate cancels the sum. -/
theorem alternatingSum_insert_eq_zero
    (ambient : Finset ι) (j : ι) (hj : j ∉ ambient) (f : Finset ι → E)
    (hindependent : ∀ t ⊆ ambient, f (insert j t) = f t) :
    alternatingSum (insert j ambient) f = 0 := by
  classical
  unfold alternatingSum
  rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hsub : t ⊆ ambient := Finset.mem_powerset.mp ht
  have hjt : j ∉ t := fun h => hj (hsub h)
  rw [Finset.card_insert_of_notMem hjt, hindependent t hsub, pow_succ]
  simp

/-- A function independent of a coordinate in the cube has zero full difference. -/
theorem alternatingSum_eq_zero_of_independent
    (ambient : Finset ι) (j : ι) (hj : j ∈ ambient) (f : Finset ι → E)
    (hindependent : ∀ t ⊆ ambient.erase j, f (insert j t) = f t) :
    alternatingSum ambient f = 0 := by
  have h := alternatingSum_insert_eq_zero (ambient.erase j) j
    (Finset.notMem_erase j ambient) f hindependent
  simpa [Finset.insert_erase hj] using h

/-- A vector-valued squarefree Boolean monomial. -/
def booleanMonomial (support vertex : Finset ι) (coefficient : E) : E :=
  if support ⊆ vertex then coefficient else 0

/-- A proper-support monomial misses a coordinate and its full difference is zero. -/
theorem proper_monomial_alternatingSum_eq_zero
    (ambient support : Finset ι) (hproper : support ⊂ ambient) (coefficient : E) :
    alternatingSum ambient (fun t => booleanMonomial support t coefficient) = 0 := by
  classical
  obtain ⟨j, hj, hjnot⟩ := Finset.exists_of_ssubset hproper
  apply alternatingSum_eq_zero_of_independent ambient j hj
  intro t _
  have hsub : support ⊆ insert j t ↔ support ⊆ t := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h hx) with hxeq | hxt
      · exact (hjnot (hxeq ▸ hx)).elim
      · exact hxt
    · intro h x hx
      exact Finset.mem_insert_of_mem (h hx)
  simp [booleanMonomial, hsub]

/-- Arbitrary finite vector-valued linear combinations of proper-support
monomials have zero full alternating difference. -/
theorem proper_support_polynomial_alternatingSum_eq_zero
    (ambient : Finset ι) (terms : Finset κ)
    (support : κ → Finset ι) (coefficient : κ → E)
    (hproper : ∀ k ∈ terms, support k ⊂ ambient) :
    alternatingSum ambient
      (fun t => ∑ k ∈ terms, booleanMonomial (support k) t (coefficient k)) = 0 := by
  classical
  unfold alternatingSum
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  exact proper_monomial_alternatingSum_eq_zero ambient (support k) (hproper k hk)
    (coefficient k)

/-- Explicit degree version: degree at most `q`, with `q` below the cube
dimension, implies vanishing full finite difference. -/
theorem low_degree_alternatingSum_eq_zero
    (ambient : Finset ι) (terms : Finset κ)
    (support : κ → Finset ι) (coefficient : κ → E) (q : ℕ)
    (hinside : ∀ k ∈ terms, support k ⊆ ambient)
    (hdegree : ∀ k ∈ terms, (support k).card ≤ q)
    (hdimension : q < ambient.card) :
    alternatingSum ambient
      (fun t => ∑ k ∈ terms, booleanMonomial (support k) t (coefficient k)) = 0 := by
  apply proper_support_polynomial_alternatingSum_eq_zero
  intro k hk
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hinside k hk, ?_⟩
  intro heq
  have hc := hdegree k hk
  rw [heq] at hc
  omega

section NormBounds

variable {F : Type*} [SeminormedAddCommGroup F]

@[simp] theorem norm_sign_zsmul (n : ℕ) (v : F) :
    ‖(-1 : ℤ) ^ n • v‖ = ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih

/-- In the subset representation of the cube, a vanishing alternating sum
directly bounds the vector at the empty vertex. -/
theorem alternatingSum_norm_obstruction
    (ambient : Finset ι) (f : Finset ι → F) (η : ℝ)
    (hcancel : alternatingSum ambient f = 0)
    (hsmall : ∀ t ⊆ ambient, t ≠ ∅ → ‖f t‖ ≤ η) :
    ‖f ∅‖ ≤ ((2 ^ ambient.card - 1 : ℕ) : ℝ) * η := by
  classical
  let rest := ambient.powerset.erase ∅
  have hsplit := Finset.sum_erase_add ambient.powerset
    (fun t => (-1 : ℤ) ^ t.card • f t) (by simp : ∅ ∈ ambient.powerset)
  have hrest : (∑ t ∈ rest, (-1 : ℤ) ^ t.card • f t) + f ∅ = 0 := by
    calc
      _ = ∑ t ∈ ambient.powerset, (-1 : ℤ) ^ t.card • f t := by
        simp [rest] at hsplit ⊢
      _ = 0 := hcancel
  have hsum : f ∅ + (∑ t ∈ rest, (-1 : ℤ) ^ t.card • f t) = 0 := by
    simpa [add_comm] using hrest
  have hf : f ∅ = -(∑ t ∈ rest, (-1 : ℤ) ^ t.card • f t) :=
    eq_neg_of_add_eq_zero_left hsum
  calc
    ‖f ∅‖ = ‖∑ t ∈ rest, (-1 : ℤ) ^ t.card • f t‖ := by rw [hf, norm_neg]
    _ ≤ ∑ t ∈ rest, ‖(-1 : ℤ) ^ t.card • f t‖ := norm_sum_le _ _
    _ = ∑ t ∈ rest, ‖f t‖ := by simp
    _ ≤ ∑ _t ∈ rest, η := by
      apply Finset.sum_le_sum
      intro t ht
      have hm := Finset.mem_erase.mp ht
      exact hsmall t (Finset.mem_powerset.mp hm.2) hm.1
    _ = (rest.card : ℝ) * η := by simp
    _ = ((2 ^ ambient.card - 1 : ℕ) : ℝ) * η := by simp [rest]

/-- End-to-end algebraic probability obstruction: an explicit vector-valued
Boolean polynomial of degree below the cube dimension cannot have high mass at
zero and uniformly tiny mass elsewhere. The quantum-amplitudes-to-polynomial
statement lies outside this file. -/
theorem low_degree_probability_obstruction
    (ambient : Finset ι) (terms : Finset κ)
    (support : κ → Finset ι) (coefficient : κ → F) (q : ℕ)
    (hinside : ∀ k ∈ terms, support k ⊆ ambient)
    (hdegree : ∀ k ∈ terms, (support k).card ≤ q)
    (hdimension : q < ambient.card)
    (η εc εs : ℝ)
    (hsmall : ∀ t ⊆ ambient, t ≠ ∅ →
      ‖∑ k ∈ terms, booleanMonomial (support k) t (coefficient k)‖ ≤ η)
    (hcomplete : 1 - εc ≤
      ‖∑ k ∈ terms, booleanMonomial (support k) ∅ (coefficient k)‖ ^ 2)
    (herr : η ^ 2 ≤ εs) :
    1 - εc ≤ ((2 ^ ambient.card - 1 : ℕ) : ℝ) ^ 2 * εs := by
  let f : Finset ι → F :=
    fun t => ∑ k ∈ terms, booleanMonomial (support k) t (coefficient k)
  have hcancel : alternatingSum ambient f = 0 :=
    low_degree_alternatingSum_eq_zero ambient terms support coefficient q
      hinside hdegree hdimension
  have hnorm : ‖f ∅‖ ≤ ((2 ^ ambient.card - 1 : ℕ) : ℝ) * η :=
    alternatingSum_norm_obstruction ambient f η hcancel hsmall
  have hsquare : ‖f ∅‖ ^ 2 ≤ (((2 ^ ambient.card - 1 : ℕ) : ℝ) * η) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (f ∅)]) hnorm
  calc
    1 - εc ≤ ‖f ∅‖ ^ 2 := hcomplete
    _ ≤ (((2 ^ ambient.card - 1 : ℕ) : ℝ) * η) ^ 2 := hsquare
    _ = ((2 ^ ambient.card - 1 : ℕ) : ℝ) ^ 2 * η ^ 2 := mul_pow _ _ _
    _ ≤ ((2 ^ ambient.card - 1 : ℕ) : ℝ) ^ 2 * εs :=
      mul_le_mul_of_nonneg_left herr (sq_nonneg _)

end NormBounds

end MerkleROM.CubeCancellation

#print axioms MerkleROM.CubeCancellation.low_degree_alternatingSum_eq_zero
#print axioms MerkleROM.CubeCancellation.low_degree_probability_obstruction
