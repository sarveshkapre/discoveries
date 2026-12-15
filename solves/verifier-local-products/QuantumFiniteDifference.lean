import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# A finite-difference norm obstruction

This file formalizes the finite-sum, norm-inequality component of a proposed
quantum-query argument. It does NOT formalize quantum query algorithms, the
amplitude-polynomial degree bound, or the implication from degree to a vanishing
cube finite difference. The cancellation identity is an explicit hypothesis.

The principal theorem `cube_probability_obstruction` states that, if the signed
sum of accepted vectors on a Boolean cube vanishes, the acceptance mass at zero
cannot be large while all nonzero vertices have uniformly tiny vector norm.

Only standard Mathlib axioms are used.
-/

namespace MerkleROM.QuantumFiniteDifference

open scoped BigOperators

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- A sign acts by either preserving or negating a vector. -/
def signedTerm (negative : Bool) (v : E) : E :=
  if negative then -v else v

@[simp] theorem norm_signedTerm (negative : Bool) (v : E) :
    ‖signedTerm negative v‖ = ‖v‖ := by
  cases negative <;> simp [signedTerm]

/-- Isolating one term in a vanishing signed sum and applying the triangle
inequality gives a cardinality-times-error bound. -/
theorem signed_sum_norm_obstruction
    (s : Finset ι) (sign : ι → Bool) (v : ι → E) (v₀ : E) (η : ℝ)
    (hcancel : v₀ + ∑ i ∈ s, signedTerm (sign i) (v i) = 0)
    (hsmall : ∀ i ∈ s, ‖v i‖ ≤ η) :
    ‖v₀‖ ≤ (s.card : ℝ) * η := by
  have hv₀ : v₀ = -(∑ i ∈ s, signedTerm (sign i) (v i)) :=
    eq_neg_of_add_eq_zero_left hcancel
  calc
    ‖v₀‖ = ‖∑ i ∈ s, signedTerm (sign i) (v i)‖ := by
      rw [hv₀, norm_neg]
    _ ≤ ∑ i ∈ s, ‖signedTerm (sign i) (v i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖v i‖ := by simp
    _ ≤ ∑ i ∈ s, η := Finset.sum_le_sum hsmall
    _ = (s.card : ℝ) * η := by simp

/-- The probability-style squared form. The hypotheses explicitly supply both
the completeness lower bound and the relation between the norm and mass errors. -/
theorem signed_sum_probability_obstruction
    (s : Finset ι) (sign : ι → Bool) (v : ι → E) (v₀ : E)
    (η εc εs : ℝ)
    (hcancel : v₀ + ∑ i ∈ s, signedTerm (sign i) (v i) = 0)
    (hsmall : ∀ i ∈ s, ‖v i‖ ≤ η)
    (hcomplete : 1 - εc ≤ ‖v₀‖ ^ 2)
    (herr : η ^ 2 ≤ εs) :
    1 - εc ≤ (s.card : ℝ) ^ 2 * εs := by
  have hnorm := signed_sum_norm_obstruction s sign v v₀ η hcancel hsmall
  have hsquare : ‖v₀‖ ^ 2 ≤ ((s.card : ℝ) * η) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg v₀]) hnorm
  calc
    1 - εc ≤ ‖v₀‖ ^ 2 := hcomplete
    _ ≤ ((s.card : ℝ) * η) ^ 2 := hsquare
    _ = (s.card : ℝ) ^ 2 * η ^ 2 := mul_pow _ _ _
    _ ≤ (s.card : ℝ) ^ 2 * εs :=
      mul_le_mul_of_nonneg_left herr (sq_nonneg _)

/-- The Boolean cube, including its distinguished all-false vertex. -/
abbrev Cube (L : ℕ) := Fin L → Bool

def zeroVertex (L : ℕ) : Cube L := fun _ => false

noncomputable def nonzeroVertices (L : ℕ) : Finset (Cube L) := by
  classical
  exact Finset.univ.erase (zeroVertex L)

@[simp] theorem card_nonzeroVertices (L : ℕ) :
    (nonzeroVertices L).card = 2 ^ L - 1 := by
  classical
  simp [nonzeroVertices, Cube]

/-- Splitting the zero vertex from a signed cube sum. -/
theorem cube_zero_plus_rest
    (L : ℕ) (sign : Cube L → Bool) (v : Cube L → E)
    (hzero : sign (zeroVertex L) = false)
    (hcancel : ∑ z : Cube L, signedTerm (sign z) (v z) = 0) :
    v (zeroVertex L) +
      ∑ z ∈ nonzeroVertices L, signedTerm (sign z) (v z) = 0 := by
  classical
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Cube L))
    (fun z => signedTerm (sign z) (v z)) (Finset.mem_univ (zeroVertex L))
  have hrest : (∑ z ∈ nonzeroVertices L, signedTerm (sign z) (v z)) +
      v (zeroVertex L) = 0 := by
    calc
      _ = ∑ z : Cube L, signedTerm (sign z) (v z) := by
        simp [nonzeroVertices, hzero, signedTerm] at hsplit ⊢
      _ = 0 := hcancel
  simpa [add_comm] using hrest

/-- Abstract finite-difference norm bound on a Boolean cube. A genuine
alternating cube sign is one admissible instantiation of `sign`; the proof only
needs that the zero term is positive and that the full signed sum vanishes. -/
theorem cube_norm_obstruction
    (L : ℕ) (sign : Cube L → Bool) (v : Cube L → E) (η : ℝ)
    (hzero : sign (zeroVertex L) = false)
    (hcancel : ∑ z : Cube L, signedTerm (sign z) (v z) = 0)
    (hsmall : ∀ z, z ≠ zeroVertex L → ‖v z‖ ≤ η) :
    ‖v (zeroVertex L)‖ ≤ ((2 ^ L - 1 : ℕ) : ℝ) * η := by
  classical
  have hsmall' : ∀ z ∈ nonzeroVertices L, ‖v z‖ ≤ η := by
    intro z hz
    exact hsmall z (Finset.mem_erase.mp hz).1
  have h := signed_sum_norm_obstruction (nonzeroVertices L) sign v
    (v (zeroVertex L)) η (cube_zero_plus_rest L sign v hzero hcancel) hsmall'
  simpa using h

/-- Finite-difference obstruction with an explicit completeness error and
soundness-mass error. No assertion about a query count is hidden in this theorem. -/
theorem cube_probability_obstruction
    (L : ℕ) (sign : Cube L → Bool) (v : Cube L → E)
    (η εc εs : ℝ)
    (hzero : sign (zeroVertex L) = false)
    (hcancel : ∑ z : Cube L, signedTerm (sign z) (v z) = 0)
    (hsmall : ∀ z, z ≠ zeroVertex L → ‖v z‖ ≤ η)
    (hcomplete : 1 - εc ≤ ‖v (zeroVertex L)‖ ^ 2)
    (herr : η ^ 2 ≤ εs) :
    1 - εc ≤ ((2 ^ L - 1 : ℕ) : ℝ) ^ 2 * εs := by
  classical
  have hsmall' : ∀ z ∈ nonzeroVertices L, ‖v z‖ ≤ η := by
    intro z hz
    exact hsmall z (Finset.mem_erase.mp hz).1
  have h := signed_sum_probability_obstruction (nonzeroVertices L) sign v
    (v (zeroVertex L)) η εc εs (cube_zero_plus_rest L sign v hzero hcancel)
    hsmall' hcomplete herr
  simpa using h

/-- In the perfect-completeness case the error obstruction has a unit lower bound. -/
theorem cube_perfect_completeness_obstruction
    (L : ℕ) (sign : Cube L → Bool) (v : Cube L → E) (η εs : ℝ)
    (hzero : sign (zeroVertex L) = false)
    (hcancel : ∑ z : Cube L, signedTerm (sign z) (v z) = 0)
    (hsmall : ∀ z, z ≠ zeroVertex L → ‖v z‖ ≤ η)
    (hcomplete : ‖v (zeroVertex L)‖ ^ 2 = 1)
    (herr : η ^ 2 ≤ εs) :
    1 ≤ ((2 ^ L - 1 : ℕ) : ℝ) ^ 2 * εs := by
  have h := cube_probability_obstruction L sign v η 0 εs hzero hcancel
    hsmall (by simp [hcomplete]) herr
  simpa using h

end MerkleROM.QuantumFiniteDifference

#print axioms MerkleROM.QuantumFiniteDifference.cube_probability_obstruction
#print axioms MerkleROM.QuantumFiniteDifference.cube_perfect_completeness_obstruction
