import Mathlib
import BinaryModPow
import CallbackProductDerivative
import SingleTailQuartic

/-!
# Source-shaped omitted-prime callback

The active seven-choice census does not use the sibling wrapping
product/derivative callback.  For each omitted support prime `r`, it scans the
selected primes and accumulates

* their product modulo `r`; and
* the sum modulo `r` of their precomputed inverses.

It rejects when `product^2 + (D/r) * inverseSum` is nonzero modulo `r`.
This file models that exact accumulator shape and proves the required one-way
soundness statement: the one-subset equation forces callback acceptance.
-/

namespace Erdos307OmittedPrimeCallback

open Erdos307CallbackFold
open Erdos307SingleTail

/-- One selected value paired with its precomputed inverse modulo the omitted
prime. -/
abbrev Entry := ℕ × ℕ

structure State where
  product : ℕ
  mass : ℕ
deriving DecidableEq

def initial : State := ⟨1, 0⟩

/-- Literal update order of the active Go callback. -/
def step (modulus : ℕ) (state : State) (entry : Entry) : State :=
  ⟨(state.product * (entry.1 % modulus)) % modulus,
    (state.mass + entry.2) % modulus⟩

def run (modulus : ℕ) (entries : List Entry) : State :=
  entries.foldl (step modulus) initial

/-- Every unreduced multiplication in the callback fits positive `int64`
under the frozen support-prime ceiling. -/
theorem product_update_fits_int64
    {modulus product value : ℕ}
    (modulusPos : 0 < modulus)
    (modulusLe : modulus ≤ 787)
    (productLt : product < modulus) :
    product * (value % modulus) < 2 ^ 63 := by
  have productLe : product ≤ 786 := by omega
  have valueLe : value % modulus ≤ 786 := by
    have valueLt := Nat.mod_lt value modulusPos
    omega
  calc
    product * (value % modulus) ≤ 786 * 786 :=
      Nat.mul_le_mul productLe valueLe
    _ < 2 ^ 63 := by norm_num

/-- Every unreduced inverse-sum addition in the callback fits positive
`int64` under the same ceiling. -/
theorem mass_update_fits_int64
    {modulus mass inverse : ℕ}
    (modulusLe : modulus ≤ 787)
    (massLt : mass < modulus)
    (inverseLt : inverse < modulus) :
    mass + inverse < 2 ^ 63 := by
  have massLe : mass ≤ 786 := by omega
  have inverseLe : inverse ≤ 786 := by omega
  calc
    mass + inverse ≤ 786 + 786 := Nat.add_le_add massLe inverseLe
    _ < 2 ^ 63 := by norm_num

/-- Recursive trace asserting width safety for every source update. -/
def WidthSafe (modulus : ℕ) : State → List Entry → Prop
  | _, [] => True
  | state, entry :: entries =>
      state.product * (entry.1 % modulus) < 2 ^ 63 ∧
      state.mass + entry.2 < 2 ^ 63 ∧
      WidthSafe modulus (step modulus state entry) entries

theorem widthSafe_of_reduced
    {modulus : ℕ}
    (modulusPos : 0 < modulus)
    (modulusLe : modulus ≤ 787)
    (state : State)
    (entries : List Entry)
    (productLt : state.product < modulus)
    (massLt : state.mass < modulus)
    (inverseLt : ∀ entry ∈ entries, entry.2 < modulus) :
    WidthSafe modulus state entries := by
  induction entries generalizing state with
  | nil =>
      simp [WidthSafe]
  | cons entry entries inductionHypothesis =>
      have headInverseLt : entry.2 < modulus :=
        inverseLt entry (by simp)
      have tailInverseLt :
          ∀ tailEntry ∈ entries, tailEntry.2 < modulus := by
        intro tailEntry tailMembership
        exact inverseLt tailEntry (by simp [tailMembership])
      refine ⟨
        product_update_fits_int64 modulusPos modulusLe productLt,
        mass_update_fits_int64 modulusLe massLt headInverseLt,
        ?_⟩
      apply inductionHypothesis (state := step modulus state entry)
      · exact Nat.mod_lt _ modulusPos
      · exact Nat.mod_lt _ modulusPos
      · exact tailInverseLt

theorem foldl_reduced
    {modulus : ℕ}
    (modulusPos : 0 < modulus)
    (state : State)
    (entries : List Entry)
    (productLt : state.product < modulus)
    (massLt : state.mass < modulus) :
    (entries.foldl (step modulus) state).product < modulus ∧
      (entries.foldl (step modulus) state).mass < modulus := by
  induction entries generalizing state with
  | nil =>
      exact ⟨productLt, massLt⟩
  | cons entry entries inductionHypothesis =>
      rw [List.foldl_cons]
      apply inductionHypothesis (state := step modulus state entry)
      · exact Nat.mod_lt _ modulusPos
      · exact Nat.mod_lt _ modulusPos

theorem terminal_expression_fits_int64
    {modulus product cofactor mass : ℕ}
    (modulusLe : modulus ≤ 787)
    (productLt : product < modulus)
    (cofactorLt : cofactor < modulus)
    (massLt : mass < modulus) :
    product ^ 2 + cofactor * mass < 2 ^ 63 := by
  have productLe : product ≤ 786 := by omega
  have cofactorLe : cofactor ≤ 786 := by omega
  have massLe : mass ≤ 786 := by omega
  calc
    product ^ 2 + cofactor * mass ≤
        786 ^ 2 + 786 * 786 :=
      Nat.add_le_add
        (by exact pow_le_pow_left' productLe 2)
        (Nat.mul_le_mul cofactorLe massLe)
    _ < 2 ^ 63 := by norm_num

def values (entries : List Entry) : List ℕ :=
  entries.map Prod.fst

def inverseSum (modulus : ℕ) (entries : List Entry) : ZMod modulus :=
  (entries.map fun entry => (entry.2 : ZMod modulus)).sum

theorem foldl_product_cast
    (modulus : ℕ) (state : State) (entries : List Entry) :
    (((entries.foldl (step modulus) state).product : ℕ) : ZMod modulus) =
      (state.product : ZMod modulus) *
        ((values entries).prod : ZMod modulus) := by
  induction entries generalizing state with
  | nil =>
      simp [values]
  | cons entry entries inductionHypothesis =>
      rw [List.foldl_cons, inductionHypothesis]
      simp [step, values]
      ring

theorem foldl_mass_cast
    (modulus : ℕ) (state : State) (entries : List Entry) :
    (((entries.foldl (step modulus) state).mass : ℕ) : ZMod modulus) =
      (state.mass : ZMod modulus) + inverseSum modulus entries := by
  induction entries generalizing state with
  | nil =>
      simp [inverseSum]
  | cons entry entries inductionHypothesis =>
      rw [List.foldl_cons, inductionHypothesis]
      simp [step, inverseSum]
      ring

theorem run_product_cast (modulus : ℕ) (entries : List Entry) :
    (((run modulus entries).product : ℕ) : ZMod modulus) =
      ((values entries).prod : ZMod modulus) := by
  rw [run, foldl_product_cast]
  simp [initial]

theorem run_mass_cast (modulus : ℕ) (entries : List Entry) :
    (((run modulus entries).mass : ℕ) : ZMod modulus) =
      inverseSum modulus entries := by
  rw [run, foldl_mass_cast]
  simp [initial]

/-- Product times inverse sum is the squarefree product derivative, provided
every stored value/inverse pair is correct in the omitted-prime field. -/
theorem listDerivative_cast_eq_product_mul_inverseSum
    (modulus : ℕ) (entries : List Entry)
    (inverseCorrect :
      ∀ entry ∈ entries,
        (entry.1 : ZMod modulus) * (entry.2 : ZMod modulus) = 1) :
    ((listDerivative (values entries) : ℕ) : ZMod modulus) =
      ((values entries).prod : ZMod modulus) *
        inverseSum modulus entries := by
  induction entries with
  | nil =>
      simp [values, inverseSum, listDerivative]
  | cons entry entries inductionHypothesis =>
      have headInverse := inverseCorrect entry (by simp)
      have tailInverse :
          ∀ tailEntry ∈ entries,
            (tailEntry.1 : ZMod modulus) *
                (tailEntry.2 : ZMod modulus) = 1 := by
        intro tailEntry tailMembership
        exact inverseCorrect tailEntry (by simp [tailMembership])
      have normalizedInduction :
          ((listDerivative (List.map Prod.fst entries) : ℕ) :
              ZMod modulus) =
            ((List.map Prod.fst entries).prod : ZMod modulus) *
              (List.map (fun tailEntry => (tailEntry.2 : ZMod modulus))
                entries).sum := by
        simpa [values, inverseSum] using inductionHypothesis tailInverse
      simp only [values, List.map_cons, List.prod_cons, listDerivative,
        Nat.cast_add, Nat.cast_mul, inverseSum, List.sum_cons]
      rw [normalizedInduction]
      ring_nf at headInverse ⊢
      rw [headInverse]
      ring

/-- The precomputation `modPow(value, r-2, r)` used by the Go source supplies
the inverse premise. -/
theorem binary_inverse_pair_correct
    {prime value : ℕ}
    (primePrime : prime.Prime)
    (notDvd : ¬prime ∣ value) :
    (value : ZMod prime) *
        (Erdos307BinaryModPow.binaryModPow value (prime - 2) prime :
          ZMod prime) = 1 := by
  rw [← Nat.cast_mul]
  simpa only [Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff
      (value *
        Erdos307BinaryModPow.binaryModPow value (prime - 2) prime)
      1 prime).2
      (Erdos307BinaryModPow.binaryModPow_inverse_correct primePrime notDvd)

/-- Literal value/inverse pairs materialized by the source precomputation. -/
def sourceEntries (modulus : ℕ) (selected : List ℕ) : List Entry :=
  selected.map fun value =>
    (value,
      Erdos307BinaryModPow.binaryModPow value (modulus - 2) modulus)

@[simp]
theorem values_sourceEntries (modulus : ℕ) (selected : List ℕ) :
    values (sourceEntries modulus selected) = selected := by
  simp [values, sourceEntries, List.map_map, Function.comp_def]

theorem sourceEntries_inverse_correct
    {modulus : ℕ} [Fact modulus.Prime]
    (selected : List ℕ)
    (notDvd : ∀ value ∈ selected, ¬modulus ∣ value) :
    ∀ entry ∈ sourceEntries modulus selected,
      (entry.1 : ZMod modulus) * (entry.2 : ZMod modulus) = 1 := by
  intro entry entryMem
  rcases List.mem_map.mp entryMem with ⟨value, valueMem, rfl⟩
  exact binary_inverse_pair_correct Fact.out (notDvd value valueMem)

theorem sourceEntries_inverse_lt
    {modulus : ℕ} [Fact modulus.Prime]
    (selected : List ℕ) :
    ∀ entry ∈ sourceEntries modulus selected, entry.2 < modulus := by
  have modulusPrime : modulus.Prime := Fact.out
  intro entry entryMem
  rcases List.mem_map.mp entryMem with ⟨value, _valueMem, rfl⟩
  exact
    Erdos307BinaryModPow.binaryModPow_lt_modulus
      value (modulus - 2) modulus modulusPrime.one_lt

theorem sourceEntries_widthSafe
    {modulus : ℕ} [Fact modulus.Prime]
    (modulusLe : modulus ≤ 787)
    (selected : List ℕ) :
    WidthSafe modulus initial (sourceEntries modulus selected) := by
  have modulusPrime : modulus.Prime := Fact.out
  apply widthSafe_of_reduced modulusPrime.pos modulusLe
  · exact modulusPrime.one_lt
  · exact modulusPrime.pos
  · exact sourceEntries_inverse_lt selected

theorem source_terminal_expression_fits_int64
    {modulus cofactor : ℕ} [Fact modulus.Prime]
    (modulusLe : modulus ≤ 787)
    (cofactorLt : cofactor < modulus)
    (selected : List ℕ) :
    let state := run modulus (sourceEntries modulus selected)
    state.product ^ 2 + cofactor * state.mass < 2 ^ 63 := by
  have modulusPrime : modulus.Prime := Fact.out
  have reduced :
      (run modulus (sourceEntries modulus selected)).product < modulus ∧
        (run modulus (sourceEntries modulus selected)).mass < modulus := by
    apply foldl_reduced modulusPrime.pos initial
    · exact modulusPrime.one_lt
    · exact modulusPrime.pos
  exact
    terminal_expression_fits_int64 modulusLe reduced.1 cofactorLt reduced.2

/-- The exact modular predicate implemented by the callback after its fold. -/
def accepts (modulus cofactor : ℕ) (entries : List Entry) : Prop :=
  let state := run modulus entries
  state.product ^ 2 + cofactor * state.mass ≡ 0 [MOD modulus]

/-- If the one-subset equation holds and the entries carry correct modular
inverses, the active omitted-prime callback must accept.  This is deliberately
one-way: callback acceptance is not claimed sufficient for a return. -/
theorem single_subset_implies_accepts
    {D N m mPrime modulus cofactor : ℕ}
    [Fact modulus.Prime]
    (entries : List Entry)
    (m_product : m = (values entries).prod)
    (mPrime_derivative : mPrime = listDerivative (values entries))
    (inverseCorrect :
      ∀ entry ∈ entries,
        (entry.1 : ZMod modulus) *
            (entry.2 : ZMod modulus) = 1)
    (singleSubset :
      m ^ 4 + N * m * mPrime =
        D * (m ^ 2 + mPrime ^ 2))
    (DZero : (D : ZMod modulus) = 0)
    (NCofactor : (N : ZMod modulus) = (cofactor : ZMod modulus))
    (mNonzero : (m : ZMod modulus) ≠ 0) :
    accepts modulus cofactor entries := by
  have cubic :
      (m : ZMod modulus) ^ 3 +
          (cofactor : ZMod modulus) * (mPrime : ZMod modulus) = 0 :=
    complement_factor_cubic_congruence singleSubset DZero NCofactor mNonzero
  have productCast :
      (((run modulus entries).product : ℕ) : ZMod modulus) =
        (m : ZMod modulus) := by
    rw [run_product_cast, m_product]
  have massDerivative :
      (mPrime : ZMod modulus) =
        (m : ZMod modulus) *
          (((run modulus entries).mass : ℕ) : ZMod modulus) := by
    rw [mPrime_derivative,
      listDerivative_cast_eq_product_mul_inverseSum modulus entries
        inverseCorrect,
      ← run_mass_cast, ← m_product]
  have callbackCast :
      (((run modulus entries).product : ZMod modulus) ^ 2 +
          (cofactor : ZMod modulus) *
            ((run modulus entries).mass : ZMod modulus)) = 0 := by
    have multiplied :
        (m : ZMod modulus) *
            (((run modulus entries).product : ZMod modulus) ^ 2 +
              (cofactor : ZMod modulus) *
                ((run modulus entries).mass : ZMod modulus)) = 0 := by
      rw [productCast]
      rw [massDerivative] at cubic
      calc
        (m : ZMod modulus) *
              ((m : ZMod modulus) ^ 2 +
                (cofactor : ZMod modulus) *
                  ((run modulus entries).mass : ZMod modulus)) =
            (m : ZMod modulus) ^ 3 +
              (cofactor : ZMod modulus) *
                ((m : ZMod modulus) *
                  ((run modulus entries).mass : ZMod modulus)) := by ring
        _ = 0 := cubic
    exact (mul_eq_zero.mp multiplied).resolve_left mNonzero
  rw [accepts, ← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero] using
    callbackCast

/-- End-to-end source-precomputation specialization.  The remaining source
boundary is classification of the concrete prefix/completion mask as the
mathematical selected list and extraction of the displayed cycle premises. -/
theorem single_subset_implies_source_accepts
    {D N m mPrime modulus cofactor : ℕ}
    [Fact modulus.Prime]
    (selected : List ℕ)
    (m_product : m = selected.prod)
    (mPrime_derivative : mPrime = listDerivative selected)
    (notDvd : ∀ value ∈ selected, ¬modulus ∣ value)
    (singleSubset :
      m ^ 4 + N * m * mPrime =
        D * (m ^ 2 + mPrime ^ 2))
    (DZero : (D : ZMod modulus) = 0)
    (NCofactor : (N : ZMod modulus) = (cofactor : ZMod modulus))
    (mNonzero : (m : ZMod modulus) ≠ 0) :
    accepts modulus cofactor (sourceEntries modulus selected) := by
  apply single_subset_implies_accepts
    (entries := sourceEntries modulus selected)
    (m_product := ?_)
    (mPrime_derivative := ?_)
    (inverseCorrect := sourceEntries_inverse_correct selected notDvd)
    singleSubset DZero NCofactor mNonzero
  · simpa using m_product
  · simpa using mPrime_derivative

/-- Predicate represented by the source loop after skipping selected support
values: every omitted support prime accepts its own source-precomputed entry
stream. -/
def acceptsAllOmitted
    (support selected : List ℕ) (cofactor : ℕ → ℕ) : Prop :=
  ∀ modulus ∈ support, modulus ∉ selected →
    accepts modulus (cofactor modulus)
      (sourceEntries modulus selected)

/-- Composition over the complete omitted-prime loop.  Runtime support
construction supplies the per-prime premises; the theorem proves that one
genuine single-subset equation cannot be rejected at any omitted coordinate. -/
theorem single_subset_implies_all_omitted_accept
    {D N m mPrime : ℕ}
    (support selected : List ℕ)
    (cofactor : ℕ → ℕ)
    (m_product : m = selected.prod)
    (mPrime_derivative : mPrime = listDerivative selected)
    (allPrime : ∀ modulus ∈ support, modulus.Prime)
    (selectedCoprime :
      ∀ modulus ∈ support, modulus ∉ selected →
        ∀ value ∈ selected, ¬modulus ∣ value)
    (singleSubset :
      m ^ 4 + N * m * mPrime =
        D * (m ^ 2 + mPrime ^ 2))
    (DZero :
      ∀ modulus ∈ support, modulus ∉ selected →
        (D : ZMod modulus) = 0)
    (NCofactor :
      ∀ modulus ∈ support, modulus ∉ selected →
        (N : ZMod modulus) = (cofactor modulus : ZMod modulus))
    (mNonzero :
      ∀ modulus ∈ support, modulus ∉ selected →
        (m : ZMod modulus) ≠ 0) :
    acceptsAllOmitted support selected cofactor := by
  intro modulus modulusMem modulusOmitted
  letI : Fact modulus.Prime := ⟨allPrime modulus modulusMem⟩
  exact
    single_subset_implies_source_accepts selected m_product
      mPrime_derivative
      (selectedCoprime modulus modulusMem modulusOmitted)
      singleSubset
      (DZero modulus modulusMem modulusOmitted)
      (NCofactor modulus modulusMem modulusOmitted)
      (mNonzero modulus modulusMem modulusOmitted)

end Erdos307OmittedPrimeCallback
