import Mathlib
import BinaryModPow
import BinaryModPowWidth
import BitOperationCorrespondence
import CallbackProductDerivative
import CallbackCycleBridge
import CompletionPairClique
import CompletionPairPeeling
import CrtBlockJoin
import CrtBlockWidth
import MaskBucketDedup
import OmittedPrimeCallback
import PairCrtFormula
import PairCrtWidth
import SevenChoiceJoin

open NumberTheorySymbols
open scoped BigOperators

namespace Erdos307AllOdd

/-- Product of a finite squarefree support. -/
def supportProduct (support : Finset ℕ) : ℕ :=
  ∏ prime ∈ support, prime

theorem support_product_pos
    (support : Finset ℕ) (allPositive : ∀ value ∈ support, 0 < value) :
    0 < supportProduct support := by
  simp only [supportProduct]
  exact Finset.prod_pos allPositive

theorem support_product_union
    (leftSupport rightSupport : Finset ℕ)
    (disjoint : Disjoint leftSupport rightSupport) :
    supportProduct (leftSupport ∪ rightSupport) =
      supportProduct leftSupport * supportProduct rightSupport := by
  simp only [supportProduct]
  exact Finset.prod_union disjoint

theorem support_product_union_erase_left
    (leftSupport rightSupport : Finset ℕ) (ell : ℕ)
    (disjoint : Disjoint leftSupport rightSupport)
    (ellMem : ell ∈ leftSupport) :
    supportProduct ((leftSupport ∪ rightSupport).erase ell) =
      supportProduct (leftSupport.erase ell) * supportProduct rightSupport := by
  have ellNotMemRight : ell ∉ rightSupport :=
    Finset.disjoint_left.mp disjoint ellMem
  have eraseUnion :
      (leftSupport ∪ rightSupport).erase ell =
        leftSupport.erase ell ∪ rightSupport := by
    ext value
    by_cases valueEq : value = ell
    · subst value
      simp [ellNotMemRight]
    · simp [valueEq]
  rw [eraseUnion]
  apply support_product_union
  exact disjoint.mono (Finset.erase_subset ell leftSupport) (by rfl)

/-- The squarefree arithmetic-derivative/cofactor sum of a finite support. -/
def cofactorSum (support : Finset ℕ) : ℕ :=
  ∑ prime ∈ support, supportProduct (support.erase prime)

/-- Modulo a support element, every cofactor-sum term except that element's
own cofactor vanishes. -/
theorem cofactor_sum_cast_at_mem
    (support : Finset ℕ) (ell : ℕ) (ellMem : ell ∈ support) :
    ((cofactorSum support : ℕ) : ZMod ell) =
      ((supportProduct (support.erase ell) : ℕ) : ZMod ell) := by
  simp only [cofactorSum, Nat.cast_sum]
  rw [Finset.sum_eq_single ell]
  · intro prime primeMem primeNe
    have ellInErased : ell ∈ support.erase prime :=
      Finset.mem_erase.mpr ⟨Ne.symm primeNe, ellMem⟩
    simp only [supportProduct, Nat.cast_prod]
    exact Finset.prod_eq_zero ellInErased (by simp)
  · intro ellNotMem
    exact (ellNotMem ellMem).elim

theorem support_product_cast_at_mem_zero
    (support : Finset ℕ) (ell : ℕ) (ellMem : ell ∈ support) :
    ((supportProduct support : ℕ) : ZMod ell) = 0 := by
  simp only [supportProduct, Nat.cast_prod]
  exact Finset.prod_eq_zero ellMem (by simp)

theorem prime_not_dvd_list_prod
    {prime : ℕ}
    (primePrime : prime.Prime)
    (values : List ℕ)
    (notDvd : ∀ value ∈ values, ¬prime ∣ value) :
    ¬prime ∣ values.prod := by
  induction values with
  | nil =>
      exact primePrime.not_dvd_one
  | cons value values inductionHypothesis =>
      rw [List.prod_cons]
      exact primePrime.not_dvd_mul
        (notDvd value (by simp))
        (inductionHypothesis
          (fun tailValue tailMem =>
            notDvd tailValue (by simp [tailMem])))

/-- The finite prime support itself supplies the per-omitted-prime premises of
the active callback theorem.  The only remaining source boundary is that the
concrete prefix/completion mask produces the displayed selected list and
single-subset equation data. -/
theorem support_single_subset_implies_all_omitted_accept
    {D N m mPrime : ℕ}
    (support : Finset ℕ)
    (selected : List ℕ)
    (allPrime : ∀ value ∈ support, value.Prime)
    (selectedSubset : ∀ value ∈ selected, value ∈ support)
    (D_product : D = supportProduct support)
    (N_derivative : N = cofactorSum support)
    (m_product : m = selected.prod)
    (mPrime_derivative :
      mPrime = Erdos307CallbackFold.listDerivative selected)
    (singleSubset :
      m ^ 4 + N * m * mPrime =
        D * (m ^ 2 + mPrime ^ 2)) :
    Erdos307OmittedPrimeCallback.acceptsAllOmitted
      support.toList selected
      (fun modulus => supportProduct (support.erase modulus)) := by
  apply Erdos307OmittedPrimeCallback.single_subset_implies_all_omitted_accept
    support.toList selected
    (fun modulus => supportProduct (support.erase modulus))
    m_product mPrime_derivative
  · intro modulus modulusMem
    exact allPrime modulus (Finset.mem_toList.mp modulusMem)
  · intro modulus modulusMem modulusOmitted value valueMem
    have modulusMemSupport : modulus ∈ support :=
      Finset.mem_toList.mp modulusMem
    have valueMemSupport : value ∈ support :=
      selectedSubset value valueMem
    have modulusPrime : modulus.Prime :=
      allPrime modulus modulusMemSupport
    have valuePrime : value.Prime :=
      allPrime value valueMemSupport
    intro modulusDvdValue
    have modulusEqValue :
        modulus = value :=
      (Nat.prime_dvd_prime_iff_eq modulusPrime valuePrime).mp
        modulusDvdValue
    exact modulusOmitted (modulusEqValue ▸ valueMem)
  · exact singleSubset
  · intro modulus modulusMem _modulusOmitted
    rw [D_product]
    exact support_product_cast_at_mem_zero support modulus
      (Finset.mem_toList.mp modulusMem)
  · intro modulus modulusMem _modulusOmitted
    rw [N_derivative]
    exact cofactor_sum_cast_at_mem support modulus
      (Finset.mem_toList.mp modulusMem)
  · intro modulus modulusMem modulusOmitted
    have modulusMemSupport : modulus ∈ support :=
      Finset.mem_toList.mp modulusMem
    have modulusPrime : modulus.Prime :=
      allPrime modulus modulusMemSupport
    have selectedNotDvd :
        ∀ value ∈ selected, ¬modulus ∣ value := by
      intro value valueMem
      have valuePrime : value.Prime :=
        allPrime value (selectedSubset value valueMem)
      intro modulusDvdValue
      have modulusEqValue :
          modulus = value :=
        (Nat.prime_dvd_prime_iff_eq modulusPrime valuePrime).mp
          modulusDvdValue
      exact modulusOmitted (modulusEqValue ▸ valueMem)
    rw [m_product]
    intro productZero
    exact
      (prime_not_dvd_list_prod modulusPrime selected selectedNotDvd)
        ((ZMod.natCast_eq_zero_iff selected.prod modulus).mp productZero)

/-- Genuine single-tail cycle equations, when represented by a selected list
from the finite support, must survive every omitted-prime callback in the
active census. -/
theorem support_genuine_cycle_implies_all_omitted_accept
    {D N m b mPrime bPrime q : ℕ}
    (support : Finset ℕ)
    (selected : List ℕ)
    (allPrime : ∀ value ∈ support, value.Prime)
    (selectedSubset : ∀ value ∈ selected, value ∈ support)
    (D_product : D = supportProduct support)
    (N_derivative : N = cofactorSum support)
    (m_product : m = selected.prod)
    (mPrime_derivative :
      mPrime = Erdos307CallbackFold.listDerivative selected)
    (D_factorization : D = m * b)
    (base_derivative : N = mPrime * b + m * bPrime)
    (outgoing_cycle : b = m + q * mPrime)
    (return_cycle : bPrime = q * m) :
    Erdos307OmittedPrimeCallback.acceptsAllOmitted
      support.toList selected
      (fun modulus => supportProduct (support.erase modulus)) := by
  apply support_single_subset_implies_all_omitted_accept
    support selected allPrime selectedSubset
    D_product N_derivative m_product mPrime_derivative
  exact
    Erdos307SingleTail.tail_single_subset_equation
      D_factorization base_derivative outgoing_cycle return_cycle

/-- The cycle cross-match makes the local union cofactor on the left side a
square modulo every left-support element. -/
theorem left_cycle_local_cofactor_is_square
    (leftSupport rightSupport : Finset ℕ) (ell : ℕ)
    (ellMem : ell ∈ leftSupport)
    (crossMatch : cofactorSum leftSupport = supportProduct rightSupport) :
    IsSquare
      (((supportProduct (leftSupport.erase ell) * supportProduct rightSupport : ℕ) :
        ZMod ell)) := by
  let localCofactor : ZMod ell :=
    ((supportProduct (leftSupport.erase ell) : ℕ) : ZMod ell)
  have rightProductEq :
      ((supportProduct rightSupport : ℕ) : ZMod ell) = localCofactor := by
    rw [← crossMatch]
    exact cofactor_sum_cast_at_mem leftSupport ell ellMem
  refine ⟨localCofactor, ?_⟩
  simp only [Nat.cast_mul]
  rw [rightProductEq]

/-- The split-free quadratic-residue bridge: every cofactor of the disjoint
union support is a square modulo its omitted support element. -/
theorem cycle_union_cofactor_is_square
    (leftSupport rightSupport : Finset ℕ) (ell : ℕ)
    (ellMem : ell ∈ leftSupport ∪ rightSupport)
    (disjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport) :
    IsSquare
      (((supportProduct ((leftSupport ∪ rightSupport).erase ell) : ℕ) : ZMod ell)) := by
  rcases Finset.mem_union.mp ellMem with ellMemLeft | ellMemRight
  · rw [support_product_union_erase_left leftSupport rightSupport ell disjoint ellMemLeft]
    exact left_cycle_local_cofactor_is_square leftSupport rightSupport ell ellMemLeft leftCrossMatch
  · rw [Finset.union_comm leftSupport rightSupport]
    rw [support_product_union_erase_left rightSupport leftSupport ell disjoint.symm ellMemRight]
    exact left_cycle_local_cofactor_is_square rightSupport leftSupport ell ellMemRight rightCrossMatch

/-- A coprime square modulo an odd prime has Jacobi (hence Legendre) symbol `+1`. -/
theorem jacobi_eq_one_of_coprime_isSquare {value : ℤ} {ell : ℕ}
    (coprime : value.gcd ell = 1) (square : IsSquare (value : ZMod ell)) :
    jacobiSym value ell = 1 := by
  rcases jacobiSym.eq_one_or_neg_one coprime with symbolOne | symbolNegOne
  · exact symbolOne
  · exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one symbolNegOne square).elim

/-- Removing a prime from a finite set of distinct primes leaves a product
coprime to that prime. -/
theorem omitted_prime_coprime_supportProduct
    (support : Finset ℕ) (ell : ℕ) (ellMem : ell ∈ support)
    (allPrime : ∀ prime ∈ support, prime.Prime) :
    Nat.Coprime (supportProduct (support.erase ell)) ell := by
  have ellPrime : ell.Prime := allPrime ell ellMem
  simp only [supportProduct]
  rw [Nat.coprime_prod_left_iff]
  intro prime primeMem
  have primeMemSupport : prime ∈ support := Finset.mem_of_mem_erase primeMem
  have primePrime : prime.Prime := allPrime prime primeMemSupport
  exact (Nat.coprime_primes primePrime ellPrime).mpr (Finset.ne_of_mem_erase primeMem)

/-- The cofactor sum is reduced with respect to the squarefree support
product. This is the rigidity input for recovering the two cross-matches from
the original reciprocal-product equation. -/
theorem cofactor_sum_coprime_support_product
    (support : Finset ℕ)
    (allPrime : ∀ prime ∈ support, prime.Prime) :
    Nat.Coprime (cofactorSum support) (supportProduct support) := by
  classical
  simp only [supportProduct, Nat.coprime_prod_right_iff]
  intro ell ellMem
  have ellPrime : ell.Prime := allPrime ell ellMem
  apply Nat.Coprime.symm
  rw [ellPrime.coprime_iff_not_dvd]
  intro ellDvdCofactor
  have cofactorCastZero : ((cofactorSum support : ℕ) : ZMod ell) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ellDvdCofactor
  rw [cofactor_sum_cast_at_mem support ell ellMem] at cofactorCastZero
  have erasedCoprime : Nat.Coprime (supportProduct (support.erase ell)) ell :=
    omitted_prime_coprime_supportProduct support ell ellMem allPrime
  have ellNotDvdErased : ¬ell ∣ supportProduct (support.erase ell) :=
    (ellPrime.coprime_iff_not_dvd).mp erasedCoprime.symm
  exact ellNotDvdErased ((ZMod.natCast_eq_zero_iff _ _).mp cofactorCastZero)

/-- For an odd squarefree support, the cofactor sum and support cardinality
have the same parity. -/
theorem cofactor_sum_odd_iff_card_odd
    (support : Finset ℕ)
    (allOdd : ∀ prime ∈ support, Odd prime) :
    Odd (cofactorSum support) ↔ Odd support.card := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd]
  have castCofactorSum :
      ((cofactorSum support : ℕ) : ZMod 2) = ∑ _prime ∈ support, (1 : ZMod 2) := by
    simp only [cofactorSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro prime primeMem
    simp only [supportProduct, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro otherPrime otherPrimeMem
    exact (allOdd otherPrime (Finset.mem_of_mem_erase otherPrimeMem)).natCast_zmod_two
  rw [castCofactorSum]
  simp

/-- A finite product of odd support elements is odd. -/
theorem support_product_odd
    (support : Finset ℕ)
    (allOdd : ∀ prime ∈ support, Odd prime) :
    Odd (supportProduct support) := by
  rw [← ZMod.natCast_eq_one_iff_odd]
  simp only [supportProduct, Nat.cast_prod]
  apply Finset.prod_eq_one
  intro prime primeMem
  exact (allOdd prime primeMem).natCast_zmod_two

/-- In an all-odd derivative two-cycle, both support sizes are odd and their
disjoint union therefore has even cardinality. -/
theorem all_odd_cycle_union_card_even
    (leftSupport rightSupport : Finset ℕ)
    (leftOdd : ∀ prime ∈ leftSupport, Odd prime)
    (rightOdd : ∀ prime ∈ rightSupport, Odd prime)
    (leftDerivativeOdd : Odd (cofactorSum leftSupport))
    (rightDerivativeOdd : Odd (cofactorSum rightSupport))
    (disjoint : Disjoint leftSupport rightSupport) :
    Even (leftSupport ∪ rightSupport).card := by
  have leftCardOdd : Odd leftSupport.card :=
    (cofactor_sum_odd_iff_card_odd leftSupport leftOdd).mp leftDerivativeOdd
  have rightCardOdd : Odd rightSupport.card :=
    (cofactor_sum_odd_iff_card_odd rightSupport rightOdd).mp rightDerivativeOdd
  rw [(Finset.card_union_eq_card_add_card).mpr disjoint]
  exact leftCardOdd.add_odd rightCardOdd

/-- The odd primes needed for the finite equality-level certificate. -/
def oddPrimes : List ℕ :=
  ((List.range 16001).filter Nat.Prime).filter (· ≠ 2)

/-- The mass argument forces these first 1174 odd primes. -/
def forcedCore : List ℕ := oddPrimes.take 1174

/-- Every remaining prime in a hypothetical 1412-support lies in this pool. -/
def optionalPool : List ℕ :=
  (oddPrimes.drop 1174).takeWhile (· ≤ 15592)

/-- Exact reciprocal mass of a finite list of positive integers. -/
def reciprocalMass (values : List ℕ) : ℚ :=
  (values.map fun value => (1 : ℚ) / value).sum

/-- Exact reciprocal mass of a finite support. -/
def supportReciprocalMass (support : Finset ℕ) : ℚ :=
  ∑ value ∈ support, (1 : ℚ) / value

/-- Multiplying reciprocal mass by the squarefree support product gives the
cofactor sum. Primality is used only to rule out zero denominators. -/
theorem reciprocal_mass_mul_support_product
    (support : Finset ℕ)
    (supportPrime : ∀ prime ∈ support, prime.Prime) :
    supportReciprocalMass support * (supportProduct support : ℚ) =
      (cofactorSum support : ℚ) := by
  classical
  rw [supportReciprocalMass, Finset.sum_mul]
  simp only [cofactorSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro prime primeMem
  have primeNonzeroNat : prime ≠ 0 := (supportPrime prime primeMem).ne_zero
  have primeNonzeroRat : (prime : ℚ) ≠ 0 := by exact_mod_cast primeNonzeroNat
  have productDecomposition :
      (supportProduct support : ℚ) =
        (prime : ℚ) * (supportProduct (support.erase prime) : ℚ) := by
    simp only [supportProduct]
    rw [← Nat.cast_mul]
    exact_mod_cast (Finset.mul_prod_erase support (fun value => value) primeMem).symm
  rw [productDecomposition]
  field_simp

/-- The two cross-match identities imply that the two reciprocal masses have
product one. -/
theorem cycle_reciprocal_masses_mul_eq_one
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport) :
    supportReciprocalMass leftSupport * supportReciprocalMass rightSupport = 1 := by
  have leftProductNonzeroNat : supportProduct leftSupport ≠ 0 := by
    simp only [supportProduct]
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeMem
    exact (leftPrime prime primeMem).ne_zero
  have rightProductNonzeroNat : supportProduct rightSupport ≠ 0 := by
    simp only [supportProduct]
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeMem
    exact (rightPrime prime primeMem).ne_zero
  have leftProductNonzero : (supportProduct leftSupport : ℚ) ≠ 0 := by
    exact_mod_cast leftProductNonzeroNat
  have rightProductNonzero : (supportProduct rightSupport : ℚ) ≠ 0 := by
    exact_mod_cast rightProductNonzeroNat
  have leftEquation :
      supportReciprocalMass leftSupport * (supportProduct leftSupport : ℚ) =
        (supportProduct rightSupport : ℚ) := by
    rw [reciprocal_mass_mul_support_product leftSupport leftPrime]
    exact_mod_cast leftCrossMatch
  have rightEquation :
      supportReciprocalMass rightSupport * (supportProduct rightSupport : ℚ) =
        (supportProduct leftSupport : ℚ) := by
    rw [reciprocal_mass_mul_support_product rightSupport rightPrime]
    exact_mod_cast rightCrossMatch
  apply mul_right_cancel₀ (mul_ne_zero leftProductNonzero rightProductNonzero)
  calc
    (supportReciprocalMass leftSupport * supportReciprocalMass rightSupport) *
          ((supportProduct leftSupport : ℚ) * (supportProduct rightSupport : ℚ)) =
        (supportReciprocalMass leftSupport * (supportProduct leftSupport : ℚ)) *
          (supportReciprocalMass rightSupport * (supportProduct rightSupport : ℚ)) := by ring
    _ = (supportProduct rightSupport : ℚ) * (supportProduct leftSupport : ℚ) := by
      rw [leftEquation, rightEquation]
    _ = 1 * ((supportProduct leftSupport : ℚ) * (supportProduct rightSupport : ℚ)) := by
      ring

/-- AM-GM at the exact product-one point needed by the extremal argument. -/
theorem cycle_union_mass_at_least_two
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (disjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport) :
    2 ≤ supportReciprocalMass (leftSupport ∪ rightSupport) := by
  let leftMass := supportReciprocalMass leftSupport
  let rightMass := supportReciprocalMass rightSupport
  have leftNonnegative : 0 ≤ leftMass := by
    apply Finset.sum_nonneg
    intro prime primeMem
    positivity
  have rightNonnegative : 0 ≤ rightMass := by
    apply Finset.sum_nonneg
    intro prime primeMem
    positivity
  have productOne : leftMass * rightMass = 1 :=
    cycle_reciprocal_masses_mul_eq_one leftSupport rightSupport leftPrime rightPrime
      leftCrossMatch rightCrossMatch
  have sumAtLeastTwo : 2 ≤ leftMass + rightMass := by
    nlinarith [sq_nonneg (leftMass - rightMass)]
  have unionMass :
      supportReciprocalMass (leftSupport ∪ rightSupport) = leftMass + rightMass := by
    rw [supportReciprocalMass, Finset.sum_union disjoint]
    rfl
  rw [unionMass]
  exact sumAtLeastTwo

/-- Reduced-fraction rigidity in the direction needed by the original Erdős
#307 formulation: reciprocal product one forces the two arithmetic-derivative
cross-matches. -/
theorem reciprocal_product_one_implies_crossmatches
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (reciprocalProduct :
      supportReciprocalMass leftSupport * supportReciprocalMass rightSupport = 1) :
    cofactorSum leftSupport = supportProduct rightSupport ∧
      cofactorSum rightSupport = supportProduct leftSupport := by
  have rationalProduct :
      ((cofactorSum leftSupport : ℕ) : ℚ) * cofactorSum rightSupport =
        ((supportProduct leftSupport : ℕ) : ℚ) * supportProduct rightSupport := by
    calc
      ((cofactorSum leftSupport : ℕ) : ℚ) * cofactorSum rightSupport =
          (supportReciprocalMass leftSupport * supportProduct leftSupport) *
            (supportReciprocalMass rightSupport * supportProduct rightSupport) := by
              rw [reciprocal_mass_mul_support_product leftSupport leftPrime,
                reciprocal_mass_mul_support_product rightSupport rightPrime]
      _ = (supportReciprocalMass leftSupport * supportReciprocalMass rightSupport) *
            ((supportProduct leftSupport : ℕ) * supportProduct rightSupport) := by ring
      _ = ((supportProduct leftSupport : ℕ) : ℚ) * supportProduct rightSupport := by
            rw [reciprocalProduct]
            ring
  have naturalProduct :
      cofactorSum leftSupport * cofactorSum rightSupport =
        supportProduct leftSupport * supportProduct rightSupport := by
    exact_mod_cast rationalProduct
  have leftReduced := cofactor_sum_coprime_support_product leftSupport leftPrime
  have rightReduced := cofactor_sum_coprime_support_product rightSupport rightPrime
  have leftCofactorDvdRightProduct :
      cofactorSum leftSupport ∣ supportProduct rightSupport := by
    apply (leftReduced.dvd_mul_right).mp
    rw [mul_comm, ← naturalProduct]
    exact dvd_mul_right _ _
  have rightProductDvdLeftCofactor :
      supportProduct rightSupport ∣ cofactorSum leftSupport := by
    apply (rightReduced.symm.dvd_mul_right).mp
    have divisibility : supportProduct rightSupport ∣
        cofactorSum leftSupport * cofactorSum rightSupport := by
      rw [naturalProduct]
      exact dvd_mul_left _ _
    simpa [mul_comm] using divisibility
  have leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport :=
    Nat.dvd_antisymm leftCofactorDvdRightProduct rightProductDvdLeftCofactor
  have rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport := by
    have rightProductPositive : 0 < supportProduct rightSupport :=
      support_product_pos rightSupport fun prime primeMem => (rightPrime prime primeMem).pos
    apply Nat.mul_left_cancel rightProductPositive
    simpa [leftCrossMatch, mul_comm] using naturalProduct
  exact ⟨leftCrossMatch, rightCrossMatch⟩

/-- The same reduced-fraction rigidity also makes the two prime supports
disjoint, recovering the complete squarefree two-cycle reduction. -/
theorem reciprocal_product_one_implies_disjoint_cycle
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (reciprocalProduct :
      supportReciprocalMass leftSupport * supportReciprocalMass rightSupport = 1) :
    Disjoint leftSupport rightSupport ∧
      cofactorSum leftSupport = supportProduct rightSupport ∧
      cofactorSum rightSupport = supportProduct leftSupport := by
  rcases reciprocal_product_one_implies_crossmatches leftSupport rightSupport
    leftPrime rightPrime reciprocalProduct with ⟨leftCrossMatch, rightCrossMatch⟩
  have leftReduced := cofactor_sum_coprime_support_product leftSupport leftPrime
  have disjoint : Disjoint leftSupport rightSupport := by
    apply Finset.disjoint_left.mpr
    intro prime primeLeft primeRight
    have primeDvdLeftProduct : prime ∣ supportProduct leftSupport := by
      simp only [supportProduct]
      exact Finset.dvd_prod_of_mem (fun value => value) primeLeft
    have primeDvdRightProduct : prime ∣ supportProduct rightSupport := by
      simp only [supportProduct]
      exact Finset.dvd_prod_of_mem (fun value => value) primeRight
    have primeDvdLeftCofactor : prime ∣ cofactorSum leftSupport := by
      rwa [leftCrossMatch]
    exact (Nat.not_coprime_of_dvd_of_dvd (leftPrime prime primeLeft).one_lt
      primeDvdLeftCofactor primeDvdLeftProduct) leftReduced
  exact ⟨disjoint, leftCrossMatch, rightCrossMatch⟩

/-- The squarefree cofactor sum divided by the support product is exactly the
sum of the reciprocals of the support elements. -/
theorem cofactor_sum_div_support_product
    (support : Finset ℕ)
    (allPositive : ∀ value ∈ support, 0 < value) :
    ((cofactorSum support : ℕ) : ℚ) / supportProduct support =
      supportReciprocalMass support := by
  classical
  simp only [cofactorSum, Nat.cast_sum, Finset.sum_div, supportReciprocalMass]
  apply Finset.sum_congr rfl
  intro prime primeMem
  have productIdentity :
      supportProduct (support.erase prime) * prime = supportProduct support := by
    simpa only [supportProduct] using
      Finset.prod_erase_mul support (fun value => value) primeMem
  have erasedPositive : 0 < supportProduct (support.erase prime) :=
    support_product_pos _ (fun value valueMem =>
      allPositive value (Finset.mem_of_mem_erase valueMem))
  have primePositive : 0 < prime := allPositive prime primeMem
  rw [← productIdentity]
  rw [Nat.cast_mul]
  have erasedNonzero :
      ((supportProduct (support.erase prime) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast erasedPositive.ne'
  have primeNonzero : (prime : ℚ) ≠ 0 := by
    exact_mod_cast primePositive.ne'
  field_simp [erasedNonzero, primeNonzero]

/-- Exchange principle for extremal finite-set sums. If two finite sets have
the same size, every element used only by `source` has weight at most a
threshold, and every element used only by `target` has weight at least that
threshold, then `target` has at least as much total weight. -/
theorem sum_le_sum_of_card_eq_of_exchange_bound
    {α : Type*} [DecidableEq α]
    (source target : Finset α) (weight : α → ℚ) (threshold : ℚ)
    (sameCard : source.card = target.card)
    (sourceOnly : ∀ value ∈ source \ target, weight value ≤ threshold)
    (targetOnly : ∀ value ∈ target \ source, threshold ≤ weight value) :
    ∑ value ∈ source, weight value ≤ ∑ value ∈ target, weight value := by
  calc
    _ = ∑ value ∈ source ∩ target, weight value +
        ∑ value ∈ source \ target, weight value := by
          rw [Finset.sum_inter_add_sum_sdiff]
    _ ≤ ∑ value ∈ source ∩ target, weight value +
        (source \ target).card • threshold := by
          gcongr
          exact Finset.sum_le_card_nsmul _ _ _ sourceOnly
    _ = ∑ value ∈ target ∩ source, weight value +
        (target \ source).card • threshold := by
          rw [Finset.inter_comm, Finset.card_sdiff_comm sameCard]
    _ ≤ ∑ value ∈ target ∩ source, weight value +
        ∑ value ∈ target \ source, weight value := by
          gcongr
          exact Finset.card_nsmul_le_sum _ _ _ targetOnly
    _ = _ := by
          rw [Finset.sum_inter_add_sum_sdiff]

/-- Unequal-cardinality version of the exchange principle. Nonnegative
threshold weight lets the larger target absorb any unmatched extra elements. -/
theorem sum_le_sum_of_card_le_of_exchange_bound
    {α : Type*} [DecidableEq α]
    (source target : Finset α) (weight : α → ℚ) (threshold : ℚ)
    (cardLe : source.card ≤ target.card)
    (thresholdNonnegative : 0 ≤ threshold)
    (sourceOnly : ∀ value ∈ source \ target, weight value ≤ threshold)
    (targetOnly : ∀ value ∈ target \ source, threshold ≤ weight value) :
    ∑ value ∈ source, weight value ≤ ∑ value ∈ target, weight value := by
  have differenceCardLe : (source \ target).card ≤ (target \ source).card :=
    (Finset.card_sdiff_le_card_sdiff_iff).mpr cardLe
  calc
    _ = ∑ value ∈ source ∩ target, weight value +
        ∑ value ∈ source \ target, weight value := by
          rw [Finset.sum_inter_add_sum_sdiff]
    _ ≤ ∑ value ∈ source ∩ target, weight value +
        (source \ target).card • threshold := by
          gcongr
          exact Finset.sum_le_card_nsmul _ _ _ sourceOnly
    _ ≤ ∑ value ∈ target ∩ source, weight value +
        (target \ source).card • threshold := by
          rw [Finset.inter_comm]
          gcongr
    _ ≤ ∑ value ∈ target ∩ source, weight value +
        ∑ value ∈ target \ source, weight value := by
          gcongr
          exact Finset.card_nsmul_le_sum _ _ _ targetOnly
    _ = _ := by
          rw [Finset.sum_inter_add_sum_sdiff]

/-- Reindex a finite sum by the increasing enumeration of a finset. -/
theorem orderEmb_sum {M : Type*} [AddCommMonoid M]
    (support : Finset ℕ) (f : ℕ → M) :
    ∑ value ∈ support, f value =
      ∑ index : Fin support.card, f (support.orderEmbOfFin rfl index) := by
  have imageEq :
      Finset.univ.image (support.orderEmbOfFin rfl) = support := by
    apply Finset.eq_of_subset_of_card_le
    · intro value valueMem
      rw [Finset.mem_image] at valueMem
      obtain ⟨index, _, rfl⟩ := valueMem
      exact Finset.orderEmbOfFin_mem support rfl index
    · rw [Finset.card_image_of_injective _ (support.orderEmbOfFin rfl).injective,
        Finset.card_univ, Fintype.card_fin]
  conv_lhs => rw [← imageEq]
  rw [Finset.sum_image
    (fun left _ right _ equality => (support.orderEmbOfFin rfl).injective equality)]

/-- If `preferred` is an initial segment relative to `actual`, then replacing
the preferred elements by the actual ones cannot increase reciprocal mass.
The hypothesis only compares the two symmetric differences, so the lemma is
independent of any particular prime enumeration. -/
theorem reciprocal_mass_le_of_initial_segment
    (actual preferred : Finset ℕ)
    (sameCard : actual.card = preferred.card)
    (preferredPositive : ∀ value ∈ preferred, 0 < value)
    (separated : ∀ preferredValue ∈ preferred \ actual,
      ∀ actualValue ∈ actual \ preferred, preferredValue ≤ actualValue) :
    supportReciprocalMass actual ≤ supportReciprocalMass preferred := by
  classical
  by_cases noPreferredOnly : preferred \ actual = ∅
  · have preferredSubset : preferred ⊆ actual :=
      Finset.sdiff_eq_empty_iff_subset.mp noPreferredOnly
    have preferredEq : preferred = actual :=
      Finset.eq_of_subset_of_card_le preferredSubset (by omega)
    simp [preferredEq]
  · have preferredOnlyNonempty : (preferred \ actual).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr noPreferredOnly
    let pivot := (preferred \ actual).max' preferredOnlyNonempty
    have pivotMem : pivot ∈ preferred \ actual :=
      Finset.max'_mem _ preferredOnlyNonempty
    apply sum_le_sum_of_card_eq_of_exchange_bound actual preferred
      (fun value => (1 : ℚ) / value) ((1 : ℚ) / pivot) sameCard
    · intro actualValue actualValueMem
      apply one_div_le_one_div_of_le
      · exact_mod_cast preferredPositive pivot (Finset.mem_sdiff.mp pivotMem).1
      · exact_mod_cast separated pivot pivotMem actualValue actualValueMem
    · intro preferredValue preferredValueMem
      apply one_div_le_one_div_of_le
      · exact_mod_cast preferredPositive preferredValue
          (Finset.mem_sdiff.mp preferredValueMem).1
      · exact_mod_cast Finset.le_max' (preferred \ actual) preferredValue preferredValueMem

/-- Exact reciprocal mass of a finite set of positive integers. -/
def reciprocalMassFinset (values : Finset ℕ) : ℚ :=
  ∑ value ∈ values, (1 : ℚ) / value

/-- Early primes whose omission makes even the extremal 1412-support too light. -/
def forcedByMass : List ℕ :=
  let base := oddPrimes.take 1412
  let baseMass := reciprocalMass base
  let replacement := oddPrimes[1412]!
  base.filter fun omitted =>
    baseMass - (1 : ℚ) / omitted + (1 : ℚ) / replacement < 2

/-- The first 1413 odd primes, used as the extremal comparison set after one
forced prime is omitted. -/
def initial1413OddPrimes : Finset ℕ :=
  (oddPrimes.take 1413).toFinset

/-- Extremal support used to prove that reciprocal mass two requires at least
1412 odd primes. -/
def initial1411OddPrimes : Finset ℕ :=
  (oddPrimes.take 1411).toFinset

/-- The 1413rd odd prime, which is the extremal replacement denominator. -/
def replacementPrime : ℕ := oddPrimes[1412]!

/-- The 237 lightest possible tail denominators after the forced core. -/
def lightest237TailPrimes : Finset ℕ :=
  ((oddPrimes.drop 1174).take 237).toFinset

/-- One when `t` is a quadratic nonresidue modulo the prime `ell`, zero otherwise. -/
def qrCoefficient (ell t : ℕ) : ZMod 2 :=
  if jacobiSym (t : ℤ) ell = -1 then 1 else 0

def jacobiSignBit (value : ℤ) : ZMod 2 :=
  if value = -1 then 1 else 0

theorem finset_product_sign_and_bit
    (support : Finset ℕ) (value : ℕ → ℤ)
    (signs : ∀ prime ∈ support, value prime = 1 ∨ value prime = -1) :
    ((∏ prime ∈ support, value prime) = 1 ∨
      (∏ prime ∈ support, value prime) = -1) ∧
      jacobiSignBit (∏ prime ∈ support, value prime) =
        ∑ prime ∈ support, jacobiSignBit (value prime) := by
  classical
  induction support using Finset.induction_on with
  | empty => simp [jacobiSignBit]
  | @insert prime support primeNotMem inductionHyp =>
      have primeSign := signs prime (by simp)
      have remainingSigns : ∀ otherPrime ∈ support,
          value otherPrime = 1 ∨ value otherPrime = -1 := by
        intro otherPrime otherPrimeMem
        exact signs otherPrime (by simp [otherPrimeMem])
      obtain ⟨productSign, bitSum⟩ := inductionHyp remainingSigns
      rcases primeSign with primeOne | primeNegOne
      · rcases productSign with productOne | productNegOne
        · constructor
          · left
            simp [primeNotMem, primeOne, productOne]
          · rw [Finset.prod_insert primeNotMem, Finset.sum_insert primeNotMem,
              ← bitSum, primeOne, productOne]
            decide
        · constructor
          · right
            simp [primeNotMem, primeOne, productNegOne]
          · rw [Finset.prod_insert primeNotMem, Finset.sum_insert primeNotMem,
              ← bitSum, primeOne, productNegOne]
            decide
      · rcases productSign with productOne | productNegOne
        · constructor
          · right
            simp [primeNotMem, primeNegOne, productOne]
          · rw [Finset.prod_insert primeNotMem, Finset.sum_insert primeNotMem,
              ← bitSum, primeNegOne, productOne]
            decide
        · constructor
          · left
            simp [primeNotMem, primeNegOne, productNegOne]
          · rw [Finset.prod_insert primeNotMem, Finset.sum_insert primeNotMem,
              ← bitSum, primeNegOne, productNegOne]
            decide

theorem jacobi_support_product (support : Finset ℕ) (ell : ℕ) :
    jacobiSym (supportProduct support : ℤ) ell =
      ∏ prime ∈ support, jacobiSym (prime : ℤ) ell := by
  classical
  induction support using Finset.induction_on with
  | empty => simp [supportProduct]
  | @insert prime support primeNotMem inductionHyp =>
      simp only [supportProduct, Finset.prod_insert primeNotMem, Int.natCast_mul]
      have inductionHyp' :
          jacobiSym ((∏ value ∈ support, value : ℕ) : ℤ) ell =
            ∏ value ∈ support, jacobiSym (value : ℤ) ell := by
        simpa only [supportProduct] using inductionHyp
      rw [jacobiSym.mul_left, inductionHyp']

/-- For a set of primes distinct from a prime modulus, a square support
product has even quadratic-nonresidue parity. -/
theorem square_support_product_implies_qr_parity
    (support : Finset ℕ) (ell : ℕ)
    (ellPrime : ell.Prime)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (ellNotMem : ell ∉ support)
    (square : IsSquare (((supportProduct support : ℕ) : ZMod ell))) :
    ∑ prime ∈ support, qrCoefficient ell prime = 0 := by
  letI : Fact ell.Prime := ⟨ellPrime⟩
  have signs : ∀ prime ∈ support,
      jacobiSym (prime : ℤ) ell = 1 ∨ jacobiSym (prime : ℤ) ell = -1 := by
    intro prime primeMem
    have primeNe : prime ≠ ell := fun primeEq => ellNotMem (primeEq ▸ primeMem)
    have coprime : Nat.Coprime prime ell :=
      (Nat.coprime_primes (supportPrime prime primeMem) ellPrime).mpr primeNe
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd_eq_natAbs] using coprime
  have productData := finset_product_sign_and_bit support
    (fun prime => jacobiSym (prime : ℤ) ell) signs
  have notNegative : jacobiSym (supportProduct support : ℤ) ell ≠ -1 := by
    intro symbolNegative
    have nonsquare : ¬IsSquare (((supportProduct support : ℤ) : ZMod ell)) :=
      (ZMod.nonsquare_iff_jacobiSym_eq_neg_one).mp symbolNegative
    exact nonsquare (by simpa using square)
  have symbolProductOne :
      (∏ prime ∈ support, jacobiSym (prime : ℤ) ell) = 1 := by
    rcases productData.1 with productOne | productNegative
    · exact productOne
    · exfalso
      apply notNegative
      rw [jacobi_support_product]
      exact productNegative
  have bitZero :
      ∑ prime ∈ support, jacobiSignBit (jacobiSym (prime : ℤ) ell) = 0 := by
    rw [← productData.2, symbolProductOne]
    simp [jacobiSignBit]
  simpa [qrCoefficient, jacobiSignBit] using bitZero

/-- The two cycle cross-matches imply the split-free QR parity equation at
every prime of the union support. -/
theorem cycle_union_qr_parity
    (leftSupport rightSupport : Finset ℕ) (ell : ℕ)
    (ellMem : ell ∈ leftSupport ∪ rightSupport)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (disjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport) :
    ∑ prime ∈ (leftSupport ∪ rightSupport).erase ell,
      qrCoefficient ell prime = 0 := by
  have unionPrime : ∀ prime ∈ leftSupport ∪ rightSupport, prime.Prime := by
    intro prime primeMem
    rcases Finset.mem_union.mp primeMem with primeMemLeft | primeMemRight
    · exact leftPrime prime primeMemLeft
    · exact rightPrime prime primeMemRight
  apply square_support_product_implies_qr_parity
  · exact unionPrime ell ellMem
  · intro prime primeMem
    exact unionPrime prime (Finset.mem_of_mem_erase primeMem)
  · simp
  · exact cycle_union_cofactor_is_square leftSupport rightSupport ell ellMem disjoint
      leftCrossMatch rightCrossMatch

/-- The parity contributed by the other forced primes at `ell`. -/
def qrRightHandSide (ell : ℕ) : ZMod 2 :=
  ∑ prime ∈ forcedCore.toFinset.erase ell, qrCoefficient ell prime

/-- Forced-prime equations whose XOR is the contradiction `0 = 1`. -/
def certificate : List ℕ := [
  5, 7, 11, 13, 19, 37, 53, 59, 73, 97, 103, 109, 113, 127, 131, 149, 151,
  167, 181, 191, 193, 197, 211, 223, 233, 241, 251, 263, 283, 317, 331, 337,
  347, 349, 409, 433, 449, 461, 463, 467, 479, 487, 503, 509, 541, 547, 569,
  593, 599, 613, 617, 631, 643, 647, 661, 673, 683, 691, 727, 761, 773, 797,
  811, 821, 823, 827, 839, 853, 857, 881, 887, 937, 941, 953, 977, 991, 1019,
  1021, 1031, 1039, 1049, 1087, 1097, 1103, 1109, 1117, 1123, 1153, 1187,
  1201, 1217, 1229, 1259, 1277, 1303, 1321, 1327, 1381, 1409, 1427, 1429,
  1453, 1459, 1481, 1483, 1489, 1511, 1523, 1531, 1549, 1571, 1579, 1597,
  1601, 1619, 1627, 1637, 1669, 1699, 1721, 1723, 1753, 1759, 1801, 1811,
  1861, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973,
  1987, 1993, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2087, 2089,
  2099, 2111, 2131, 2137, 2141, 2179, 2203, 2207, 2237, 2239, 2243, 2269,
  2281, 2287, 2293, 2309, 2311, 2333, 2341, 2347, 2357, 2371, 2377, 2383,
  2393, 2399, 2423, 2447, 2459, 2467, 2477, 2503, 2539, 2551, 2557, 2591,
  2617, 2621, 2647, 2659, 2663, 2677, 2687, 2689, 2693, 2699, 2707, 2711,
  2731, 2753, 2767, 2791, 2797, 2803, 2833, 2861, 2897, 2917, 2927, 2963,
  2969, 2999, 3001, 3011, 3019, 3049, 3079, 3083, 3089, 3109, 3121, 3137,
  3167, 3169, 3181, 3187, 3191, 3203, 3253, 3257, 3259, 3271, 3301, 3331,
  3343, 3359, 3371, 3373, 3389, 3391, 3433, 3461, 3467, 3469, 3499, 3511,
  3529, 3539, 3547, 3559, 3571, 3623, 3643, 3659, 3671, 3677, 3701, 3709,
  3727, 3739, 3761, 3779, 3821, 3823, 3847, 3863, 3877, 3881, 3889, 3907,
  3917, 3919, 3923, 3931, 3943, 4013, 4021, 4027, 4051, 4079, 4091, 4099,
  4111, 4127, 4153, 4159, 4219, 4229, 4243, 4259, 4261, 4271, 4289, 4297,
  4327, 4339, 4357, 4363, 4391, 4397, 4421, 4447, 4463, 4481, 4483, 4493,
  4507, 4519, 4547, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4663,
  4673, 4691, 4703, 4729, 4733, 4751, 4783, 4787, 4793
]

/-- The generated prime lists have the claimed finite shape. -/
theorem finite_shape :
    forcedCore.length = 1174 ∧
      forcedCore.getLast? = some 9479 ∧
      optionalPool.length = 643 ∧
      optionalPool.head? = some 9491 ∧
      optionalPool.getLast? = some 15583 := by
  native_decide

/-- Exact arithmetic behind the mass-forced core and finite tail cutoff. -/
theorem exact_mass_data :
    reciprocalMass (oddPrimes.take 1411) < 2 ∧
      2 < reciprocalMass (oddPrimes.take 1412) ∧
      forcedByMass = forcedCore ∧
      (2 - reciprocalMass (oddPrimes.take 1411) ≤ (1 : ℚ) / 15592) ∧
      ((1 : ℚ) / 15593 < 2 - reciprocalMass (oddPrimes.take 1411)) := by
  native_decide

/-- Finite facts used to lift the exact mass endpoints to arbitrary sets of
1412 odd primes. The bounded universal clauses certify completeness of the
generated prime lists below the two relevant cutoffs. -/
theorem extremal_prime_data :
    replacementPrime = 11801 ∧
      initial1413OddPrimes.card = 1413 ∧
      (∀ ell ∈ forcedCore,
        (initial1413OddPrimes.erase ell).card = 1412 ∧
          reciprocalMassFinset (initial1413OddPrimes.erase ell) < 2) ∧
      (∀ prime ∈ Finset.range replacementPrime,
        prime.Prime → prime ≠ 2 → prime ∈ initial1413OddPrimes) ∧
      (∀ prime ∈ initial1413OddPrimes, prime.Prime ∧ 0 < prime) ∧
      (∀ prime ∈ initial1413OddPrimes, prime ≤ replacementPrime) ∧
      lightest237TailPrimes.card = 237 ∧
      (∀ prime ∈ Finset.range 11784,
        prime.Prime → prime ≠ 2 → prime ∉ forcedCore.toFinset →
          prime ∈ lightest237TailPrimes) ∧
      (∀ prime ∈ lightest237TailPrimes, prime ≤ 11783) ∧
      (reciprocalMassFinset forcedCore.toFinset +
        reciprocalMassFinset lightest237TailPrimes + (1 : ℚ) / 15593 < 2) ∧
      (∀ prime ∈ Finset.range 15593,
        prime.Prime → prime ≠ 2 → prime ∉ forcedCore.toFinset →
          prime ∈ optionalPool.toFinset) := by
  native_decide

/-- Every generated comparison set consists of primes. This theorem keeps the
finite primality computation separate from the abstract exchange argument. -/
theorem generated_comparison_sets_are_prime :
    (∀ prime ∈ initial1413OddPrimes, prime.Prime) ∧
      (∀ prime ∈ forcedCore.toFinset, prime.Prime) ∧
      (∀ prime ∈ lightest237TailPrimes, prime.Prime) ∧
      (∀ prime ∈ optionalPool.toFinset, prime.Prime) := by
  native_decide

/-- Exact cardinalities and disjointness needed by the abstract set
decompositions. -/
theorem extremal_set_shape :
    forcedCore.toFinset.card = 1174 ∧
      lightest237TailPrimes.card = 237 ∧
      Disjoint forcedCore.toFinset lightest237TailPrimes := by
  native_decide

/-- Finite data for the base 1412 lower bound: the first 1411 odd primes are
the unique reciprocal-mass maximizers at that cardinality threshold. -/
theorem lower_bound_extremal_data :
    initial1411OddPrimes.card = 1411 ∧
      supportReciprocalMass initial1411OddPrimes < 2 ∧
      (∀ prime ∈ initial1411OddPrimes, prime.Prime ∧ 0 < prime ∧ prime ≤ 11783) ∧
      (∀ prime ∈ Finset.range 11784,
        prime.Prime → prime ≠ 2 → prime ∈ initial1411OddPrimes) := by
  native_decide

theorem forced_core_card_and_bound :
    forcedCore.toFinset.card = 1174 ∧
      ∀ prime ∈ forcedCore.toFinset, prime ≤ 9479 := by
  native_decide

/-- At reciprocal mass at least two, every 1412-element odd-prime support
contains the 1174-prime forced core. -/
theorem mass_forces_core
    (support : Finset ℕ)
    (supportCard : support.card = 1412)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2)
    (massAtLeastTwo : 2 ≤ supportReciprocalMass support) :
    forcedCore.toFinset ⊆ support := by
  intro ell ellCore
  by_contra ellNotSupport
  have ellCoreList : ell ∈ forcedCore := by simpa using ellCore
  rcases extremal_prime_data with
    ⟨replacementValue, initialCard, omittedData, belowReplacementComplete,
      initialPrimePositive, initialBounded, _tailCard, _belowTailComplete, _tailBounded,
      _tailMassBound, _optionalComplete⟩
  have preferredData := omittedData ell ellCoreList
  let preferred := initial1413OddPrimes.erase ell
  have massUpper :
      supportReciprocalMass support ≤ supportReciprocalMass preferred := by
    apply reciprocal_mass_le_of_initial_segment support preferred
    · simpa [preferred] using supportCard.trans preferredData.1.symm
    · intro value valuePreferred
      have valueInitial : value ∈ initial1413OddPrimes :=
        Finset.mem_of_mem_erase valuePreferred
      exact (initialPrimePositive value valueInitial).2
    · intro preferredValue preferredOnly actualValue actualOnly
      have preferredInitial : preferredValue ∈ initial1413OddPrimes :=
        Finset.mem_of_mem_erase (Finset.mem_sdiff.mp preferredOnly).1
      have preferredLe : preferredValue ≤ replacementPrime :=
        initialBounded preferredValue preferredInitial
      have replacementLe : replacementPrime ≤ actualValue := by
        by_contra actualBelow
        have actualInRange : actualValue ∈ Finset.range replacementPrime := by
          simpa using actualBelow
        have actualInitial : actualValue ∈ initial1413OddPrimes :=
          belowReplacementComplete actualValue actualInRange
            (supportPrime actualValue (Finset.mem_sdiff.mp actualOnly).1)
            (supportAvoidsTwo actualValue (Finset.mem_sdiff.mp actualOnly).1)
        have actualNeEll : actualValue ≠ ell := by
          intro actualEq
          subst actualValue
          exact ellNotSupport (Finset.mem_sdiff.mp actualOnly).1
        have actualPreferred : actualValue ∈ preferred := by
          exact Finset.mem_erase.mpr ⟨actualNeEll, actualInitial⟩
        exact (Finset.mem_sdiff.mp actualOnly).2 actualPreferred
      exact preferredLe.trans replacementLe
  have preferredMassBelow : supportReciprocalMass preferred < 2 := by
    simpa [supportReciprocalMass, reciprocalMassFinset, preferred] using preferredData.2
  exact (not_lt_of_ge massAtLeastTwo) (massUpper.trans_lt preferredMassBelow)

/-- The same mass hypothesis bounds every support prime by 15592 once the
forced core has been established. -/
theorem mass_bounds_support_by_15592
    (support : Finset ℕ)
    (supportCard : support.card = 1412)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2)
    (massAtLeastTwo : 2 ≤ supportReciprocalMass support) :
    ∀ prime ∈ support, prime ≤ 15592 := by
  have coreSubset := mass_forces_core support supportCard supportPrime
    supportAvoidsTwo massAtLeastTwo
  rcases extremal_prime_data with
    ⟨_replacementValue, _initialCard, _omittedData, _belowReplacementComplete,
      _initialPrimePositive, _initialBounded, lightTailCard, belowLightTailComplete,
      lightTailBounded, lightTailMassBound, _optionalComplete⟩
  intro q qSupport
  by_contra qTooLarge
  have qLarge : 15592 < q := by omega
  have qNotCore : q ∉ forcedCore.toFinset := by
    intro qCore
    have qSmall := forced_core_card_and_bound.2 q qCore
    omega
  let tail := support \ forcedCore.toFinset
  have qTail : q ∈ tail := Finset.mem_sdiff.mpr ⟨qSupport, qNotCore⟩
  let remainingTail := tail.erase q
  have tailCard : tail.card = 238 := by
    simp only [tail]
    rw [Finset.card_sdiff_of_subset coreSubset, supportCard,
      forced_core_card_and_bound.1]
  have remainingTailCard : remainingTail.card = 237 := by
    simp only [remainingTail]
    rw [Finset.card_erase_of_mem qTail, tailCard]
  have remainingMassUpper :
      supportReciprocalMass remainingTail ≤
        supportReciprocalMass lightest237TailPrimes := by
    apply reciprocal_mass_le_of_initial_segment remainingTail lightest237TailPrimes
    · exact remainingTailCard.trans lightTailCard.symm
    · intro value valueLight
      exact (generated_comparison_sets_are_prime.2.2.1 value valueLight).pos
    · intro lightValue lightOnly actualValue actualOnly
      have lightMem : lightValue ∈ lightest237TailPrimes :=
        (Finset.mem_sdiff.mp lightOnly).1
      have lightLe : lightValue ≤ 11783 := lightTailBounded lightValue lightMem
      have actualGe : 11783 ≤ actualValue := by
        by_contra actualBelow
        have actualRemaining : actualValue ∈ remainingTail :=
          (Finset.mem_sdiff.mp actualOnly).1
        have actualTail : actualValue ∈ tail :=
          Finset.mem_of_mem_erase actualRemaining
        have actualSupport : actualValue ∈ support :=
          (Finset.mem_sdiff.mp actualTail).1
        have actualNotCore : actualValue ∉ forcedCore.toFinset :=
          (Finset.mem_sdiff.mp actualTail).2
        have actualInRange : actualValue ∈ Finset.range 11784 := by
          simp only [Finset.mem_range]
          omega
        have actualLight : actualValue ∈ lightest237TailPrimes :=
          belowLightTailComplete actualValue actualInRange
            (supportPrime actualValue actualSupport)
            (supportAvoidsTwo actualValue actualSupport) actualNotCore
        exact (Finset.mem_sdiff.mp actualOnly).2 actualLight
      exact lightLe.trans actualGe
  have coreTailDisjoint : Disjoint forcedCore.toFinset tail := by
    apply Finset.disjoint_left.mpr
    intro value valueCore valueTail
    exact (Finset.mem_sdiff.mp valueTail).2 valueCore
  have supportDecomposition : forcedCore.toFinset ∪ tail = support := by
    exact Finset.union_sdiff_of_subset coreSubset
  have supportMassDecomposition :
      supportReciprocalMass support =
        supportReciprocalMass forcedCore.toFinset + supportReciprocalMass tail := by
    change (∑ value ∈ support, (1 : ℚ) / value) =
      (∑ value ∈ forcedCore.toFinset, (1 : ℚ) / value) +
        ∑ value ∈ tail, (1 : ℚ) / value
    rw [← supportDecomposition, Finset.sum_union coreTailDisjoint]
  have tailMassDecomposition :
      supportReciprocalMass tail =
        supportReciprocalMass remainingTail + (1 : ℚ) / q := by
    change (∑ value ∈ tail, (1 : ℚ) / value) =
      (∑ value ∈ remainingTail, (1 : ℚ) / value) + (1 : ℚ) / q
    simpa only [remainingTail] using
      (Finset.sum_erase_add tail (fun value => (1 : ℚ) / value) qTail).symm
  have qReciprocalBound : (1 : ℚ) / q ≤ (1 : ℚ) / 15593 := by
    apply one_div_le_one_div_of_le
    · norm_num
    · exact_mod_cast (show 15593 ≤ q by omega)
  have supportMassBelow : supportReciprocalMass support < 2 := by
    calc
      supportReciprocalMass support =
          supportReciprocalMass forcedCore.toFinset +
            supportReciprocalMass remainingTail + (1 : ℚ) / q := by
        rw [supportMassDecomposition, tailMassDecomposition]
        ring
      _ ≤ supportReciprocalMass forcedCore.toFinset +
            supportReciprocalMass lightest237TailPrimes + (1 : ℚ) / 15593 := by
        gcongr
      _ < 2 := by
        simpa [supportReciprocalMass, reciprocalMassFinset] using lightTailMassBound
  exact (not_lt_of_ge massAtLeastTwo) supportMassBelow

/-- Any 1412-element set of odd primes with reciprocal mass at least two must
contain the entire 1174-prime forced core. This is the first previously
informal extremal-set bridge. -/
theorem forced_core_subset_of_card_and_mass
    (support : Finset ℕ)
    (supportCard : support.card = 1412)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportOdd : ∀ prime ∈ support, Odd prime)
    (massLowerBound : 2 ≤ supportReciprocalMass support) :
    forcedCore.toFinset ⊆ support := by
  classical
  rcases extremal_prime_data with
    ⟨replacementValue, _initialCard, omittedCoreData, smallPrimeComplete,
      initialPrime, initialBound, _tailCard, _smallTailComplete, _tailBound,
      _massCutoff, _optionalComplete⟩
  intro ell ellCore
  have ellCoreList : ell ∈ forcedCore := by simpa using ellCore
  by_contra ellNotSupport
  let preferred := initial1413OddPrimes.erase ell
  have preferredCard : preferred.card = 1412 :=
    (omittedCoreData ell ellCoreList).1
  have preferredMassLt : supportReciprocalMass preferred < 2 := by
    simpa [preferred, supportReciprocalMass, reciprocalMassFinset] using
      (omittedCoreData ell ellCoreList).2
  have preferredPositive : ∀ value ∈ preferred, 0 < value := by
    intro value valueMem
    exact (initialPrime value (Finset.mem_of_mem_erase valueMem)).2
  have separated : ∀ preferredValue ∈ preferred \ support,
      ∀ actualValue ∈ support \ preferred, preferredValue ≤ actualValue := by
    intro preferredValue preferredValueMem actualValue actualValueMem
    have preferredValueInitial : preferredValue ∈ initial1413OddPrimes :=
      Finset.mem_of_mem_erase (Finset.mem_sdiff.mp preferredValueMem).1
    have preferredValueLe : preferredValue ≤ replacementPrime :=
      initialBound preferredValue preferredValueInitial
    have actualValueSupport : actualValue ∈ support :=
      (Finset.mem_sdiff.mp actualValueMem).1
    have actualValueNotPreferred : actualValue ∉ preferred :=
      (Finset.mem_sdiff.mp actualValueMem).2
    have replacementLe : replacementPrime ≤ actualValue := by
      by_contra replacementNotLe
      have actualValueLt : actualValue < replacementPrime :=
        Nat.lt_of_not_ge replacementNotLe
      have actualValueInitial : actualValue ∈ initial1413OddPrimes :=
        smallPrimeComplete actualValue (Finset.mem_range.mpr actualValueLt)
          (supportPrime actualValue actualValueSupport)
          (by
            intro actualValueTwo
            subst actualValue
            have twoOdd : Odd 2 := supportOdd 2 actualValueSupport
            norm_num [Odd] at twoOdd)
      have actualValueEqEll : actualValue = ell := by
        by_contra actualValueNeEll
        exact actualValueNotPreferred
          (Finset.mem_erase.mpr ⟨actualValueNeEll, actualValueInitial⟩)
      subst actualValue
      exact ellNotSupport actualValueSupport
    exact preferredValueLe.trans replacementLe
  have massUpperBound : supportReciprocalMass support ≤
      supportReciprocalMass preferred := by
    apply reciprocal_mass_le_of_initial_segment support preferred
    · exact supportCard.trans preferredCard.symm
    · exact preferredPositive
    · exact separated
  linarith

/-- Under the same cardinality and mass hypotheses, every prime outside the
forced core lies in the finite optional pool. This formalizes the last-prime
tail cutoff rather than assuming it as a decomposition hypothesis. -/
theorem tail_subset_optional_pool_of_card_and_mass
    (support : Finset ℕ)
    (supportCard : support.card = 1412)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2)
    (massLowerBound : 2 ≤ supportReciprocalMass support) :
    support \ forcedCore.toFinset ⊆ optionalPool.toFinset := by
  classical
  have coreSubset : forcedCore.toFinset ⊆ support :=
    mass_forces_core support supportCard supportPrime supportAvoidsTwo massLowerBound
  have tailCard : (support \ forcedCore.toFinset).card = 238 := by
    rw [Finset.card_sdiff_of_subset coreSubset, supportCard, extremal_set_shape.1]
  rcases extremal_prime_data with
    ⟨_replacementValue, _initialCard, _omittedCoreData, _smallPrimeComplete,
      _initialPrime, _initialBound, comparisonCard, smallTailComplete,
      comparisonBound, massCutoff, optionalComplete⟩
  intro q qTail
  have qSupport : q ∈ support := (Finset.mem_sdiff.mp qTail).1
  have qNotCore : q ∉ forcedCore.toFinset := (Finset.mem_sdiff.mp qTail).2
  have qLe : q ≤ 15592 := by
    by_contra qNotLe
    have qLarge : 15593 ≤ q := by omega
    let remaining := (support \ forcedCore.toFinset).erase q
    have remainingCard : remaining.card = 237 := by
      rw [show remaining = (support \ forcedCore.toFinset).erase q from rfl,
        Finset.card_erase_of_mem qTail, tailCard]
    have remainingMassUpper : supportReciprocalMass remaining ≤
        supportReciprocalMass lightest237TailPrimes := by
      apply reciprocal_mass_le_of_initial_segment remaining lightest237TailPrimes
      · exact remainingCard.trans comparisonCard.symm
      · intro value valueComparison
        exact (generated_comparison_sets_are_prime.2.2.1 value valueComparison).pos
      · intro preferredValue preferredOnly actualValue actualOnly
        have preferredMem : preferredValue ∈ lightest237TailPrimes :=
          (Finset.mem_sdiff.mp preferredOnly).1
        have preferredLe : preferredValue ≤ 11783 :=
          comparisonBound preferredValue preferredMem
        have actualRemaining : actualValue ∈ remaining :=
          (Finset.mem_sdiff.mp actualOnly).1
        have actualTail : actualValue ∈ support \ forcedCore.toFinset :=
          Finset.mem_of_mem_erase actualRemaining
        have actualSupport : actualValue ∈ support :=
          (Finset.mem_sdiff.mp actualTail).1
        have actualNotCore : actualValue ∉ forcedCore.toFinset :=
          (Finset.mem_sdiff.mp actualTail).2
        have actualLeLower : 11783 ≤ actualValue := by
          by_contra actualTooSmall
          have actualRange : actualValue ∈ Finset.range 11784 := by
            rw [Finset.mem_range]
            omega
          have actualComparison : actualValue ∈ lightest237TailPrimes :=
            smallTailComplete actualValue actualRange
              (supportPrime actualValue actualSupport)
              (supportAvoidsTwo actualValue actualSupport) actualNotCore
          exact (Finset.mem_sdiff.mp actualOnly).2 actualComparison
        exact preferredLe.trans actualLeLower
    have qReciprocalUpper : (1 : ℚ) / q ≤ (1 : ℚ) / 15593 := by
      apply one_div_le_one_div_of_le
      · norm_num
      · exact_mod_cast qLarge
    have supportDecomposition :
        forcedCore.toFinset ∪ (support \ forcedCore.toFinset) = support :=
      Finset.union_sdiff_of_subset coreSubset
    have tailDecomposition :
        insert q remaining = support \ forcedCore.toFinset := by
      simpa [remaining] using Finset.insert_erase qTail
    have massDecomposition : supportReciprocalMass support =
        supportReciprocalMass forcedCore.toFinset +
          ((1 : ℚ) / q + supportReciprocalMass remaining) := by
      rw [← supportDecomposition, supportReciprocalMass,
        Finset.sum_union (Finset.sdiff_disjoint.symm)]
      rw [← tailDecomposition, Finset.sum_insert]
      · rfl
      · simp [remaining]
    have exactCutoff : supportReciprocalMass forcedCore.toFinset +
        supportReciprocalMass lightest237TailPrimes + (1 : ℚ) / 15593 < 2 := by
      simpa [supportReciprocalMass, reciprocalMassFinset, add_assoc, add_left_comm,
        add_comm] using massCutoff
    rw [massDecomposition] at massLowerBound
    linarith
  exact optionalComplete q (Finset.mem_range.mpr (by omega))
    (supportPrime q qSupport) (supportAvoidsTwo q qSupport) qNotCore

/-- The extremal mass argument now supplies exactly the finite decomposition
consumed by the QR certificate. -/
theorem finite_decomposition_of_card_and_mass
    (support : Finset ℕ)
    (supportCard : support.card = 1412)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2)
    (massLowerBound : 2 ≤ supportReciprocalMass support) :
    support = forcedCore.toFinset ∪ (support \ forcedCore.toFinset) ∧
      support \ forcedCore.toFinset ⊆ optionalPool.toFinset := by
  have coreSubset :=
    mass_forces_core support supportCard supportPrime supportAvoidsTwo massLowerBound
  constructor
  · exact (Finset.union_sdiff_of_subset coreSubset).symm
  · exact tail_subset_optional_pool_of_card_and_mass support supportCard supportPrime
      supportAvoidsTwo massLowerBound

/-- Reciprocal mass at least two requires at least 1412 distinct odd primes.
This gives a self-contained formal base bound for the final 1414 theorem. -/
theorem card_ge_1412_of_odd_prime_mass_at_least_two
    (support : Finset ℕ)
    (supportPrime : ∀ prime ∈ support, prime.Prime)
    (supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2)
    (massLowerBound : 2 ≤ supportReciprocalMass support) :
    1412 ≤ support.card := by
  classical
  by_contra cardNotLarge
  have cardLe : support.card ≤ initial1411OddPrimes.card := by
    rw [lower_bound_extremal_data.1]
    omega
  have massUpperBound : supportReciprocalMass support ≤
      supportReciprocalMass initial1411OddPrimes := by
    apply sum_le_sum_of_card_le_of_exchange_bound support initial1411OddPrimes
      (fun value => (1 : ℚ) / value) ((1 : ℚ) / 11783) cardLe
    · positivity
    · intro actualValue actualOnly
      have actualSupport : actualValue ∈ support :=
        (Finset.mem_sdiff.mp actualOnly).1
      have actualNotInitial : actualValue ∉ initial1411OddPrimes :=
        (Finset.mem_sdiff.mp actualOnly).2
      have actualLarge : 11783 ≤ actualValue := by
        by_contra actualNotLarge
        have actualRange : actualValue ∈ Finset.range 11784 := by
          rw [Finset.mem_range]
          omega
        exact actualNotInitial
          (lower_bound_extremal_data.2.2.2 actualValue actualRange
            (supportPrime actualValue actualSupport)
            (supportAvoidsTwo actualValue actualSupport))
      apply one_div_le_one_div_of_le
      · norm_num
      · exact_mod_cast actualLarge
    · intro preferredValue preferredOnly
      have preferredMem : preferredValue ∈ initial1411OddPrimes :=
        (Finset.mem_sdiff.mp preferredOnly).1
      have preferredData := lower_bound_extremal_data.2.2.1 preferredValue preferredMem
      apply one_div_le_one_div_of_le
      · exact_mod_cast preferredData.2.1
      · exact_mod_cast preferredData.2.2
  exact (not_lt_of_ge massLowerBound)
    (massUpperBound.trans_lt lower_bound_extremal_data.2.1)

/-- The certificate contains 326 distinct equations, all from the forced core. -/
theorem certificate_well_formed :
    certificate.length = 326 ∧ certificate.Nodup ∧
      ∀ ell ∈ certificate, ell ∈ forcedCore := by
  native_decide

/-- Every optional-variable coefficient cancels in the certificate XOR. -/
theorem certificate_coefficients_cancel :
    ∀ t ∈ optionalPool,
      ∑ ell ∈ certificate.toFinset, qrCoefficient ell t = 0 := by
  native_decide

/-- The certificate right-hand sides XOR to one. -/
theorem certificate_right_hand_side_is_one :
    ∑ ell ∈ certificate.toFinset, qrRightHandSide ell = 1 := by
  native_decide

/-- The numerical prime ranges used for the forced core and optional pool do
not overlap. -/
theorem forced_core_disjoint_optional_pool :
    Disjoint forcedCore.toFinset optionalPool.toFinset := by
  native_decide

/-- The forced-prime quadratic-residue system has no assignment. -/
theorem qr_system_inconsistent
    (assignment : ℕ → ZMod 2)
    (equations : ∀ ell ∈ certificate.toFinset,
      (∑ t ∈ optionalPool.toFinset, qrCoefficient ell t * assignment t) =
        qrRightHandSide ell) : False := by
  have summedEquations :
      (∑ ell ∈ certificate.toFinset,
          ∑ t ∈ optionalPool.toFinset, qrCoefficient ell t * assignment t) =
        ∑ ell ∈ certificate.toFinset, qrRightHandSide ell := by
    exact Finset.sum_congr rfl equations
  have leftIsZero :
      (∑ ell ∈ certificate.toFinset,
          ∑ t ∈ optionalPool.toFinset, qrCoefficient ell t * assignment t) = 0 := by
    calc
      _ = ∑ t ∈ optionalPool.toFinset,
          ∑ ell ∈ certificate.toFinset, qrCoefficient ell t * assignment t := by
            rw [Finset.sum_comm]
      _ = ∑ t ∈ optionalPool.toFinset,
          (∑ ell ∈ certificate.toFinset, qrCoefficient ell t) * assignment t := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.sum_mul]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            have ht' : t ∈ optionalPool := by simpa using ht
            rw [certificate_coefficients_cancel t ht', zero_mul]
  rw [leftIsZero, certificate_right_hand_side_is_one] at summedEquations
  exact zero_ne_one summedEquations

/-- No chosen subset of the optional pool can make all certified forced-prime
quadratic-residue parities even. This is the support-level form of the finite
certificate: the first summand is the forced-core contribution and the second
is the selected-tail contribution. -/
theorem certificate_excludes_every_selected_tail
    (selectedTail : Finset ℕ)
    (selectedFromPool : selectedTail ⊆ optionalPool.toFinset)
    (qrParities : ∀ ell ∈ certificate.toFinset,
      qrRightHandSide ell +
        (∑ tailPrime ∈ selectedTail, qrCoefficient ell tailPrime) = 0) : False := by
  have summedParities :
      (∑ ell ∈ certificate.toFinset,
        (qrRightHandSide ell +
          ∑ tailPrime ∈ selectedTail, qrCoefficient ell tailPrime)) = 0 := by
    calc
      _ = ∑ _ell ∈ certificate.toFinset, (0 : ZMod 2) := by
        exact Finset.sum_congr rfl qrParities
      _ = 0 := by simp
  have selectedContributionIsZero :
      (∑ ell ∈ certificate.toFinset,
        ∑ tailPrime ∈ selectedTail, qrCoefficient ell tailPrime) = 0 := by
    calc
      _ = ∑ tailPrime ∈ selectedTail,
          ∑ ell ∈ certificate.toFinset, qrCoefficient ell tailPrime := by
            rw [Finset.sum_comm]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro tailPrime tailPrimeMem
            have tailPrimeInPool : tailPrime ∈ optionalPool := by
              simpa using selectedFromPool tailPrimeMem
            exact certificate_coefficients_cancel tailPrime tailPrimeInPool
  rw [Finset.sum_add_distrib, certificate_right_hand_side_is_one,
    selectedContributionIsZero] at summedParities
  have contradiction : (1 : ZMod 2) = 0 := by
    simpa only [add_zero] using summedParities
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) contradiction

/-- End-to-end certificate bridge after the extremal argument supplies the
finite support decomposition. A derivative two-cycle whose union is the
forced core plus a selected subset of the optional pool is impossible. -/
theorem certificate_excludes_cycle_with_finite_decomposition
    (leftSupport rightSupport selectedTail : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (cycleDisjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport)
    (selectedFromPool : selectedTail ⊆ optionalPool.toFinset)
    (coreTailDisjoint : Disjoint forcedCore.toFinset selectedTail)
    (supportDecomposition :
      leftSupport ∪ rightSupport = forcedCore.toFinset ∪ selectedTail) : False := by
  apply certificate_excludes_every_selected_tail selectedTail selectedFromPool
  intro ell ellCertificate
  have ellCertificateList : ell ∈ certificate := by simpa using ellCertificate
  have ellCoreList : ell ∈ forcedCore :=
    certificate_well_formed.2.2 ell ellCertificateList
  have ellCore : ell ∈ forcedCore.toFinset := by simpa using ellCoreList
  have ellNotTail : ell ∉ selectedTail :=
    Finset.disjoint_left.mp coreTailDisjoint ellCore
  have ellUnion : ell ∈ leftSupport ∪ rightSupport := by
    rw [supportDecomposition]
    exact Finset.mem_union_left selectedTail ellCore
  have cycleParity := cycle_union_qr_parity leftSupport rightSupport ell ellUnion
    leftPrime rightPrime cycleDisjoint leftCrossMatch rightCrossMatch
  rw [supportDecomposition] at cycleParity
  have eraseDecomposition :
      (forcedCore.toFinset ∪ selectedTail).erase ell =
        forcedCore.toFinset.erase ell ∪ selectedTail := by
    ext prime
    by_cases primeEq : prime = ell
    · subst prime
      simp [ellNotTail]
    · simp [primeEq]
  rw [eraseDecomposition,
    Finset.sum_union (coreTailDisjoint.mono (Finset.erase_subset ell _) (by rfl))]
    at cycleParity
  simpa only [qrRightHandSide] using cycleParity

/-- The selected-tail subset condition already supplies the core/tail
disjointness required by the end-to-end finite-decomposition theorem. -/
theorem no_cycle_with_forced_core_and_optional_tail
    (leftSupport rightSupport selectedTail : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (cycleDisjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport)
    (selectedFromPool : selectedTail ⊆ optionalPool.toFinset)
    (supportDecomposition :
      leftSupport ∪ rightSupport = forcedCore.toFinset ∪ selectedTail) : False := by
  apply certificate_excludes_cycle_with_finite_decomposition leftSupport rightSupport selectedTail
    leftPrime rightPrime cycleDisjoint leftCrossMatch rightCrossMatch selectedFromPool
  · exact forced_core_disjoint_optional_pool.mono (by rfl) selectedFromPool
  · exact supportDecomposition

/-- Fully formal equality-level exclusion. No disjoint prime-support
derivative two-cycle avoiding `2` can have union cardinality 1412. The proof
derives reciprocal mass at least two from the cycle, derives the finite
core/tail decomposition by the extremal exchange lemmas, and then invokes the
explicit QR certificate. -/
theorem no_cycle_avoiding_two_with_union_card_1412
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (leftAvoidsTwo : ∀ prime ∈ leftSupport, prime ≠ 2)
    (rightAvoidsTwo : ∀ prime ∈ rightSupport, prime ≠ 2)
    (cycleDisjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport)
    (unionCard : (leftSupport ∪ rightSupport).card = 1412) : False := by
  let support := leftSupport ∪ rightSupport
  have supportPrime : ∀ prime ∈ support, prime.Prime := by
    intro prime primeMem
    rcases Finset.mem_union.mp primeMem with primeLeft | primeRight
    · exact leftPrime prime primeLeft
    · exact rightPrime prime primeRight
  have supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2 := by
    intro prime primeMem
    rcases Finset.mem_union.mp primeMem with primeLeft | primeRight
    · exact leftAvoidsTwo prime primeLeft
    · exact rightAvoidsTwo prime primeRight
  have massLowerBound : 2 ≤ supportReciprocalMass support := by
    exact cycle_union_mass_at_least_two leftSupport rightSupport leftPrime rightPrime
      cycleDisjoint leftCrossMatch rightCrossMatch
  have supportCard : support.card = 1412 := by exact unionCard
  rcases finite_decomposition_of_card_and_mass support supportCard supportPrime
    supportAvoidsTwo massLowerBound with ⟨supportDecomposition, selectedFromPool⟩
  exact no_cycle_with_forced_core_and_optional_tail leftSupport rightSupport
    (support \ forcedCore.toFinset) leftPrime rightPrime cycleDisjoint leftCrossMatch
    rightCrossMatch selectedFromPool (by simpa [support] using supportDecomposition)

/-- Fully formal 1414 lower bound for the all-odd branch of Erdős #307. -/
theorem all_odd_cycle_union_card_ge_1414
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (leftAvoidsTwo : ∀ prime ∈ leftSupport, prime ≠ 2)
    (rightAvoidsTwo : ∀ prime ∈ rightSupport, prime ≠ 2)
    (cycleDisjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport) :
    1414 ≤ (leftSupport ∪ rightSupport).card := by
  let support := leftSupport ∪ rightSupport
  have supportPrime : ∀ prime ∈ support, prime.Prime := by
    intro prime primeMem
    rcases Finset.mem_union.mp primeMem with primeLeft | primeRight
    · exact leftPrime prime primeLeft
    · exact rightPrime prime primeRight
  have supportAvoidsTwo : ∀ prime ∈ support, prime ≠ 2 := by
    intro prime primeMem
    rcases Finset.mem_union.mp primeMem with primeLeft | primeRight
    · exact leftAvoidsTwo prime primeLeft
    · exact rightAvoidsTwo prime primeRight
  have massLowerBound : 2 ≤ supportReciprocalMass support :=
    cycle_union_mass_at_least_two leftSupport rightSupport leftPrime rightPrime
      cycleDisjoint leftCrossMatch rightCrossMatch
  have cardLowerBound : 1412 ≤ support.card :=
    card_ge_1412_of_odd_prime_mass_at_least_two support supportPrime
      supportAvoidsTwo massLowerBound
  have cardNot1412 : support.card ≠ 1412 := by
    intro cardEq
    exact no_cycle_avoiding_two_with_union_card_1412 leftSupport rightSupport
      leftPrime rightPrime leftAvoidsTwo rightAvoidsTwo cycleDisjoint leftCrossMatch
      rightCrossMatch (by simpa [support] using cardEq)
  have leftOdd : ∀ prime ∈ leftSupport, Odd prime := by
    intro prime primeMem
    exact (leftPrime prime primeMem).odd_of_ne_two (leftAvoidsTwo prime primeMem)
  have rightOdd : ∀ prime ∈ rightSupport, Odd prime := by
    intro prime primeMem
    exact (rightPrime prime primeMem).odd_of_ne_two (rightAvoidsTwo prime primeMem)
  have leftDerivativeOdd : Odd (cofactorSum leftSupport) := by
    rw [leftCrossMatch]
    exact support_product_odd rightSupport rightOdd
  have rightDerivativeOdd : Odd (cofactorSum rightSupport) := by
    rw [rightCrossMatch]
    exact support_product_odd leftSupport leftOdd
  have cardEven : Even support.card := by
    simpa [support] using all_odd_cycle_union_card_even leftSupport rightSupport
      leftOdd rightOdd leftDerivativeOdd rightDerivativeOdd cycleDisjoint
  rcases cardEven with ⟨halfCard, cardDouble⟩
  have unionCardDouble : (leftSupport ∪ rightSupport).card = halfCard + halfCard := by
    simpa [support, two_mul] using cardDouble
  omega

/-- Formal sharpening step for the candidate theorem. Given the previously
known all-odd lower bound of 1412, the certified exclusion of equality and the
cycle parity theorem improve it to 1414. -/
theorem all_odd_cycle_union_card_ge_1414_of_known_lower_bound
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (leftOdd : ∀ prime ∈ leftSupport, Odd prime)
    (rightOdd : ∀ prime ∈ rightSupport, Odd prime)
    (cycleDisjoint : Disjoint leftSupport rightSupport)
    (leftCrossMatch : cofactorSum leftSupport = supportProduct rightSupport)
    (rightCrossMatch : cofactorSum rightSupport = supportProduct leftSupport)
    (knownLowerBound : 1412 ≤ (leftSupport ∪ rightSupport).card) :
    1414 ≤ (leftSupport ∪ rightSupport).card := by
  have leftAvoidsTwo : ∀ prime ∈ leftSupport, prime ≠ 2 := by
    intro prime primeMem primeTwo
    subst prime
    have twoOdd := leftOdd 2 primeMem
    norm_num [Odd] at twoOdd
  have rightAvoidsTwo : ∀ prime ∈ rightSupport, prime ≠ 2 := by
    intro prime primeMem primeTwo
    subst prime
    have twoOdd := rightOdd 2 primeMem
    norm_num [Odd] at twoOdd
  have unionNot1412 : (leftSupport ∪ rightSupport).card ≠ 1412 := by
    intro unionCard
    exact no_cycle_avoiding_two_with_union_card_1412 leftSupport rightSupport
      leftPrime rightPrime leftAvoidsTwo rightAvoidsTwo cycleDisjoint leftCrossMatch
      rightCrossMatch unionCard
  have leftDerivativeOdd : Odd (cofactorSum leftSupport) := by
    rw [leftCrossMatch]
    exact support_product_odd rightSupport rightOdd
  have rightDerivativeOdd : Odd (cofactorSum rightSupport) := by
    rw [rightCrossMatch]
    exact support_product_odd leftSupport leftOdd
  have unionEven := all_odd_cycle_union_card_even leftSupport rightSupport leftOdd rightOdd
    leftDerivativeOdd rightDerivativeOdd cycleDisjoint
  rcases unionEven with ⟨half, unionTwice⟩
  omega

/-- Original reciprocal-product formulation of the all-odd 1414 theorem.
Unlike the cycle theorem, this statement assumes only prime supports, absence
of `2`, and the Erdős #307 product equation; reduced-fraction rigidity derives
disjointness and both cross-matches internally. -/
theorem all_odd_reciprocal_product_union_card_ge_1414
    (leftSupport rightSupport : Finset ℕ)
    (leftPrime : ∀ prime ∈ leftSupport, prime.Prime)
    (rightPrime : ∀ prime ∈ rightSupport, prime.Prime)
    (leftAvoidsTwo : ∀ prime ∈ leftSupport, prime ≠ 2)
    (rightAvoidsTwo : ∀ prime ∈ rightSupport, prime ≠ 2)
    (reciprocalProduct :
      supportReciprocalMass leftSupport * supportReciprocalMass rightSupport = 1) :
    1414 ≤ (leftSupport ∪ rightSupport).card := by
  rcases reciprocal_product_one_implies_disjoint_cycle leftSupport rightSupport
    leftPrime rightPrime reciprocalProduct with
      ⟨cycleDisjoint, leftCrossMatch, rightCrossMatch⟩
  exact all_odd_cycle_union_card_ge_1414 leftSupport rightSupport leftPrime rightPrime
    leftAvoidsTwo rightAvoidsTwo cycleDisjoint leftCrossMatch rightCrossMatch

end Erdos307AllOdd
