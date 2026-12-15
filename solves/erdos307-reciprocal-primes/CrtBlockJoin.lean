import Mathlib
import BinaryModPow
import SevenChoiceJoin

/-!
# Exactness of CRT-block meet-in-the-middle keys

The cardinality-13 checker groups selected-prime congruence coordinates into
small Chinese-remainder blocks.  Each suffix prime is encoded once per block,
and meet-in-the-middle joins add these encoded keys modulo the block product.

This file proves the abstract arithmetic bridge used by that implementation:
for pairwise-coprime coordinate moduli, encoding by the inverse CRT
isomorphism preserves finite sums, and an encoded complementary-key equality
is equivalent to every original coordinate equality.  It then combines that
bridge with the seven-choice `3+4` partition theorem.
-/

open scoped BigOperators

namespace Erdos307CrtBlock

variable {ι α : Type*} [Fintype ι]
variable (modulus : ι → ℕ)
variable (coprime :
  Pairwise fun left right =>
    Nat.Coprime (modulus left) (modulus right))

/-- Encode a tuple of congruence coordinates as its unique CRT block key. -/
noncomputable def encode :
    (Π coordinate, ZMod (modulus coordinate)) ≃+*
      ZMod (∏ coordinate, modulus coordinate) :=
  (ZMod.prodEquivPi modulus coprime).symm

/-- CRT encoding commutes with adding two meet-in-the-middle keys. -/
theorem encode_add
    (left right : Π coordinate, ZMod (modulus coordinate)) :
    encode modulus coprime (left + right) =
      encode modulus coprime left + encode modulus coprime right := by
  exact map_add (encode modulus coprime) left right

/-- CRT encoding commutes with the finite sum attached to a candidate mask. -/
theorem encode_finset_sum
    (weight : α → Π coordinate, ZMod (modulus coordinate))
    (values : Finset α) :
    encode modulus coprime (∑ value ∈ values, weight value) =
      ∑ value ∈ values, encode modulus coprime (weight value) := by
  simp only [map_sum]

/-- A complementary-key equality after CRT encoding is equivalent to equality
of the complete coordinate tuples.  Thus a block join cannot introduce a
false residue match or lose a genuine one. -/
theorem encoded_complement_iff_tuple
    (left right target : Π coordinate, ZMod (modulus coordinate)) :
    encode modulus coprime left + encode modulus coprime right =
        encode modulus coprime target ↔
      left + right = target := by
  rw [← encode_add modulus coprime]
  exact (encode modulus coprime).injective.eq_iff

/-- Coordinate form of `encoded_complement_iff_tuple`, matching the original
selected-prime congruences checked before CRT packing. -/
theorem encoded_complement_iff_coordinates
    (left right target : Π coordinate, ZMod (modulus coordinate)) :
    encode modulus coprime left + encode modulus coprime right =
        encode modulus coprime target ↔
      ∀ coordinate, left coordinate + right coordinate = target coordinate := by
  rw [encoded_complement_iff_tuple modulus coprime]
  constructor
  · intro tupleEq coordinate
    exact congrFun tupleEq coordinate
  · intro coordinateEq
    funext coordinate
    exact coordinateEq coordinate

/-- The source implementation's integer CRT coefficient for one coordinate:
the block product divided by that coordinate modulus, multiplied by an inverse
of the quotient modulo the omitted modulus. -/
def sourceCoefficient
    (inverse : ι → ℕ) (source : ι) : ℕ :=
  ((∏ coordinate, modulus coordinate) / modulus source) * inverse source

/-- Fermat exponent used by the source for the inverse of one CRT quotient. -/
def sourceFermatInverse (source : ι) : ℕ :=
  ((∏ coordinate, modulus coordinate) / modulus source) ^
    (modulus source - 2)

/-- Exact square-and-multiply inverse value computed by the source-style loop. -/
def sourceBinaryInverse (source : ι) : ℕ :=
  Erdos307BinaryModPow.binaryModPow
    ((∏ coordinate, modulus coordinate) / modulus source)
    (modulus source - 2)
    (modulus source)

/-- Fermat's little theorem in the exact multiplicative-inverse form used by
the source coefficient construction. -/
theorem fermat_inverse_correct
    {prime quotient : ℕ}
    (primePrime : prime.Prime)
    (quotientCoprime : quotient.Coprime prime) :
    quotient * quotient ^ (prime - 2) ≡ 1 [MOD prime] := by
  have fermat :=
    Nat.ModEq.pow_card_sub_one_eq_one primePrime quotientCoprime
  have exponentIdentity : prime - 1 = (prime - 2) + 1 := by
    have primeAtLeastTwo := primePrime.two_le
    omega
  rw [exponentIdentity, pow_succ] at fermat
  simpa [Nat.mul_comm] using fermat

/-- Removing one positive modulus from a product of pairwise-coprime moduli
leaves a quotient coprime to the removed modulus. -/
theorem source_quotient_coprime
    [DecidableEq ι]
    (positive : ∀ coordinate, 0 < modulus coordinate)
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate))
    (source : ι) :
    Nat.Coprime
      ((∏ coordinate, modulus coordinate) / modulus source)
      (modulus source) := by
  have factorization :=
    Finset.mul_prod_erase Finset.univ modulus
      (Finset.mem_univ source)
  have quotientEq :
      (∏ coordinate, modulus coordinate) / modulus source =
        ∏ coordinate ∈ Finset.univ.erase source, modulus coordinate := by
    rw [← factorization, Nat.mul_comm,
      Nat.mul_div_left _ (positive source)]
  rw [quotientEq, Nat.coprime_prod_left_iff]
  intro coordinate coordinateMem
  exact
    coordinateCoprime
      (Finset.ne_of_mem_erase coordinateMem)

/-- For prime pairwise-coprime coordinate moduli, the source's Fermat exponent
really supplies every modular inverse premise required by the coefficient
proof. -/
theorem source_fermat_inverse_correct
    [DecidableEq ι]
    (allPrime : ∀ coordinate, (modulus coordinate).Prime)
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate)) :
    ∀ source,
      ((∏ coordinate, modulus coordinate) / modulus source) *
          sourceFermatInverse modulus source ≡
        1 [MOD modulus source] := by
  intro source
  exact fermat_inverse_correct
    (allPrime source)
    (source_quotient_coprime modulus
      (fun coordinate => (allPrime coordinate).pos)
      coordinateCoprime source)

/-- The verified binary modular-power loop supplies the same inverse premise
for every prime coordinate. -/
theorem source_binary_inverse_correct
    [DecidableEq ι]
    (allPrime : ∀ coordinate, (modulus coordinate).Prime)
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate)) :
    ∀ source,
      ((∏ coordinate, modulus coordinate) / modulus source) *
          sourceBinaryInverse modulus source ≡
        1 [MOD modulus source] := by
  intro source
  have quotientCoprime :=
    source_quotient_coprime modulus
      (fun coordinate => (allPrime coordinate).pos)
      coordinateCoprime source
  have modulusNotDvdQuotient : ¬modulus source ∣
      (∏ coordinate, modulus coordinate) / modulus source :=
    (allPrime source).coprime_iff_not_dvd.mp quotientCoprime.symm
  exact
    Erdos307BinaryModPow.binaryModPow_inverse_correct
      (allPrime source) modulusNotDvdQuotient

/-- Coordinate congruences determine a congruence modulo the complete block
product when the coordinate moduli are pairwise coprime. -/
theorem modEq_product_of_coordinates
    [DecidableEq ι]
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate))
    {left right : ℕ}
    (coordinates : ∀ coordinate,
      left ≡ right [MOD modulus coordinate]) :
    left ≡ right [MOD ∏ coordinate, modulus coordinate] := by
  have listCoprime :
      (Finset.univ.toList).Pairwise
        (Function.onFun Nat.Coprime modulus) := by
    apply Finset.univ.nodup_toList.pairwise_of_forall_ne
    intro leftCoordinate _ rightCoordinate _ coordinatesNe
    exact coordinateCoprime coordinatesNe
  have combined :=
    (Nat.modEq_list_map_prod_iff listCoprime).mpr
      (fun coordinate _ => coordinates coordinate)
  simpa using combined

/-- Under the modular-inverse premise computed by the source, its explicit
coefficient is `1` in its own coordinate and `0` in every other coordinate.
This is the CRT basis-vector property. -/
theorem source_coefficient_basis
    [DecidableEq ι]
    (positive : ∀ coordinate, 0 < modulus coordinate)
    (inverse : ι → ℕ)
    (inverseCorrect :
      ∀ coordinate,
        ((∏ other, modulus other) / modulus coordinate) *
            inverse coordinate ≡
          1 [MOD modulus coordinate]) :
    ∀ source target,
      sourceCoefficient modulus inverse source ≡
        if source = target then 1 else 0
        [MOD modulus target] := by
  intro source target
  by_cases same : source = target
  · subst target
    simpa [sourceCoefficient] using inverseCorrect source
  · rw [if_neg same, Nat.modEq_zero_iff_dvd]
    have factorization :=
      Finset.mul_prod_erase Finset.univ modulus
        (Finset.mem_univ source)
    have quotientEq :
        (∏ coordinate, modulus coordinate) / modulus source =
          ∏ coordinate ∈ Finset.univ.erase source, modulus coordinate := by
      rw [← factorization, Nat.mul_comm,
        Nat.mul_div_left _ (positive source)]
    rw [sourceCoefficient, quotientEq]
    exact
      (Finset.dvd_prod_of_mem modulus
        (Finset.mem_erase.mpr
          ⟨Ne.symm same, Finset.mem_univ target⟩)).mul_right _

/-- Fully mathematical coefficient endpoint for the production prime case:
the quotient-times-Fermat-power coefficient is a CRT basis vector. -/
theorem source_fermat_coefficient_basis
    [DecidableEq ι]
    (allPrime : ∀ coordinate, (modulus coordinate).Prime)
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate)) :
    ∀ source target,
      sourceCoefficient modulus (sourceFermatInverse modulus) source ≡
        if source = target then 1 else 0
        [MOD modulus target] := by
  exact source_coefficient_basis modulus
    (fun coordinate => (allPrime coordinate).pos)
    (sourceFermatInverse modulus)
    (source_fermat_inverse_correct modulus allPrime coordinateCoprime)

/-- The coefficient basis theorem instantiated with the verified imperative
state machine rather than an abstract inverse. -/
theorem source_binary_coefficient_basis
    [DecidableEq ι]
    (allPrime : ∀ coordinate, (modulus coordinate).Prime)
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate)) :
    ∀ source target,
      sourceCoefficient modulus (sourceBinaryInverse modulus) source ≡
        if source = target then 1 else 0
        [MOD modulus target] := by
  exact source_coefficient_basis modulus
    (fun coordinate => (allPrime coordinate).pos)
    (sourceBinaryInverse modulus)
    (source_binary_inverse_correct modulus allPrime coordinateCoprime)

/-- The source-style weighted coefficient sum reconstructs the requested
residue in every original coordinate. -/
theorem source_coefficient_sum_coordinate
    [DecidableEq ι]
    (positive : ∀ coordinate, 0 < modulus coordinate)
    (inverse value : ι → ℕ)
    (inverseCorrect :
      ∀ coordinate,
        ((∏ other, modulus other) / modulus coordinate) *
            inverse coordinate ≡
          1 [MOD modulus coordinate])
    (target : ι) :
    (∑ source,
        value source * sourceCoefficient modulus inverse source) ≡
      value target [MOD modulus target] := by
  calc
    (∑ source,
        value source * sourceCoefficient modulus inverse source) ≡
        ∑ source, value source *
          (if source = target then 1 else 0)
        [MOD modulus target] := by
      apply Nat.ModEq.sum
      intro source _
      exact
        (source_coefficient_basis modulus positive inverse inverseCorrect
          source target).mul_left (value source)
    _ = value target := by simp

/-- Source-level CRT reconstruction endpoint: any integer carrying the requested
coordinate residues is congruent modulo the block product to the explicit
coefficient sum used by the implementation. -/
theorem source_coefficient_reconstruction_unique
    [DecidableEq ι]
    (coordinateCoprime :
      Pairwise fun leftCoordinate rightCoordinate =>
        Nat.Coprime
          (modulus leftCoordinate) (modulus rightCoordinate))
    (positive : ∀ coordinate, 0 < modulus coordinate)
    (inverse value : ι → ℕ)
    (inverseCorrect :
      ∀ coordinate,
        ((∏ other, modulus other) / modulus coordinate) *
            inverse coordinate ≡
          1 [MOD modulus coordinate])
    (encoded : ℕ)
    (encodedCoordinates :
      ∀ coordinate, encoded ≡ value coordinate [MOD modulus coordinate]) :
    (∑ source,
        value source * sourceCoefficient modulus inverse source) ≡
      encoded [MOD ∏ coordinate, modulus coordinate] := by
  apply modEq_product_of_coordinates modulus coordinateCoprime
  intro coordinate
  exact
    (source_coefficient_sum_coordinate
      modulus positive inverse value inverseCorrect coordinate).trans
      (encodedCoordinates coordinate).symm

/-- End-to-end abstract bridge for the production seven-choice oracle.  Every
seven-element completion satisfying all selected-prime coordinates is
represented by a disjoint `3+4` pair whose CRT-block keys add to the encoded
target. -/
theorem exists_three_four_encoded_join
    [DecidableEq α]
    (weight : α → Π coordinate, ZMod (modulus coordinate))
    (completion : Finset α)
    (target : Π coordinate, ZMod (modulus coordinate))
    (completionCard : completion.card = 7)
    (completionSum : (∑ value ∈ completion, weight value) = target) :
    ∃ left right : Finset α,
      left ⊆ completion ∧
      right ⊆ completion ∧
      left.card = 3 ∧
      right.card = 4 ∧
      Disjoint left right ∧
      left ∪ right = completion ∧
      (∑ value ∈ left, encode modulus coprime (weight value)) +
          (∑ value ∈ right, encode modulus coprime (weight value)) =
        encode modulus coprime target := by
  apply Erdos307SevenChoice.exists_three_four_sum_join
    (weight := fun value => encode modulus coprime (weight value))
    (completion := completion)
    (target := encode modulus coprime target)
    completionCard
  rw [← encode_finset_sum modulus coprime]
  exact congrArg (encode modulus coprime) completionSum

end Erdos307CrtBlock
