import AcceptanceProduct

/-
  Deterministic semantics of the public-tag / sentinel KEM wrapper.

  Normal ciphertexts carry a tag and a base ciphertext. A matching sentinel
  always decapsulates to a fixed key. Nonmatching tags reject. The distinct
  constructors encode an injective, disjoint wire format.

  This file proves the exact overlap predicate and equality of real versus
  simulated CCA decapsulation-oracle answers. It does not claim that a full
  computational IND-CCA experiment or its advantage has been formalized.
-/

namespace HybridKEM

universe u v w

inductive TaggedCiphertext (Tag : Type u) (CT : Type v) where
  | normal : Tag → CT → TaggedCiphertext Tag CT
  | sentinel : Tag → TaggedCiphertext Tag CT
  deriving DecidableEq

def ciphertextTag {Tag : Type u} {CT : Type v} : TaggedCiphertext Tag CT → Tag
  | .normal t _ => t
  | .sentinel t => t

/-- The base decapsulation function includes its fixed secret key. -/
def taggedDecap {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] (baseDecap : CT → Option Key) (fixedKey : Key)
    (tag : Tag) : TaggedCiphertext Tag CT → Option Key
  | .normal t c => if t = tag then baseDecap c else none
  | .sentinel t => if t = tag then some fixedKey else none

theorem accepted_implies_matching_tag
    {Tag : Type u} {CT : Type v} {Key : Type w} [DecidableEq Tag]
    (baseDecap : CT → Option Key) (fixedKey : Key) (tag : Tag)
    (ciphertext : TaggedCiphertext Tag CT) (key : Key)
    (h : taggedDecap baseDecap fixedKey tag ciphertext = some key) :
    ciphertextTag ciphertext = tag := by
  cases ciphertext with
  | normal t c =>
      by_cases ht : t = tag
      · exact ht
      · simp [taggedDecap, ht] at h
  | sentinel t =>
      by_cases ht : t = tag
      · exact ht
      · simp [taggedDecap, ht] at h

/--
  Two wrapped keys have overlapping acceptance languages exactly when their
  public tags agree, regardless of either underlying acceptance language.
-/
theorem tagged_overlap_iff
    {Tag : Type u} {CT : Type v} {Key : Type w} [DecidableEq Tag]
    (leftDecap rightDecap : CT → Option Key) (fixedKey : Key) (leftTag rightTag : Tag) :
    (∃ ciphertext : TaggedCiphertext Tag CT, ∃ leftKey rightKey : Key,
      taggedDecap leftDecap fixedKey leftTag ciphertext = some leftKey ∧
      taggedDecap rightDecap fixedKey rightTag ciphertext = some rightKey) ↔
      leftTag = rightTag := by
  constructor
  · intro h
    obtain ⟨ciphertext, leftKey, rightKey, hl, hr⟩ := h
    have hlt := accepted_implies_matching_tag leftDecap fixedKey leftTag ciphertext leftKey hl
    have hrt := accepted_implies_matching_tag rightDecap fixedKey rightTag ciphertext rightKey hr
    exact hlt.symm.trans hrt
  · intro h
    subst rightTag
    exact ⟨.sentinel leftTag, fixedKey, fixedKey, by simp [taggedDecap], by simp [taggedDecap]⟩

/-- The n-ary acceptance overlap of wrapped components is exact tag-vector
    equality. A common sentinel vector is an explicit witness. -/
theorem tagged_vector_overlap_iff
    {I : Type u} {Tag : Type v} {CT : Type w} {Key : Type}
    [DecidableEq Tag]
    (leftDecap rightDecap : I → CT → Option Key)
    (fixedKey : I → Key) (leftTag rightTag : I → Tag) :
    (∃ ciphertext : I → TaggedCiphertext Tag CT, ∀ i, ∃ leftKey rightKey : Key,
      taggedDecap (leftDecap i) (fixedKey i) (leftTag i) (ciphertext i) = some leftKey ∧
      taggedDecap (rightDecap i) (fixedKey i) (rightTag i) (ciphertext i) = some rightKey) ↔
      ∀ i, leftTag i = rightTag i := by
  constructor
  · intro h i
    obtain ⟨ciphertext, hc⟩ := h
    exact (tagged_overlap_iff (leftDecap i) (rightDecap i) (fixedKey i)
      (leftTag i) (rightTag i)).1 ⟨ciphertext i, hc i⟩
  · intro h
    refine ⟨fun i => .sentinel (leftTag i), ?_⟩
    intro i
    refine ⟨fixedKey i, fixedKey i, ?_, ?_⟩
    · simp [taggedDecap]
    · simp [taggedDecap, h i]

/-- Outer `none` means a forbidden challenge query. Outer `some none` means
    an allowed query with decapsulation failure. -/
def baseCCAOracle {CT : Type v} {Key : Type w} [DecidableEq CT]
    (baseDecap : CT → Option Key) (challenge : CT) (query : CT) : Option (Option Key) :=
  if query = challenge then none else some (baseDecap query)

def wrappedCCAOracle {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] [DecidableEq CT]
    (baseDecap : CT → Option Key) (fixedKey : Key) (tag : Tag) (challenge : CT)
    (query : TaggedCiphertext Tag CT) : Option (Option Key) :=
  if query = .normal tag challenge then none
  else some (taggedDecap baseDecap fixedKey tag query)

/-- Simulate with a base oracle, public tag, and public fixed key only. -/
def simulatedCCAOracle {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] (baseOracle : CT → Option (Option Key))
    (fixedKey : Key) (tag : Tag) : TaggedCiphertext Tag CT → Option (Option Key)
  | .normal t c => if t = tag then baseOracle c else some none
  | .sentinel t => some (if t = tag then some fixedKey else none)

/-- Exact pointwise equality of every real and simulated oracle response. -/
theorem wrapper_oracle_simulation
    {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] [DecidableEq CT]
    (baseDecap : CT → Option Key) (fixedKey : Key) (tag : Tag) (challenge : CT)
    (query : TaggedCiphertext Tag CT) :
    wrappedCCAOracle baseDecap fixedKey tag challenge query =
      simulatedCCAOracle (baseCCAOracle baseDecap challenge) fixedKey tag query := by
  cases query with
  | normal t c =>
      by_cases ht : t = tag <;> by_cases hc : c = challenge <;>
        simp [wrappedCCAOracle, simulatedCCAOracle, baseCCAOracle, taggedDecap, ht, hc]
  | sentinel t =>
      simp [wrappedCCAOracle, simulatedCCAOracle, taggedDecap]

/-- Wrong-tag variants of the base challenge are answered without forwarding. -/
theorem wrong_tag_challenge_local_rejection
    {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] (baseOracle : CT → Option (Option Key)) (fixedKey : Key)
    (tag wrongTag : Tag) (challenge : CT) (h : wrongTag ≠ tag) :
    simulatedCCAOracle baseOracle fixedKey tag (.normal wrongTag challenge) = some none := by
  simp [simulatedCCAOracle, h]

/-- Matching sentinels are always answerable locally. -/
theorem sentinel_local_answer
    {Tag : Type u} {CT : Type v} {Key : Type w}
    [DecidableEq Tag] (baseOracle : CT → Option (Option Key)) (fixedKey : Key) (tag : Tag) :
    simulatedCCAOracle baseOracle fixedKey tag (.sentinel tag) = some (some fixedKey) := by
  simp [simulatedCCAOracle]

/-- Two independent Boolean seed bits generate three pairwise independent tags. -/
def booleanSeeds : List (Bool × Bool) :=
  [false, true].flatMap (fun a => [false, true].map (fun b => (a, b)))

def correlatedTag (coordinate : Vertex3) (seed : Bool × Bool) : Bool :=
  match coordinate with
  | .v1 => seed.1
  | .v2 => seed.2
  | .v3 => Bool.xor seed.1 seed.2

/-- Two independently generated keypairs from the correlated-tag generator. -/
def correlatedPairs : List ((Bool × Bool) × (Bool × Bool)) :=
  booleanSeeds.flatMap (fun s => booleanSeeds.map (fun t => (s, t)))

def tagOverlap (coordinate : Vertex3) (pair : (Bool × Bool) × (Bool × Bool)) : Bool :=
  correlatedTag coordinate pair.1 == correlatedTag coordinate pair.2

def allTagsOverlap (pair : (Bool × Bool) × (Bool × Bool)) : Bool :=
  tagOverlap .v1 pair && tagOverlap .v2 pair && tagOverlap .v3 pair

/-- 16 equally likely pairs of local seeds. -/
theorem correlated_pair_count : correlatedPairs.length = 16 := by decide

/-- Each one-coordinate overlap has probability 1/2. -/
theorem correlated_marginal_counts :
    (total correlatedPairs (fun p => indicator (tagOverlap .v1 p)) = 8) ∧
    (total correlatedPairs (fun p => indicator (tagOverlap .v2 p)) = 8) ∧
    (total correlatedPairs (fun p => indicator (tagOverlap .v3 p)) = 8) := by decide

/-- Every pair of overlap events has probability 1/4. -/
theorem correlated_pairwise_overlap_counts :
    (total correlatedPairs (fun p => indicator (tagOverlap .v1 p && tagOverlap .v2 p)) = 4) ∧
    (total correlatedPairs (fun p => indicator (tagOverlap .v1 p && tagOverlap .v3 p)) = 4) ∧
    (total correlatedPairs (fun p => indicator (tagOverlap .v2 p && tagOverlap .v3 p)) = 4) := by decide

/-- All three overlap with probability 1/4, not (1/2)^3. -/
theorem correlated_triple_overlap_count :
    total correlatedPairs (fun p => indicator (allTagsOverlap p)) = 4 := by decide

/-- The exact product probability identity fails after cross multiplication. -/
theorem pairwise_independence_does_not_factorize_triples :
    total correlatedPairs (fun p => indicator (allTagsOverlap p)) *
        correlatedPairs.length * correlatedPairs.length ≠
      total correlatedPairs (fun p => indicator (tagOverlap .v1 p)) *
      total correlatedPairs (fun p => indicator (tagOverlap .v2 p)) *
      total correlatedPairs (fun p => indicator (tagOverlap .v3 p)) := by decide

#print axioms tagged_overlap_iff
#print axioms tagged_vector_overlap_iff
#print axioms wrapper_oracle_simulation
#print axioms correlated_triple_overlap_count
#print axioms pairwise_independence_does_not_factorize_triples

end HybridKEM
