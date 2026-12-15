import Mathlib

/-!
# Collision-bucket and final-mask deduplication semantics

The seven-choice checker stores the first nonzero mask in a sentinel field and
all colliding masks in a list.  It later skips repeated union masks after their
first callback.  This file proves the abstract storage and deduplication
properties behind those operations.
-/

namespace Erdos307MaskBucket

/-- Source-shaped bucket: zero means that the first slot is empty. -/
structure Bucket where
  first : ℕ
  rest : List ℕ
deriving DecidableEq

/-- The initial empty source bucket. -/
def empty : Bucket := ⟨0, []⟩

/-- Source-shaped insertion: fill the sentinel slot first, then append every
collision mask. -/
def addMask (bucket : Bucket) (mask : ℕ) : Bucket :=
  if bucket.first = 0 then
    ⟨mask, bucket.rest⟩
  else
    ⟨bucket.first, bucket.rest ++ [mask]⟩

/-- Logical ordered contents represented by a source bucket. -/
def stored (bucket : Bucket) : List ℕ :=
  if bucket.first = 0 then bucket.rest else bucket.first :: bucket.rest

/-- Reachable-bucket invariant: an empty first slot has no collision tail. -/
def Valid (bucket : Bucket) : Prop :=
  bucket.first = 0 → bucket.rest = []

theorem empty_valid : Valid empty := by
  simp [Valid, empty]

/-- Inserting a nonzero bit mask preserves the reachable-bucket invariant. -/
theorem addMask_valid
    (bucket : Bucket) (mask : ℕ)
    (maskNonzero : mask ≠ 0) :
    Valid (addMask bucket mask) := by
  intro firstZero
  by_cases emptyFirst : bucket.first = 0
  · simp [addMask, emptyFirst, maskNonzero] at firstZero
  · simp [addMask, emptyFirst] at firstZero

/-- Exact source-storage theorem: adding a nonzero mask appends exactly that
mask to the logical contents, including across the zero-sentinel transition. -/
theorem stored_addMask
    (bucket : Bucket) (mask : ℕ)
    (bucketValid : Valid bucket)
    (maskNonzero : mask ≠ 0) :
    stored (addMask bucket mask) = stored bucket ++ [mask] := by
  by_cases emptyFirst : bucket.first = 0
  · have emptyRest := bucketValid emptyFirst
    simp [addMask, stored, emptyFirst, emptyRest, maskNonzero]
  · simp [addMask, stored, emptyFirst]

/-- Folding source insertion over nonzero masks preserves the complete input
list in order. -/
theorem stored_foldl_addMask
    (bucket : Bucket) (masks : List ℕ)
    (bucketValid : Valid bucket)
    (allNonzero : ∀ mask ∈ masks, mask ≠ 0) :
    stored (masks.foldl addMask bucket) = stored bucket ++ masks := by
  induction masks generalizing bucket with
  | nil => simp
  | cons mask masks inductionHypothesis =>
      have maskNonzero : mask ≠ 0 :=
        allNonzero mask (by simp)
      have remainingNonzero : ∀ value ∈ masks, value ≠ 0 := by
        intro value valueMem
        exact allNonzero value (by simp [valueMem])
      rw [List.foldl_cons,
        inductionHypothesis (addMask bucket mask)
          (addMask_valid bucket mask maskNonzero) remainingNonzero,
        stored_addMask bucket mask bucketValid maskNonzero,
        List.append_assoc]
      simp

/-- Starting from the empty source bucket stores every nonzero mask exactly in
the insertion order. -/
theorem stored_foldl_empty
    (masks : List ℕ)
    (allNonzero : ∀ mask ∈ masks, mask ≠ 0) :
    stored (masks.foldl addMask empty) = masks := by
  simpa [empty, stored] using
    stored_foldl_addMask empty masks empty_valid allNonzero

/-- Source-shaped compatibility scan over the first slot and collision tail. -/
def hasCompatible
    (compatible : ℕ → ℕ → Prop) [DecidableRel compatible]
    (bucket : Bucket) (query : ℕ) : Bool :=
  (bucket.first != 0 && decide (compatible bucket.first query)) ||
    bucket.rest.any fun mask => decide (compatible mask query)

/-- The source-shaped scan succeeds exactly when some logically stored mask is
compatible with the query; no collision entry is lost. -/
theorem hasCompatible_eq_true_iff
    (compatible : ℕ → ℕ → Prop) [DecidableRel compatible]
    (bucket : Bucket) (query : ℕ) :
    hasCompatible compatible bucket query = true ↔
      ∃ mask ∈ stored bucket, compatible mask query := by
  by_cases emptyFirst : bucket.first = 0
  · simp [hasCompatible, stored, emptyFirst]
  · simp [hasCompatible, stored, emptyFirst]

/-- Deduplicating final union masks preserves existence of every callback
success because callback acceptance is a function of the union mask itself. -/
theorem eraseDup_preserves_accepting_mask
    (candidates : List ℕ) (accepts : ℕ → Prop) :
    (∃ mask ∈ candidates.eraseDups, accepts mask) ↔
      ∃ mask ∈ candidates, accepts mask := by
  simp

end Erdos307MaskBucket
