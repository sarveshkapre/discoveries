module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Construction

@[expose] public section

namespace FourTriples

open Finset

theorem full_check (w : Word) :
    (∀ i j, i ≠ j → compatible w i j) ↔ ∃ s : Input, encode s = w := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := partial_extension w univ (fun i _ j _ ne => h i j ne)
    exact ⟨s,funext fun i => hs i (mem_univ i)⟩
  · rintro ⟨s,rfl⟩ i j _
    exact encode_compatible s i j

/-- A conflict-checkable code at the interior parameters n = 4 and d = 2.
The encoding has 1296 distinct words over 27 symbols, hence dimension
larger than (n-d+2)/2 = 2. The two-input checks are exactly pair projections,
and any consistent partial assignment extends. -/
theorem interiorConflictCheckable :
    (∀ i, Fintype.card (Symbol i) = 27) ∧
    Fintype.card Input = 1296 ∧ 27^2 < Fintype.card Input ∧
    Function.Injective encode ∧
    (∀ s t : Input, s ≠ t → 2 ≤ distance (encode s) (encode t)) ∧
    (∃ s t : Input, distance (encode s) (encode t) = 2) ∧
    (∀ w i j, i ≠ j →
      (compatible w i j ↔ ∃ s, encode s i = w i ∧ encode s j = w j)) ∧
    (∀ w, (∀ i j, i ≠ j → compatible w i j) ↔ ∃ s, encode s = w) ∧
    (∀ w (I : Finset Position), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → compatible w i j) →
      ∃ s, ∀ i ∈ I, encode s i = w i) :=
  ⟨alphabet_card, input_card, by rw [input_card]; decide,
    encode_injective, distance_at_least_two, distance_two_witness,
    pair_is_projection, full_check, partial_extension⟩

#print axioms interiorConflictCheckable

end FourTriples
