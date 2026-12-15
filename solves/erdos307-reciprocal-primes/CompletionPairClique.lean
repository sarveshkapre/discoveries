import Mathlib

/-!
# Completion-pair clique bridge for Erdős Problem #307

This file formalizes the abstract finite-set argument used by the
cardinality-15 completion-pair diagnostic. A valid eight-element completion
satisfies one additive coordinate equation at each selected element. Removing
two distinct selected elements leaves one six-element witness satisfying both
remaining coordinate targets. Consequently the completion is an eight-clique
in the exact pair-compatibility graph.

The theorem is independent of the concrete residue representation. The
production checker instantiates `Residue r` with the residue group modulo the
prime `r`.
-/

open scoped BigOperators

namespace Erdos307CompletionPair

variable {α : Type*} [DecidableEq α]
variable (Residue : α → Type*) [∀ r, AddCommGroup (Residue r)]
variable (term : (r : α) → α → Residue r)
variable (prefixSet available : Finset α)
variable (target : (r : α) → Residue r)

/-- The selected-coordinate equation at one proposed completion element. -/
def CoordinateHolds (completion : Finset α) (r : α) : Prop :=
  (∑ p ∈ prefixSet, term r p) +
      (∑ u ∈ completion.erase r, term r u) =
    target r

/-- A valid completion lies in the available suffix, has eight elements, and
satisfies every selected-coordinate equation. -/
def ValidCompletion (completion : Finset α) : Prop :=
  completion ⊆ available ∧
    completion.card = 8 ∧
    ∀ r ∈ completion,
      CoordinateHolds Residue term prefixSet target completion r

/-- Exact compatibility of two proposed completion elements: one common
six-element witness satisfies both residual coordinate targets. -/
def PairReachable (r s : α) : Prop :=
  ∃ witness : Finset α,
    witness ⊆ available ∧
    witness.card = 6 ∧
    r ∉ witness ∧
    s ∉ witness ∧
    (∑ u ∈ witness, term r u) =
      target r - (∑ p ∈ prefixSet, term r p) - term r s ∧
    (∑ u ∈ witness, term s u) =
      target s - (∑ p ∈ prefixSet, term s p) - term s r

theorem pair_reachable_symm {r s : α} :
    PairReachable Residue term prefixSet available target r s →
      PairReachable Residue term prefixSet available target s r := by
  rintro ⟨witness, witnessSubset, witnessCard, rNotMem, sNotMem,
    rEquation, sEquation⟩
  exact ⟨witness, witnessSubset, witnessCard, sNotMem, rNotMem,
    sEquation, rEquation⟩

/-- The undirected compatibility graph used by the finite checker. -/
def pairGraph : SimpleGraph α where
  Adj r s :=
    r ≠ s ∧ PairReachable Residue term prefixSet available target r s
  symm := by
    constructor
    intro r s edge
    exact ⟨edge.1.symm,
      pair_reachable_symm Residue term prefixSet available target edge.2⟩
  loopless := ⟨fun r edge => edge.1 rfl⟩

/-- Removing two distinct members of a valid eight-completion supplies the
six-element common witness required by their compatibility edge. -/
theorem valid_completion_pair_reachable
    {completion : Finset α}
    (valid :
      ValidCompletion Residue term prefixSet available target completion)
    {r s : α} (rMem : r ∈ completion) (sMem : s ∈ completion)
    (rNeS : r ≠ s) :
    PairReachable Residue term prefixSet available target r s := by
  let witness := (completion.erase r).erase s
  have sMemEraseR : s ∈ completion.erase r :=
    Finset.mem_erase.mpr ⟨rNeS.symm, sMem⟩
  have rMemEraseS : r ∈ completion.erase s :=
    Finset.mem_erase.mpr ⟨rNeS, rMem⟩
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro value valueMem
    exact valid.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase valueMem))
  · simp only [witness, Finset.card_erase_of_mem sMemEraseR,
      Finset.card_erase_of_mem rMem, valid.2.1]
  · simp [witness]
  · simp [witness]
  · have splitR :
        (∑ u ∈ witness, term r u) + term r s =
          ∑ u ∈ completion.erase r, term r u := by
      simpa [witness] using
        (Finset.sum_erase_add (completion.erase r) (term r) sMemEraseR)
    have coordinateR := valid.2.2 r rMem
    simp only [CoordinateHolds] at coordinateR
    rw [← splitR] at coordinateR
    rw [← coordinateR]
    abel
  · have splitS :
        (∑ u ∈ witness, term s u) + term s r =
          ∑ u ∈ completion.erase s, term s u := by
      simpa [witness, Finset.erase_right_comm] using
        (Finset.sum_erase_add (completion.erase s) (term s) rMemEraseS)
    have coordinateS := valid.2.2 s sMem
    simp only [CoordinateHolds] at coordinateS
    rw [← splitS] at coordinateS
    rw [← coordinateS]
    abel

/-- Every valid eight-completion is a clique in the exact compatibility graph.
Thus a checker that proves the graph has no eight-clique soundly rejects the
prefix. -/
theorem valid_completion_is_clique
    {completion : Finset α}
    (valid :
      ValidCompletion Residue term prefixSet available target completion) :
    (@pairGraph α _ Residue _ term prefixSet available target).IsClique
      (completion : Set α) := by
  rw [SimpleGraph.isClique_iff]
  intro r rMem s sMem rNeS
  exact ⟨rNeS,
    valid_completion_pair_reachable Residue term prefixSet available target
      valid rMem sMem rNeS⟩

end Erdos307CompletionPair
