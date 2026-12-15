import CompletionPairClique

/-!
# Formal degree-peeling invariant for completion-pair graphs

The adaptive exact-pair checker keeps a possible graph containing every exact
edge and removes a vertex only when its possible degree in the active vertex
set is below seven. This file proves the general invariant: if an exact
`t`-clique is contained in the active set, every one of its vertices has
possible degree at least `t - 1`. Therefore such a deletion cannot remove a
vertex of any surviving target clique.
-/

namespace Erdos307CompletionPair

variable {α : Type*} [DecidableEq α]

/-- A clique vertex has at least all other clique vertices as neighbors in
every supergraph, even after restricting to an active vertex set containing
the clique. -/
theorem clique_vertex_possible_degree
    {exact possible : SimpleGraph α} [DecidableRel possible.Adj]
    {clique active : Finset α}
    (edgeMonotone : exact ≤ possible)
    (isClique : exact.IsClique (clique : Set α))
    (cliqueActive : clique ⊆ active)
    {vertex : α} (vertexMem : vertex ∈ clique) :
    clique.card - 1 ≤
      (active.filter fun other => possible.Adj vertex other).card := by
  have erasedSubset :
      clique.erase vertex ⊆
        active.filter fun other => possible.Adj vertex other := by
    intro other otherMem
    have otherClique : other ∈ clique :=
      Finset.mem_of_mem_erase otherMem
    have otherNeVertex : other ≠ vertex :=
      Finset.ne_of_mem_erase otherMem
    have exactEdge : exact.Adj vertex other :=
      isClique vertexMem otherClique otherNeVertex.symm
    exact Finset.mem_filter.mpr
      ⟨cliqueActive otherClique, edgeMonotone exactEdge⟩
  rw [← Finset.card_erase_of_mem vertexMem]
  exact Finset.card_le_card erasedSubset

/-- If a vertex's possible degree is below `t-1`, it is not a member of any
exact `t`-clique contained in the active set. -/
theorem low_possible_degree_excludes_clique_vertex
    {exact possible : SimpleGraph α} [DecidableRel possible.Adj]
    {clique active : Finset α}
    (edgeMonotone : exact ≤ possible)
    (isClique : exact.IsClique (clique : Set α))
    (cliqueActive : clique ⊆ active)
    {vertex : α}
    (degreeLow :
      (active.filter fun other => possible.Adj vertex other).card <
        clique.card - 1) :
    vertex ∉ clique := by
  intro vertexMem
  exact (Nat.not_lt_of_ge
    (clique_vertex_possible_degree edgeMonotone isClique cliqueActive
      vertexMem)) degreeLow

/-- The production specialization: possible degree below seven cannot delete
a member of an exact eight-clique. -/
theorem degree_lt_seven_excludes_eight_clique_vertex
    {exact possible : SimpleGraph α} [DecidableRel possible.Adj]
    {clique active : Finset α}
    (edgeMonotone : exact ≤ possible)
    (isClique : exact.IsClique (clique : Set α))
    (cliqueActive : clique ⊆ active)
    (cliqueCard : clique.card = 8)
    {vertex : α}
    (degreeLow :
      (active.filter fun other => possible.Adj vertex other).card < 7) :
    vertex ∉ clique := by
  apply low_possible_degree_excludes_clique_vertex
    edgeMonotone isClique cliqueActive
  simpa [cliqueCard] using degreeLow

variable (Residue : α → Type*) [∀ r, AddCommGroup (Residue r)]
variable (term : (r : α) → α → Residue r)
variable (prefixSet available : Finset α)
variable (target : (r : α) → Residue r)

/-- End-to-end bridge for the production invariant: a valid eight-completion
is a clique in the exact pair graph, so it survives every deletion whose
possible-supergraph active degree is below seven. -/
theorem valid_completion_excludes_low_possible_degree
    {completion active : Finset α}
    {possible : SimpleGraph α} [DecidableRel possible.Adj]
    {vertex : α}
    (valid :
      ValidCompletion Residue term prefixSet available target completion)
    (edgeMonotone :
      @pairGraph α _ Residue _ term prefixSet available target ≤ possible)
    (completionActive : completion ⊆ active)
    (degreeLow :
      (active.filter fun other => possible.Adj vertex other).card < 7) :
    vertex ∉ completion := by
  exact degree_lt_seven_excludes_eight_clique_vertex
    edgeMonotone
    (valid_completion_is_clique Residue term prefixSet available target valid)
    completionActive valid.2.1 degreeLow

/-- One production peeling step preserves every member of every valid
completion still contained in the active set. This is the induction step for
the adaptive checker's deletion loop. -/
theorem valid_completion_survives_low_degree_erase
    {completion active : Finset α}
    {possible : SimpleGraph α} [DecidableRel possible.Adj]
    {vertex : α}
    (valid :
      ValidCompletion Residue term prefixSet available target completion)
    (edgeMonotone :
      @pairGraph α _ Residue _ term prefixSet available target ≤ possible)
    (completionActive : completion ⊆ active)
    (degreeLow :
      (active.filter fun other => possible.Adj vertex other).card < 7) :
    completion ⊆ active.erase vertex := by
  intro member memberMem
  have memberNeVertex : member ≠ vertex := by
    intro memberEq
    subst member
    exact
      (valid_completion_excludes_low_possible_degree
        Residue term prefixSet available target valid edgeMonotone
        completionActive degreeLow) memberMem
  exact Finset.mem_erase.mpr
    ⟨memberNeVertex, completionActive memberMem⟩

/-- If fewer than eight active vertices survive sound peeling steps, no valid
eight-completion can remain inside that active set. -/
theorem active_card_lt_eight_excludes_valid_completion
    {active : Finset α}
    (activeSmall : active.card < 8) :
    ¬ ∃ completion : Finset α,
      ValidCompletion Residue term prefixSet available target completion ∧
        completion ⊆ active := by
  rintro ⟨completion, valid, completionActive⟩
  have cardBound : completion.card ≤ active.card :=
    Finset.card_le_card completionActive
  rw [valid.2.1] at cardBound
  exact (Nat.not_lt_of_ge cardBound) activeSmall

end Erdos307CompletionPair
