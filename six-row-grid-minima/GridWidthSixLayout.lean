module

public import GridWidthSixLocalTable

@[expose] public section

namespace GridWidthSix

/-- The graph on the unprocessed grid with an optional incoming frontier.
State 1 records a cycle which has already closed, so its remaining grid is empty. -/
def LastBoundary (edges : ColumnEdgeArray n) : Prop :=
  ∀ i, i.val + 1 = n → (edges i).2.val = 0

def LayoutDegrees (word : List (Fin 64)) (edges : ColumnEdgeArray word.length)
    (incoming : GridRow → Bool) : Prop :=
  ∀ u, degreeWithIncoming edges incoming u = if isRetained word u then 2 else 0

def HasCells (word : List (Fin 64)) : Prop := ∃ u, isRetained word u

def LayoutCompletes (state : FrontierIndex) (word : List (Fin 64))
    (edges : ColumnEdgeArray word.length) : Prop :=
  LastBoundary edges ∧ LayoutDegrees word edges (incomingBit (frontierPairs state)) ∧
    if state.val = 1 then ¬ HasCells word
    else HasCells word ∧ OneComponent (isRetained word) (gridWithFrontier edges (pairRelation (frontierPairs state)))

lemma no_rows_iff_zero (mask : Fin 64) : (∀ r, available mask r = false) ↔ mask.val = 0 := by
  revert mask
  decide +kernel

lemma some_rows_iff_nonzero (mask : Fin 64) : (∃ r, available mask r = true) ↔ mask.val ≠ 0 := by
  revert mask
  decide +kernel

lemma grid_has_cells_cons (mask : Fin 64) (word : List (Fin 64)) :
    HasCells (mask :: word) ↔ mask.val ≠ 0 ∨ HasCells word := by
  constructor
  · rintro ⟨⟨i, r⟩, h⟩
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro hr
      exact .inl ((some_rows_iff_nonzero mask).mp ⟨r, hr⟩)
    · intro hr
      exact .inr ⟨(j, r), hr⟩
  · rintro (hm | ⟨⟨i, r⟩, hr⟩)
    · obtain ⟨r, hr⟩ := (some_rows_iff_nonzero mask).mpr hm
      exact ⟨(0, r), hr⟩
    · exact ⟨(i.succ, r), hr⟩

lemma no_cells_nil : ¬ HasCells [] := by
  rintro ⟨⟨i, _⟩, _⟩
  exact Fin.elim0 i

lemma lastBoundary_cut (edges : ColumnEdgeArray (n + 1)) : LastBoundary edges ↔
    (n = 0 → (edges 0).2.val = 0) ∧ LastBoundary (tailEdges edges) := by
  constructor
  · intro h
    exact ⟨fun hn => h 0 (by omega), fun i hi => h i.succ (by simpa using hi)⟩
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      exact h.1 (by simpa using hi.symm)
    · intro hi
      exact h.2 j (by simpa using hi)

lemma no_tail_forces_zero_horizontal {mask : Fin 64} {word : List (Fin 64)}
    {edges : ColumnEdgeArray (word.length + 1)} {incoming : GridRow → Bool}
    (hBoundary : LastBoundary edges) (hDegree : LayoutDegrees (mask :: word) edges incoming)
    (hEmpty : ¬ HasCells word) : (edges 0).2.val = 0 := by
  by_cases hLen : word.length = 0
  · exact (lastBoundary_cut edges).mp hBoundary |>.1 hLen
  · apply (no_rows_iff_zero _).mp
    intro r
    let j : Fin word.length := ⟨0, Nat.pos_of_ne_zero hLen⟩
    have hRet : ¬ isRetained (mask :: word) (j.succ, r) := fun h => hEmpty ⟨(j, r), h⟩
    have hd := hDegree (j.succ, r)
    rw [tailDegree, if_neg hRet] at hd
    have hg : degreeWithIncoming (tailEdges edges) (fun r => (edges 0).2.val.testBit r.val) (j, r) =
        selectedDegree (tailEdges edges) (j, r) + (available (edges 0).2 r).toNat := by
      simp [degreeWithIncoming, j, available]
    rw [hg] at hd
    cases h : available (edges 0).2 r <;> simp_all

lemma boundary_from_tail {edges : ColumnEdgeArray (n + 1)}
    (hTail : LastBoundary (tailEdges edges))
    (hHead : n = 0 → (edges 0).2.val = 0) : LastBoundary edges :=
  (lastBoundary_cut edges).mpr ⟨hHead, hTail⟩

lemma layoutCompletes_nil (state : FrontierIndex) (edges : ColumnEdgeArray 0) :
    LayoutCompletes state [] edges ↔ state.val = 1 := by
  have hB : LastBoundary edges := fun i => Fin.elim0 i
  have hD : LayoutDegrees [] edges (incomingBit (frontierPairs state)) := fun u => Fin.elim0 u.1
  simp [LayoutCompletes, hB, hD, no_cells_nil]

lemma start_layout (word : List (Fin 64)) (edges : ColumnEdgeArray word.length) :
    LayoutCompletes 0 word edges ↔ LiteralHamiltonianCycle word edges := by
  have hPairs : frontierPairs (0 : FrontierIndex) = [] := by decide +kernel
  have hEmpty : incomingBit [] = fun _ => false := rfl
  have hFront : gridWithFrontier edges (pairRelation []) = undirectedGridEdge edges := by
    funext u v
    apply propext
    simp [gridWithFrontier, pairRelation]
  unfold LayoutCompletes LiteralHamiltonianCycle LastBoundary LayoutDegrees
  simp only [hPairs, hEmpty, degreeWithIncoming, Bool.toNat_false, ite_self, Nat.add_zero,
    hFront, HasCells]
  change (_ ∧ _ ∧ (_ ∧ _)) ↔ (_ ∧ _ ∧ _ ∧ _)
  tauto

end GridWidthSix
