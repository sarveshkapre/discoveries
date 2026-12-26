module

public import GridWidthSixLiteral

@[expose] public section

namespace GridWidthSix

/-- Separate the first column from the remaining grid coordinates. -/
def cutGrid (n : ℕ) : GridRow ⊕ GridCell n ≃ GridCell (n + 1) where
  toFun := Sum.elim (fun r => (0, r)) (fun v => (v.1.succ, v.2))
  invFun := fun v => Fin.cases (.inl v.2) (fun i => .inr (i, v.2)) v.1
  left_inv := by
    intro u
    rcases u with r | ⟨i, r⟩ <;> simp
  right_inv := by
    rintro ⟨i, r⟩
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp

/-- Actual selected vertical edges in a single column. -/
def oneColumn (v : Fin 32) (r q : GridRow) : Prop :=
  (r.val + 1 = q.val ∧ v.val.testBit r.val) ∨ (q.val + 1 = r.val ∧ v.val.testBit q.val)

/-- A crossing edge joins a row to the same row of the next column. -/
def firstCrossing (h : Fin 64) (r : GridRow) (v : GridCell n) : Prop :=
  v.1.val = 0 ∧ r = v.2 ∧ h.val.testBit r.val

def tailEdges (edges : ColumnEdgeArray (n + 1)) : ColumnEdgeArray n :=
  fun i => edges i.succ

lemma cut_adj (edges : ColumnEdgeArray (n + 1)) (u v : GridRow ⊕ GridCell n) :
    undirectedGridEdge edges (cutGrid n u) (cutGrid n v) ↔
      expandedAdj (oneColumn (edges 0).1) (undirectedGridEdge (tailEdges edges))
        (firstCrossing (edges 0).2) u v := by
  rcases u with r | ⟨i, r⟩ <;> rcases v with q | ⟨j, q⟩
  · simp [cutGrid, undirectedGridEdge, gridEdge, expandedAdj, oneColumn]
  · simp [cutGrid, undirectedGridEdge, gridEdge, expandedAdj, firstCrossing,
      Ne.symm (Fin.succ_ne_zero j)]
  · simp [cutGrid, undirectedGridEdge, gridEdge, expandedAdj, firstCrossing,
      Ne.symm (Fin.succ_ne_zero i)]
  · simp [cutGrid, undirectedGridEdge, gridEdge, expandedAdj, tailEdges, Nat.add_right_cancel_iff]

lemma cut_retained (mask : Fin 64) (word : List (Fin 64)) (u : GridRow ⊕ GridCell word.length) :
    isRetained (mask :: word) (cutGrid word.length u) ↔
      combinedPresent (fun r : GridRow => mask.val.testBit r.val) (isRetained word) u := by
  rcases u with r | ⟨i, r⟩ <;> simp [isRetained, cutGrid, combinedPresent]

/-- Reindexing vertices preserves edge-respecting colorings and connectivity. -/
lemma oneComponent_reindex {α β : Type*} (e : α ≃ β) (present : β → Prop)
    (adj : β → β → Prop) : OneComponent (fun r => present (e r)) (fun u v => adj (e u) (e v)) ↔
      OneComponent present adj := by
  constructor
  · intro h color hc u v hu hv
    have hu' : present (e (e.symm u)) := by simpa using hu
    have hv' : present (e (e.symm v)) := by simpa using hv
    have result := h (fun r => color (e r)) (fun a b h => hc _ _ h)
      (e.symm u) (e.symm v) hu' hv'
    simpa using result
  · intro h color hc u v hu hv
    have he : Respects adj (fun a => color (e.symm a)) := by
      intro a b hab
      apply hc
      simpa using hab
    simpa using h (fun a => color (e.symm a)) he (e u) (e v) hu hv

/-- A literal grid layout can be split at its first column, preserving the
actual surviving vertices and the selected edges on either side of the cut. -/
theorem cut_connected (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) :
    OneComponent (isRetained (mask :: word)) (undirectedGridEdge edges) ↔
      OneComponent (combinedPresent (fun r : GridRow => mask.val.testBit r.val) (isRetained word))
        (expandedAdj (oneColumn (edges 0).1) (undirectedGridEdge (tailEdges edges))
          (firstCrossing (edges 0).2)) := by
  have hp : (fun u => isRetained (mask :: word) (cutGrid word.length u)) =
      combinedPresent (fun r : GridRow => mask.val.testBit r.val) (isRetained word) :=
    funext fun u => propext (cut_retained mask word u)
  have hg : (fun u v => undirectedGridEdge edges (cutGrid word.length u) (cutGrid word.length v)) =
      expandedAdj (oneColumn (edges 0).1) (undirectedGridEdge (tailEdges edges))
        (firstCrossing (edges 0).2) :=
    funext fun u => funext fun v => propext (cut_adj edges u v)
  have h := (oneComponent_reindex (cutGrid word.length) (isRetained (mask :: word))
    (undirectedGridEdge edges)).symm
  rw [hp, hg] at h
  exact h

/-- The existing frontier contributes only edges within the first column.
The virtual edge relation remembers connectivity through columns already removed. -/
def gridWithFrontier (edges : ColumnEdgeArray n) (frontier : GridRow → GridRow → Prop)
    (u v : GridCell n) : Prop :=
  undirectedGridEdge edges u v ∨
    (u.1.val = 0 ∧ v.1.val = 0 ∧ frontier u.2 v.2)

def frontierColumn (vertical : Fin 32) (frontier : GridRow → GridRow → Prop)
    (r q : GridRow) : Prop :=
  oneColumn vertical r q ∨ frontier r q

lemma cut_frontier_adj (edges : ColumnEdgeArray (n + 1)) (frontier : GridRow → GridRow → Prop)
    (u v : GridRow ⊕ GridCell n) :
    gridWithFrontier edges frontier (cutGrid n u) (cutGrid n v) ↔
      expandedAdj (frontierColumn (edges 0).1 frontier) (undirectedGridEdge (tailEdges edges))
        (firstCrossing (edges 0).2) u v := by
  unfold gridWithFrontier
  rw [cut_adj]
  rcases u with r | ⟨i, r⟩ <;> rcases v with q | ⟨j, q⟩ <;>
    simp [cutGrid, expandedAdj, frontierColumn]

private lemma cut_frontier_connected (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) (frontier : GridRow → GridRow → Prop) :
    OneComponent (isRetained (mask :: word)) (gridWithFrontier edges frontier) ↔
      OneComponent (combinedPresent (fun r : GridRow => mask.val.testBit r.val) (isRetained word))
        (expandedAdj (frontierColumn (edges 0).1 frontier) (undirectedGridEdge (tailEdges edges))
          (firstCrossing (edges 0).2)) := by
  have hp : (fun u => isRetained (mask :: word) (cutGrid word.length u)) =
      combinedPresent (fun r : GridRow => mask.val.testBit r.val) (isRetained word) :=
    funext fun u => propext (cut_retained mask word u)
  have hg : (fun u v => gridWithFrontier edges frontier (cutGrid word.length u) (cutGrid word.length v)) =
      expandedAdj (frontierColumn (edges 0).1 frontier) (undirectedGridEdge (tailEdges edges))
        (firstCrossing (edges 0).2) :=
    funext fun u => funext fun v => propext (cut_frontier_adj edges frontier u v)
  have h := (oneComponent_reindex (cutGrid word.length) (isRetained (mask :: word))
    (gridWithFrontier edges frontier)).symm
  rw [hp, hg] at h
  exact h

/-- The cutoff exposes a new virtual edge when outgoing stubs lie in the
same component of the eliminated column and its prior frontier. -/
def nextFrontierRelation (vertical : Fin 32) (horizontal : Fin 64)
    (frontier : GridRow → GridRow → Prop) (r q : GridRow) : Prop :=
  horizontal.val.testBit r.val ∧ horizontal.val.testBit q.val ∧
    Relation.EqvGen (frontierColumn vertical frontier) r q

lemma compressedGrid_eq (edges : ColumnEdgeArray (n + 1)) (frontier : GridRow → GridRow → Prop) :
    reducedAdj (frontierColumn (edges 0).1 frontier) (undirectedGridEdge (tailEdges edges))
      (firstCrossing (edges 0).2) =
    gridWithFrontier (tailEdges edges) (nextFrontierRelation (edges 0).1 (edges 0).2 frontier) := by
  funext u v
  apply propext
  unfold reducedAdj gridWithFrontier
  apply or_congr Iff.rfl
  simp only [firstCrossing, nextFrontierRelation]
  constructor
  · rintro ⟨a, b, ⟨hu, rfl, ha⟩, hab, ⟨hv, rfl, hb⟩⟩
    exact ⟨hu, hv, ha, hb, hab⟩
  · rintro ⟨hu, hv, ha, hb, hab⟩
    exact ⟨u.2, v.2, ⟨hu, rfl, ha⟩, hab, ⟨hv, rfl, hb⟩⟩

/-- Connectivity of the selected grid edges reduces exactly to coverage of
each eliminated component and connectivity after the frontier update. -/
theorem grid_compression (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) (frontier : GridRow → GridRow → Prop)
    (hFirst : ∀ r q, frontierColumn (edges 0).1 frontier r q →
      mask.val.testBit r.val ∧ mask.val.testBit q.val)
    (hCross : ∀ r u, firstCrossing (edges 0).2 r u →
      mask.val.testBit r.val ∧ isRetained word u)
    (hTail : ∃ u, isRetained word u) :
    OneComponent (isRetained (mask :: word)) (gridWithFrontier edges frontier) ↔
      Covered (frontierColumn (edges 0).1 frontier) (firstCrossing (edges 0).2)
        (fun r => mask.val.testBit r.val) (isRetained word) ∧
      OneComponent (isRetained word) (gridWithFrontier (tailEdges edges)
        (nextFrontierRelation (edges 0).1 (edges 0).2 frontier)) := by
  rw [cut_frontier_connected, compression_iff _ _ _ _ _ hFirst hCross hTail, compressedGrid_eq]

/-- If all retained cells are in the first column, it is enough to check
connectivity within that column and its incoming frontier. -/
theorem grid_compression_last (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) (frontier : GridRow → GridRow → Prop)
    (hCross : ∀ r u, firstCrossing (edges 0).2 r u → isRetained word u)
    (hEmpty : ∀ u, ¬ isRetained word u) :
    OneComponent (isRetained (mask :: word)) (gridWithFrontier edges frontier) ↔
      OneComponent (fun r : GridRow => mask.val.testBit r.val) (frontierColumn (edges 0).1 frontier) := by
  rw [cut_frontier_connected, compression_empty_right _ _ _ _ _ hCross hEmpty]

end GridWidthSix
