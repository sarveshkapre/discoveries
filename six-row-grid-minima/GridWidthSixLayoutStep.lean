module

public import GridWidthSixLayout

@[expose] public section

namespace GridWidthSix

def HeadCompatible (state : FrontierIndex) (present : Fin 64) (tileEdges : Fin 32 × Fin 64) : Prop :=
  let pairs := frontierPairs state
  legalDegrees present pairs tileEdges.1 = true ∧
    (fun r : GridRow => tileEdges.2.val.testBit r.val) = forcedOutgoing present pairs tileEdges.1

private lemma pairs_empty_of_val (state : FrontierIndex) (h : state.val = 0 ∨ state.val = 1) :
    frontierPairs state = [] := by
  rcases h with h | h
  · have he : state = 0 := Fin.ext h
    rw [he, first_frontiers_empty.1]
  · have he : state = 1 := Fin.ext h
    rw [he, first_frontiers_empty.2]

private lemma outgoing_if_empty {state : FrontierIndex} {present : Fin 64} {edges : Fin 32 × Fin 64}
    (hPresent : present.val = 0) (h : HeadCompatible state present edges) :
    edges.1.val = 0 ∧ (state.val = 0 ∨ state.val = 1) ∧ edges.2.val = 0 := by
  obtain rfl : present = 0 := Fin.ext hPresent
  have hRead := legal_empty_column state edges.1 h.1
  refine ⟨hRead.1, hRead.2, (no_rows_iff_zero _).mp ?_⟩
  intro r
  have hr := congrFun h.2 r
  simpa [available, forcedOutgoing] using hr

private lemma head_empty_connected {state : FrontierIndex} {present : Fin 64} {word : List (Fin 64)}
    {edges : ColumnEdgeArray (word.length + 1)} (hPresent : present.val = 0)
    (hHead : HeadCompatible state present (edges 0)) (hTail : HasCells word) :
    OneComponent (isRetained (present :: word)) (gridWithFrontier edges (pairRelation (frontierPairs state))) ↔
      OneComponent (isRetained word) (gridWithFrontier (tailEdges edges) (pairRelation (frontierPairs state))) := by
  obtain ⟨_, hState, hHoriz⟩ := outgoing_if_empty hPresent hHead
  have hCross : ∀ r (u : GridCell word.length), ¬ firstCrossing (edges 0).2 r u := by
    intro r u h
    simpa [hHoriz] using h.2.2
  have hKeep : ∀ (r q : GridRow), frontierColumn (edges 0).1 (pairRelation (frontierPairs state)) r q →
      present.val.testBit r.val ∧ present.val.testBit q.val :=
    fun _ _ => legal_keeps_first_edge hHead.1
  rw [grid_compression present word edges (pairRelation (frontierPairs state)) hKeep
    (fun r u he => False.elim (hCross r u he)) hTail]
  have hCov : Covered (frontierColumn (edges 0).1 (pairRelation (frontierPairs state)))
      (firstCrossing (edges 0).2) (fun r => present.val.testBit r.val) (isRetained word) := by
    intro r hr
    simp [hPresent] at hr
  have hRel : nextFrontierRelation (edges 0).1 (edges 0).2 (pairRelation (frontierPairs state)) =
      pairRelation (frontierPairs state) := by
    funext r q
    apply propext
    simp [nextFrontierRelation, hHoriz, pairRelation, pairs_empty_of_val state hState]
  rw [hRel, and_iff_right hCov]

private lemma locallyClosed_false_of_two {present : Fin 64} {pairs : Incoming} {vertical : Fin 32}
    (hPresent : present.val ≠ 0) (hTwo : exactlyTwoStubs present pairs vertical = true) :
    locallyClosed present pairs vertical = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hClose
  obtain ⟨r, hR⟩ := (some_rows_iff_nonzero present).mpr hPresent
  obtain ⟨q, hQ, _⟩ := exists_outgoing_of_twoStubs hTwo hR
  have h0 := ((locallyClosed_iff _ _ _).mp hClose).2.1 q
  simp [h0] at hQ

private lemma live_next {state : FrontierIndex} {present : Fin 64}
    {edge : Fin 32 × Fin 64} (hPresent : present.val ≠ 0) (hState : state.val ≠ 1)
    (hHead : HeadCompatible state present edge)
    (hTwo : exactlyTwoStubs present (frontierPairs state) edge.1 = true) :
    ∃ next : FrontierIndex, 2 ≤ next.val ∧ structuralChoice present state edge.1 = some next.val ∧
      (fun r : GridRow => edge.2.val.testBit r.val) = incomingBit (frontierPairs next) ∧
      frontierPairs next = orderedPairs (frontierPairs state) edge.1
        (forcedOutgoing present (frontierPairs state) edge.1) := by
  let pairs := orderedPairs (frontierPairs state) edge.1 (forcedOutgoing present (frontierPairs state) edge.1)
  obtain ⟨hLo, hHi, hDP⟩ := live_pairIndex_valid state present edge.1 hPresent hState hHead.1 hTwo
  let next : FrontierIndex := ⟨pairIndex pairs, hHi⟩
  have hRead : frontierPairs next = pairs := hDP
  have hNotClose := locallyClosed_false_of_two hPresent hTwo
  refine ⟨next, hLo, ?_, ?_, hRead⟩
  · have hHeadDeg := hHead.1
    simp [structuralChoice, hPresent, hState, hHeadDeg, hNotClose, hTwo, next, pairs]
  · rw [hRead, hHead.2]
    exact funext fun r => (incomingBit_orderedPairs hTwo r).symm

private lemma mask_out_incoming_zero {next : FrontierIndex} {edge : Fin 32 × Fin 64}
    (hNext : next.val = 0 ∨ next.val = 1) (hOut : edge.2.val = 0) :
    (fun r : GridRow => edge.2.val.testBit r.val) = incomingBit (frontierPairs next) := by
  rw [pairs_empty_of_val next hNext]
  funext r
  simp [hOut, incomingBit]

private lemma hasCells_of_ready {word : List (Fin 64)} {edges : ColumnEdgeArray word.length} {state : FrontierIndex}
    (h : LayoutCompletes state word edges) (hne : state.val ≠ 1) : HasCells word := by
  have hOnly := h.2.2
  simp only [if_neg hne] at hOnly
  exact hOnly.1

private lemma noCells_of_finished {word : List (Fin 64)} {edges : ColumnEdgeArray word.length} {state : FrontierIndex}
    (h : LayoutCompletes state word edges) (he : state.val = 1) : ¬ HasCells word := by
  have hOnly := h.2.2
  simpa [he] using hOnly

private lemma outgoing_zero_of_closed {state : FrontierIndex} {present : Fin 64}
    {edge : Fin 32 × Fin 64} (hHead : HeadCompatible state present edge)
    (hClose : locallyClosed present (frontierPairs state) edge.1 = true) : edge.2.val = 0 := by
  apply (no_rows_iff_zero _).mp
  intro r
  have hr := congrFun hHead.2 r
  rw [((locallyClosed_iff _ _ _).mp hClose).2.1] at hr
  exact hr

private lemma degrees_of_follow {state next : FrontierIndex} {present : Fin 64} {word : List (Fin 64)}
    {edges : ColumnEdgeArray (word.length + 1)}
    (hHead : HeadCompatible state present (edges 0))
    (hNext : LayoutCompletes next word (tailEdges edges))
    (hIn : (fun r : GridRow => (edges 0).2.val.testBit r.val) = incomingBit (frontierPairs next)) :
    LayoutDegrees (present :: word) edges (incomingBit (frontierPairs state)) := by
  apply (grid_degrees_cut present word edges (frontierPairs state)).mpr
  refine ⟨hHead, ?_⟩
  rw [hIn]
  exact hNext.2.1

set_option maxHeartbeats 1000000 in
/-- A grid completion agrees exactly with one legal tile and a completion of
its unprocessed tail. -/
theorem layoutCompletes_step (state : FrontierIndex) (present : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) :
    LayoutCompletes state (present :: word) edges ↔
      HeadCompatible state present (edges 0) ∧ (word.length = 0 → (edges 0).2.val = 0) ∧
      ∃ next : FrontierIndex, structuralChoice present state (edges 0).1 = some next.val ∧
        LayoutCompletes next word (tailEdges edges) := by
  classical
  constructor
  · rintro ⟨hB, hD, hState⟩
    obtain ⟨hHead, hTailDeg⟩ := (grid_degrees_cut present word edges (frontierPairs state)).mp hD
    obtain ⟨hFirstB, hLastB⟩ := (lastBoundary_cut edges).mp hB
    refine ⟨hHead, hFirstB, ?_⟩
    by_cases hPresent : present.val = 0
    · obtain ⟨hV, hNum, hOut⟩ := outgoing_if_empty hPresent hHead
      refine ⟨state, ?_, hLastB, ?_, ?_⟩
      · rcases hNum with hNum | hNum <;> simp [structuralChoice, hPresent, hV, hNum]
      · rwa [← mask_out_incoming_zero hNum hOut]
      · by_cases hDone : state.val = 1
        · simp only [if_pos hDone] at hState ⊢
          exact fun h => hState ((grid_has_cells_cons present word).mpr (.inr h))
        · simp only [if_neg hDone] at hState ⊢
          have hTail := ((grid_has_cells_cons present word).mp hState.1).resolve_left (not_not_intro hPresent)
          exact ⟨hTail, (head_empty_connected hPresent hHead hTail).mp hState.2⟩
    · have hCell := (grid_has_cells_cons present word).mpr (.inl hPresent)
      have hNotDone : state.val ≠ 1 := by
        intro hDone
        simp only [if_pos hDone] at hState
        exact hState hCell
      simp only [if_neg hNotDone] at hState
      have hFirst := fun r q => legal_keeps_first_edge hHead.1 (r := r) (q := q)
      have hCross := fun r u => degree_keeps_crossing hD (r := r) (v := u)
      by_cases hTail : HasCells word
      · obtain ⟨hCov, _⟩ := (grid_compression present word edges (pairRelation (frontierPairs state))
          hFirst hCross hTail).mp hState.2
        have hTouch := (touchesOutgoing_iff present (frontierPairs state) (edges 0).1).mpr (by
          intro r hr
          obtain ⟨q, u, hReach, hCrosses, _⟩ := hCov r hr
          exact ⟨q, (congrFun hHead.2 q).symm.trans hCrosses.2.2, hReach⟩)
        have hTwo := coverage_gives_two state present (edges 0).1 hHead.1 hTouch
        obtain ⟨next, hLo, hChoice, hOutIn, hPairs⟩ := live_next hPresent hNotDone hHead hTwo
        refine ⟨next, hChoice, hLastB, ?_, ?_⟩
        · rwa [← hOutIn]
        · simp only [if_neg (show next.val ≠ 1 by omega)]
          refine ⟨hTail, ?_⟩
          rw [hPairs]
          exact (localCompression present word edges (frontierPairs state)
            hFirst hCross hTail (congrFun hHead.2) hTwo).mp hState.2
      · have hOut := no_tail_forces_zero_horizontal hB hD hTail
        have hClose : locallyClosed present (frontierPairs state) (edges 0).1 = true := by
          apply (locallyClosed_iff _ _ _).mpr
          refine ⟨(some_rows_iff_nonzero present).mpr hPresent, ?_, ?_⟩
          · intro r
            simpa [hOut] using (congrFun hHead.2 r).symm
          · exact (grid_compression_last present word edges (pairRelation (frontierPairs state))
              (fun r u he => (hCross r u he).2) (fun u hu => hTail ⟨u, hu⟩)).mp hState.2
        refine ⟨1, ?_, hLastB, ?_, hTail⟩
        · have hL := hHead.1
          simp [structuralChoice, hPresent, hNotDone, hL, hClose]
        · rwa [← mask_out_incoming_zero (.inr rfl) hOut]
  · rintro ⟨hHead, hFirstB, next, hChoice, hTail⟩
    have hBoundary := boundary_from_tail hTail.1 hFirstB
    by_cases hPresent : present.val = 0
    · obtain ⟨hV, hNum, hOut⟩ := outgoing_if_empty hPresent hHead
      have hEq : next = state := by
        apply Fin.ext
        rcases hNum with hNum | hNum <;> simpa [structuralChoice, hPresent, hV, hNum] using hChoice.symm
      subst next
      have hD := degrees_of_follow hHead hTail (mask_out_incoming_zero hNum hOut)
      refine ⟨hBoundary, hD, ?_⟩
      by_cases hDone : state.val = 1
      · simp [hDone, grid_has_cells_cons, hPresent]
        exact noCells_of_finished hTail hDone
      · have hHave := hasCells_of_ready hTail hDone
        have hConn := hTail.2.2
        simp only [if_neg hDone] at hConn ⊢
        exact ⟨(grid_has_cells_cons present word).mpr (.inr hHave),
          (head_empty_connected hPresent hHead hHave).mpr hConn.2⟩
    · have hNotDone : state.val ≠ 1 := by
        intro hDone
        simp [structuralChoice, hPresent, hDone] at hChoice
      have hHave := (grid_has_cells_cons present word).mpr (.inl hPresent)
      by_cases hClose : locallyClosed present (frontierPairs state) (edges 0).1 = true
      · have hL := hHead.1
        have hEq : next.val = 1 := by
          simpa [structuralChoice, hPresent, hNotDone, hL, hClose] using hChoice.symm
        have hOut := outgoing_zero_of_closed hHead hClose
        have hD := degrees_of_follow hHead hTail (mask_out_incoming_zero (.inr hEq) hOut)
        refine ⟨hBoundary, hD, ?_⟩
        simp only [if_neg hNotDone]
        refine ⟨hHave, ?_⟩
        apply (grid_compression_last present word edges (pairRelation (frontierPairs state))
          (fun r u he => (degree_keeps_crossing hD he).2) (fun u hu => noCells_of_finished hTail hEq ⟨u, hu⟩)).mpr
        exact ((locallyClosed_iff _ _ _).mp hClose).2.2
      · have hL := hHead.1
        have hCloseFalse : locallyClosed present (frontierPairs state) (edges 0).1 = false :=
          Bool.eq_false_of_not_eq_true hClose
        have hTwo : exactlyTwoStubs present (frontierPairs state) (edges 0).1 = true := by
          by_contra hn
          have hz := Bool.eq_false_of_not_eq_true hn
          simp [structuralChoice, hPresent, hNotDone, hL, hCloseFalse, hz] at hChoice
        obtain ⟨t, hLo, htChoice, hOutIn, hPairs⟩ := live_next hPresent hNotDone hHead hTwo
        have he : t = next := Fin.ext (Option.some.inj (htChoice.symm.trans hChoice))
        subst t
        have hNextNotDone : next.val ≠ 1 := by omega
        have hHaveTail := hasCells_of_ready hTail hNextNotDone
        have hD := degrees_of_follow hHead hTail hOutIn
        refine ⟨hBoundary, hD, ?_⟩
        simp only [if_neg hNotDone]
        refine ⟨hHave, ?_⟩
        apply (localCompression present word edges (frontierPairs state)
          (fun _ _ => legal_keeps_first_edge hL)
          (fun _ _ => degree_keeps_crossing hD) hHaveTail (congrFun hHead.2) hTwo).mpr
        have hh := hTail.2.2
        simp only [if_neg hNextNotDone, hPairs] at hh
        exact hh.2

end GridWidthSix
