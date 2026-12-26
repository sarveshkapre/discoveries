module

public import GridWidthSixLayoutStep

@[expose] public section

namespace GridWidthSix

abbrev VerticalPlan (word : List (Fin 64)) := Fin word.length → Fin 32

def checkedChoice (present : Fin 64) (last : FrontierIndex) (v : Fin 32) : Option FrontierIndex :=
  (structuralChoice present last v).bind fun t => if h : t < 52 then some ⟨t, h⟩ else none

lemma checkedChoice_iff {present : Fin 64} {last next : FrontierIndex} {v : Fin 32} :
    checkedChoice present last v = some next ↔ structuralChoice present last v = some next.val := by
  unfold checkedChoice
  cases h : structuralChoice present last v with
  | none => simp
  | some t =>
    by_cases ht : t < 52
    · simp [ht, Fin.ext_iff]
    · simp only [Option.bind_some, dif_neg ht, reduceCtorEq, false_iff, Option.some.injEq]
      intro he
      exact ht (he.symm ▸ next.isLt)

def followPlan (state : FrontierIndex) : (word : List (Fin 64)) → VerticalPlan word → Option FrontierIndex
  | [], _ => some state
  | mask :: tail, vertical =>
    (checkedChoice mask state (vertical 0)).bind fun next =>
      followPlan next tail (fun i => vertical i.succ)

def rowMask (f : GridRow → Bool) : Fin 64 :=
  let bv := BitVec.ofBoolListLE (List.ofFn f)
  ⟨bv.toNat, by simpa using bv.isLt⟩

private lemma rowMask_spec (f : GridRow → Bool) (r : GridRow) : (rowMask f).val.testBit r.val = f r := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD r.val = f r
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos r.isLt]
  rfl

private lemma choice_legal {present : Fin 64} {last next : FrontierIndex} {v : Fin 32}
    (h : structuralChoice present last v = some next.val) :
    legalDegrees present (frontierPairs last) v = true := by
  by_cases hPresent : present.val = 0
  · have hSplit : v.val = 0 ∧ (last.val = 0 ∨ last.val = 1) := by
      simp [structuralChoice, hPresent] at h
      exact ⟨congrArg Fin.val h.1.1, h.1.2.imp (congrArg Fin.val) id⟩
    obtain rfl : present = 0 := Fin.ext hPresent
    obtain rfl : v = 0 := Fin.ext hSplit.1
    exact legal_zero_for_empty last hSplit.2
  · by_contra hNo
    have hFalse := Bool.eq_false_of_not_eq_true hNo
    by_cases hLast : last.val = 1 <;> simp [structuralChoice, hPresent, hLast, hFalse] at h

private lemma closing_has_no_stubs {present : Fin 64} {last : FrontierIndex} {v : Fin 32}
    (h : structuralChoice present last v = some 1) :
    ∀ r, forcedOutgoing present (frontierPairs last) v r = false := by
  by_cases hPresent : present.val = 0
  · intro r
    simp [forcedOutgoing, available, hPresent]
  · have hLast : last.val ≠ 1 := by
      intro he
      simp [structuralChoice, hPresent, he] at h
    have hL := choice_legal (next := 1) h
    by_cases hClose : locallyClosed present (frontierPairs last) v = true
    · exact ((locallyClosed_iff _ _ _).mp hClose).2.1
    · have hC := Bool.eq_false_of_not_eq_true hClose
      by_cases hTwo : exactlyTwoStubs present (frontierPairs last) v = true
      · have hi := (live_pairIndex_valid last present v hPresent hLast hL hTwo).1
        simp [structuralChoice, hPresent, hLast, hL, hC, hTwo] at h
        omega
      · have hT := Bool.eq_false_of_not_eq_true hTwo
        simp [structuralChoice, hPresent, hLast, hL, hC, hT] at h

def joinLayout (head : Fin 32 × Fin 64) (tail : ColumnEdgeArray n) : ColumnEdgeArray (n + 1) :=
  Fin.cases head tail

private lemma joinLayout_head (head : Fin 32 × Fin 64) (tail : ColumnEdgeArray n) :
    joinLayout head tail 0 = head := by simp [joinLayout]

private lemma joinLayout_tail (head : Fin 32 × Fin 64) (tail : ColumnEdgeArray n) :
    tailEdges (joinLayout head tail) = tail := by
  funext i
  simp [tailEdges, joinLayout]

set_option maxHeartbeats 1000000 in
/-- An accepted vertical-only history has a literal edge-set realization,
and every literal completion gives one accepted history. -/
theorem followPlan_completes (word : List (Fin 64)) (vertical : VerticalPlan word) (state : FrontierIndex) :
    followPlan state word vertical = some 1 ↔
      ∃ edges : ColumnEdgeArray word.length,
        (∀ i, (edges i).1 = vertical i) ∧ LayoutCompletes state word edges := by
  induction word generalizing state with
  | nil =>
    constructor
    · intro h
      have hEq : state.val = 1 := congrArg Fin.val (Option.some.inj h)
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        (layoutCompletes_nil state _).mpr hEq⟩
    · rintro ⟨edges, _, h⟩
      have hEq := (layoutCompletes_nil state edges).mp h
      exact congrArg some (Fin.ext hEq)
  | cons mask tail ih =>
    constructor
    · intro hp
      change ((checkedChoice mask state (vertical 0)).bind fun next =>
        followPlan next tail (fun i => vertical i.succ)) = some 1 at hp
      cases hs : checkedChoice mask state (vertical 0) with
      | none => simp [hs] at hp
      | some next =>
        have hf : followPlan next tail (fun i => vertical i.succ) = some 1 := by simpa [hs] using hp
        obtain ⟨tailLayout, hVert, hTail⟩ := (ih _ next).mp hf
        have hRaw := checkedChoice_iff.mp hs
        let outgoing := rowMask (forcedOutgoing mask (frontierPairs state) (vertical 0))
        let layout := joinLayout (vertical 0, outgoing) tailLayout
        have h0 : layout 0 = (vertical 0, outgoing) := joinLayout_head _ _
        have hRest : tailEdges layout = tailLayout := joinLayout_tail _ _
        have hLocal : HeadCompatible state mask (layout 0) := by
          rw [h0]
          exact ⟨choice_legal hRaw, funext (rowMask_spec _)⟩
        have hb (hLen : tail.length = 0) : (layout 0).2.val = 0 := by
          have nextVal : next.val = 1 := by
            cases tail with
            | nil => exact (layoutCompletes_nil next tailLayout).mp hTail
            | cons hd tl => simp at hLen
          rw [h0]
          apply (no_rows_iff_zero _).mp
          intro r
          have hStop : structuralChoice mask state (vertical 0) = some 1 := by rwa [nextVal] at hRaw
          exact (rowMask_spec _ _).trans (closing_has_no_stubs hStop r)
        refine ⟨layout, ?_, (layoutCompletes_step state mask tail layout).mpr ⟨hLocal, hb, next, ?_, ?_⟩⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h0]
          · exact hVert j
        · rwa [h0]
        · rwa [hRest]
    · rintro ⟨layout, hVert, hLayout⟩
      obtain ⟨_, _, next, hStep, hTail⟩ := (layoutCompletes_step state mask tail layout).mp hLayout
      have ht : followPlan next tail (fun i => vertical i.succ) = some 1 :=
        (ih _ next).mpr ⟨tailEdges layout, fun i => hVert i.succ, hTail⟩
      have hv0 := hVert 0
      change ((checkedChoice mask state (vertical 0)).bind fun t =>
        followPlan t tail (fun i => vertical i.succ)) = some 1
      rw [← hv0, checkedChoice_iff.mpr hStep]
      exact ht

end GridWidthSix
