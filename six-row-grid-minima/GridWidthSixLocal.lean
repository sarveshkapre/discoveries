module

public import GridWidthSixRowConnectivity

@[expose] public section

namespace GridWidthSix

open Relation

abbrev Incoming := List (ℕ × ℕ)

/-- A row has one incoming stub precisely when it appears in a frontier pair. -/
def incomingBit (pairs : Incoming) (r : GridRow) : Bool :=
  pairs.any fun p => p.1 == r.val || p.2 == r.val

/-- Degree supplied by incoming stubs and the selected vertical edges. -/
def degreeBeforeOutgoing (pairs : Incoming) (vertical : Fin 32) (r : GridRow) : ℕ :=
  (incomingBit pairs r).toNat + (vertical.val.testBit r.val).toNat +
    (r.val != 0 && vertical.val.testBit (r.val - 1)).toNat

def available (present : Fin 64) (r : GridRow) : Bool := present.val.testBit r.val

def forcedOutgoing (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) (r : GridRow) : Bool :=
  available present r && degreeBeforeOutgoing pairs vertical r == 1

def rowList := List.finRange 6

def legalDegrees (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) : Bool :=
  rowList.all fun r =>
    if available present r then degreeBeforeOutgoing pairs vertical r == 1 ||
      degreeBeforeOutgoing pairs vertical r == 2 else degreeBeforeOutgoing pairs vertical r == 0

theorem legalDegrees_iff {present : Fin 64} {pairs : Incoming} {vertical : Fin 32}
    {outgoing : GridRow → Bool} :
    (∀ r, degreeBeforeOutgoing pairs vertical r + (outgoing r).toNat =
      2 * (available present r).toNat) ↔
      legalDegrees present pairs vertical = true ∧ outgoing = forcedOutgoing present pairs vertical := by
  simp only [legalDegrees, rowList, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h
    refine ⟨?_, funext ?_⟩
    · intro r
      obtain ⟨h, _⟩ := (degree_forces (available present r) (outgoing r) _).mp (h r)
      by_cases hr : available present r = true
      · simpa [hr] using h
      · have hf : available present r = false := Bool.eq_false_of_not_eq_true hr
        simpa [hf] using h
    · intro r
      exact ((degree_forces (available present r) (outgoing r) _).mp (h r)).2
  · rintro ⟨h, rfl⟩ r
    apply (degree_forces (available present r) (forcedOutgoing present pairs vertical r) _).mpr
    refine ⟨?_, rfl⟩
    specialize h r
    by_cases hr : available present r = true
    · simpa [hr] using h
    · have hf : available present r = false := Bool.eq_false_of_not_eq_true hr
      simpa [hf] using h

/-- Each outgoing pair is recorded with the smaller row first. -/
def orderedPairs (pairs : Incoming) (vertical : Fin 32) (outgoing : GridRow → Bool) : Incoming :=
  rowList.flatMap fun r => rowList.filterMap fun q =>
    if r < q ∧ outgoing r = true ∧ outgoing q = true ∧ rowReach pairs vertical r q = true then
      some (r.val, q.val) else none

theorem mem_orderedPairs {pairs : Incoming} {vertical : Fin 32} {outgoing : GridRow → Bool}
    {r q : GridRow} : (r.val, q.val) ∈ orderedPairs pairs vertical outgoing ↔
      r < q ∧ outgoing r = true ∧ outgoing q = true ∧
        EqvGen (frontierColumn vertical (pairRelation pairs)) r q := by
  simp only [orderedPairs, rowList, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    split at h
    · rename_i hcond
      have he := Option.some.inj h
      have hA : a = r := Fin.ext (congrArg Prod.fst he)
      have hB : b = q := Fin.ext (congrArg Prod.snd he)
      subst a b
      exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, (rowReach_iff _ _ _ _).mp hcond.2.2.2⟩
    · contradiction
  · rintro ⟨h, ha, hb, hr⟩
    exact ⟨r, q, by simp [h, ha, hb, (rowReach_iff _ _ _ _).mpr hr]⟩

/-- Replacing the outgoing connectivity relation by its off-diagonal pairs
changes only loops, which impose no constraint on connectivity. -/
theorem orderedPairs_iff {pairs : Incoming} {vertical : Fin 32} {outgoing : Fin 64}
    {r q : GridRow} (hne : r ≠ q) :
    pairRelation (orderedPairs pairs vertical (fun u => outgoing.val.testBit u.val)) r q ↔
      nextFrontierRelation vertical outgoing (pairRelation pairs) r q := by
  rw [pairRelation, mem_orderedPairs, mem_orderedPairs]
  constructor
  · rintro (⟨_, hr, hq, he⟩ | ⟨_, hq, hr, he⟩)
    · exact ⟨hr, hq, he⟩
    · exact ⟨hr, hq, he.symm _ _⟩
  · rintro ⟨hr, hq, he⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact .inl ⟨hlt, hr, hq, he⟩
    · exact .inr ⟨hgt, hq, hr, he.symm _ _⟩

/-- Closing a cycle is valid precisely when all retained rows are connected
and there are no outgoing stubs. -/
def locallyClosed (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) : Bool :=
  (rowList.any (available present)) &&
  (rowList.all fun r => !(forcedOutgoing present pairs vertical r)) &&
  (rowList.all fun r => rowList.all fun q =>
    !(available present r && available present q) || rowReach pairs vertical r q)

/-- Component checking for a live frontier. The outgoing rows in the same
component are the two physical stubs that survive the cutoff. -/
def exactlyTwoStubs (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) : Bool :=
  rowList.all fun r =>
    !(available present r) ||
      ((rowList.filter fun q => forcedOutgoing present pairs vertical q &&
        rowReach pairs vertical r q).length == 2)

theorem locallyClosed_iff (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) :
    locallyClosed present pairs vertical = true ↔
      (∃ r, available present r = true) ∧
      (∀ r, forcedOutgoing present pairs vertical r = false) ∧
      OneComponent (fun r => available present r) (frontierColumn vertical (pairRelation pairs)) := by
  unfold locallyClosed
  rw [oneComponent_iff_eqvGen]
  simp only [Bool.and_eq_true, List.any_eq_true, rowList, List.mem_finRange, true_and,
    List.all_eq_true, true_implies, Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_false_imp,
    rowReach_iff]
  constructor
  · rintro ⟨⟨hne, hz⟩, hc⟩
    exact ⟨hne, hz, fun r q hr hq => (hc r q).resolve_left (by simp [hr, hq])⟩
  · rintro ⟨hne, hz, hc⟩
    refine ⟨⟨hne, hz⟩, ?_⟩
    intro r q
    by_cases hr : available present r = true <;> by_cases hq : available present q = true
    · exact .inr (hc r q hr hq)
    · exact .inl (by simpa [hr] using hq)
    · exact .inl (by simp [Bool.eq_false_of_not_eq_true hr])
    · exact .inl (by simp [Bool.eq_false_of_not_eq_true hr])

theorem exists_outgoing_of_twoStubs {present : Fin 64} {pairs : Incoming} {vertical : Fin 32}
    (h : exactlyTwoStubs present pairs vertical = true) {r : GridRow} (hr : available present r = true) :
    ∃ q, forcedOutgoing present pairs vertical q = true ∧
      EqvGen (frontierColumn vertical (pairRelation pairs)) r q := by
  unfold exactlyTwoStubs at h
  have hLength := List.all_eq_true.mp h r (List.mem_finRange _)
  simp only [hr, Bool.not_true, Bool.false_or, beq_iff_eq] at hLength
  generalize hCandidates : rowList.filter
    (fun q => forcedOutgoing present pairs vertical q && rowReach pairs vertical r q) = candidates
    at hLength
  cases candidates with
  | nil => simp at hLength
  | cons q qs =>
    have hm : q ∈ rowList.filter
        (fun q => forcedOutgoing present pairs vertical q && rowReach pairs vertical r q) := by
      simp [hCandidates]
    have hq := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, rowReach_iff] at hq
    exact ⟨q, hq⟩

private theorem component_congr_off_diagonal {α : Type*} (present : α → Prop)
    (a b : α → α → Prop) (h : ∀ u v, u ≠ v → (a u v ↔ b u v)) :
    OneComponent present a ↔ OneComponent present b := by
  classical
  have res (color : α → Bool) : Respects a color ↔ Respects b color := by
    constructor
    · intro hA u v hb
      by_cases he : u = v
      · subst v
        rfl
      · exact hA u v ((h u v he).mpr hb)
    · intro hB u v ha
      by_cases he : u = v
      · subst v
        rfl
      · exact hB u v ((h u v he).mp ha)
  unfold OneComponent
  simp only [res]

/-- A legal live tile preserves connectivity on the literal tail grid and
replaces the old frontier with its outgoing rows paired by component. -/
theorem localCompression (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) (pairs : Incoming)
    (hFirst : ∀ r q, frontierColumn (edges 0).1 (pairRelation pairs) r q →
      available mask r ∧ available mask q)
    (hCross : ∀ r u, firstCrossing (edges 0).2 r u →
      available mask r ∧ isRetained word u)
    (hTail : ∃ u, isRetained word u)
    (hOutgoing : ∀ r, (edges 0).2.val.testBit r.val = forcedOutgoing mask pairs (edges 0).1 r)
    (hLive : exactlyTwoStubs mask pairs (edges 0).1 = true) :
    OneComponent (isRetained (mask :: word)) (gridWithFrontier edges (pairRelation pairs)) ↔
      OneComponent (isRetained word) (gridWithFrontier (tailEdges edges)
        (pairRelation (orderedPairs pairs (edges 0).1 (forcedOutgoing mask pairs (edges 0).1)))) := by
  rw [grid_compression mask word edges (pairRelation pairs) hFirst hCross hTail]
  have cov : Covered (frontierColumn (edges 0).1 (pairRelation pairs)) (firstCrossing (edges 0).2)
      (fun r : GridRow => mask.val.testBit r.val) (isRetained word) := by
    intro r hr
    obtain ⟨q, hq, hrq⟩ := exists_outgoing_of_twoStubs hLive hr
    obtain ⟨u, _⟩ := hTail
    let v : GridCell word.length := (⟨0, Nat.zero_lt_of_lt u.1.isLt⟩, q)
    have vCross : firstCrossing (edges 0).2 q v := ⟨rfl, rfl, by rwa [hOutgoing]⟩
    exact ⟨q, v, hrq, vCross, (hCross q v vCross).2⟩
  simp only [cov, true_and]
  apply component_congr_off_diagonal
  intro a b hab
  unfold gridWithFrontier
  apply or_congr Iff.rfl
  have hFun : (fun r : GridRow => (edges 0).2.val.testBit r.val) =
      forcedOutgoing mask pairs (edges 0).1 := funext hOutgoing
  have hRel (ha : a.1.val = 0) (hb : b.1.val = 0) :
      nextFrontierRelation (edges 0).1 (edges 0).2 (pairRelation pairs) a.2 b.2 ↔
        pairRelation (orderedPairs pairs (edges 0).1 (forcedOutgoing mask pairs (edges 0).1)) a.2 b.2 := by
    have hne : a.2 ≠ b.2 := by
      intro hr
      exact hab (Prod.ext (Fin.ext (ha.trans hb.symm)) hr)
    rw [← hFun]
    exact (orderedPairs_iff hne).symm
  exact ⟨fun ⟨ha, hb, h⟩ => ⟨ha, hb, (hRel ha hb).mp h⟩,
    fun ⟨ha, hb, h⟩ => ⟨ha, hb, (hRel ha hb).mpr h⟩⟩

/-- Degree of a retained cell in a tail, including its incident edge from
the already-eliminated prefix when it lies in the first column. -/
def degreeWithIncoming (edges : ColumnEdgeArray n) (incoming : GridRow → Bool) (u : GridCell n) : ℕ :=
  selectedDegree edges u + if u.1.val = 0 then (incoming u.2).toNat else 0

lemma firstDegree (edges : ColumnEdgeArray (n + 1)) (pairs : Incoming) (r : GridRow) :
    degreeWithIncoming edges (incomingBit pairs) (0, r) =
      degreeBeforeOutgoing pairs (edges 0).1 r + ((edges 0).2.val.testBit r.val).toNat := by
  simp [degreeWithIncoming, selectedDegree, degreeBeforeOutgoing]
  omega

lemma tailDegree (edges : ColumnEdgeArray (n + 1)) (incoming : GridRow → Bool) (i : Fin n) (r : GridRow) :
    degreeWithIncoming edges incoming (i.succ, r) =
      degreeWithIncoming (tailEdges edges) (fun r => (edges 0).2.val.testBit r.val) (i, r) := by
  simp [degreeWithIncoming, selectedDegree, tailEdges]
  by_cases hi : i.val = 0
  · simp [hi]
  · simp [hi]
    have hPred : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) =
        (⟨i.val, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    rw [hPred]

/-- The degree-two constraints separate into the first tile and its tail. -/
theorem grid_degrees_cut (mask : Fin 64) (word : List (Fin 64))
    (edges : ColumnEdgeArray (word.length + 1)) (pairs : Incoming) :
    (∀ u, degreeWithIncoming edges (incomingBit pairs) u =
      if isRetained (mask :: word) u then 2 else 0) ↔
      (legalDegrees mask pairs (edges 0).1 = true ∧
        (fun r : GridRow => (edges 0).2.val.testBit r.val) =
          forcedOutgoing mask pairs (edges 0).1) ∧
      (∀ u, degreeWithIncoming (tailEdges edges) (fun r => (edges 0).2.val.testBit r.val) u =
        if isRetained word u then 2 else 0) := by
  constructor
  · intro h
    refine ⟨legalDegrees_iff.mp ?_, ?_⟩
    · intro r
      have hd := h (0, r)
      rw [firstDegree] at hd
      have hr : isRetained (mask :: word) (0, r) ↔ available mask r = true := Iff.rfl
      cases hv : available mask r <;> simpa [hr, hv] using hd
    · rintro ⟨i, r⟩
      have hD := h (i.succ, r)
      rw [tailDegree] at hD
      exact hD
  · rintro ⟨hHead, hTail⟩ ⟨i, r⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [firstDegree]
      have hd := legalDegrees_iff.mpr hHead r
      have hr : isRetained (mask :: word) (0, r) ↔ available mask r = true := Iff.rfl
      cases hv : available mask r <;> simpa [hr, hv] using hd
    · rw [tailDegree]
      exact hTail (j, r)

lemma incomingBit_of_pair {pairs : Incoming} {r q : GridRow} (h : pairRelation pairs r q) :
    incomingBit pairs r = true ∧ incomingBit pairs q = true := by
  unfold incomingBit
  rw [List.any_eq_true, List.any_eq_true]
  rcases h with h | h
  · exact ⟨⟨(r.val, q.val), h, by simp⟩, ⟨(r.val, q.val), h, by simp⟩⟩
  · exact ⟨⟨(q.val, r.val), h, by simp⟩, ⟨(q.val, r.val), h, by simp⟩⟩

lemma legal_keeps_first_edge {mask : Fin 64} {pairs : Incoming} {vertical : Fin 32}
    (hLegal : legalDegrees mask pairs vertical = true)
    {r q : GridRow} (he : frontierColumn vertical (pairRelation pairs) r q) :
    available mask r = true ∧ available mask q = true := by
  have inserted : ∀ s, 0 < degreeBeforeOutgoing pairs vertical s → available mask s = true := by
    intro s hs
    have h := List.all_eq_true.mp hLegal s (List.mem_finRange _)
    cases hR : available mask s
    · simp [hR] at h
      omega
    · rfl
  apply And.intro <;> apply inserted
  · rcases he with (⟨_, h⟩ | ⟨hDel, h⟩) | h
    · simp only [degreeBeforeOutgoing, h, Bool.toNat_true]
      omega
    · have hNZ : (r.val != 0) = true := bne_iff_ne.mpr (by omega)
      have hPrev : r.val - 1 = q.val := by omega
      simp only [degreeBeforeOutgoing, hNZ, hPrev, h, Bool.and_self, Bool.toNat_true]
      omega
    · simp only [degreeBeforeOutgoing, (incomingBit_of_pair h).1, Bool.toNat_true]
      omega
  · rcases he with (⟨hDel, h⟩ | ⟨_, h⟩) | h
    · have hNZ : (q.val != 0) = true := bne_iff_ne.mpr (by omega)
      have hPrev : q.val - 1 = r.val := by omega
      simp only [degreeBeforeOutgoing, hNZ, hPrev, h, Bool.and_self, Bool.toNat_true]
      omega
    · simp only [degreeBeforeOutgoing, h, Bool.toNat_true]
      omega
    · simp only [degreeBeforeOutgoing, (incomingBit_of_pair h).2, Bool.toNat_true]
      omega

lemma degree_keeps_crossing {mask : Fin 64} {word : List (Fin 64)}
    {edges : ColumnEdgeArray (word.length + 1)} {pairs : Incoming}
    (hDegree : ∀ u, degreeWithIncoming edges (incomingBit pairs) u =
      if isRetained (mask :: word) u then 2 else 0)
    {r : GridRow} {v : GridCell word.length} (h : firstCrossing (edges 0).2 r v) :
    available mask r = true ∧ isRetained word v := by
  have he : gridEdge edges (0, r) (v.1.succ, v.2) := .inr ⟨by simpa using h.1, h.2.1, h.2.2⟩
  have hPos := edgeEndsPositive he
  have hR : ∀ u, 0 < selectedDegree edges u → isRetained (mask :: word) u := by
    intro u hu
    by_contra hNo
    have hh := hDegree u
    simp only [if_neg hNo, degreeWithIncoming] at hh
    omega
  exact ⟨hR _ hPos.1, hR _ hPos.2⟩

/-- After taking a live step, the two endpoints in each recorded pair are
exactly the rows with outgoing stubs. -/
theorem incomingBit_orderedPairs {present : Fin 64} {pairs : Incoming} {vertical : Fin 32}
    (hLive : exactlyTwoStubs present pairs vertical = true) (r : GridRow) :
    incomingBit (orderedPairs pairs vertical (forcedOutgoing present pairs vertical)) r =
      forcedOutgoing present pairs vertical r := by
  apply Bool.eq_iff_iff.mpr
  unfold incomingBit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hBounds : a < 6 ∧ b < 6 := by
      unfold orderedPairs rowList at hab
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and] at hab
      obtain ⟨u, v, h⟩ := hab
      split at h
      · have he := Option.some.inj h
        have hA : u.val = a := congrArg Prod.fst he
        have hB : v.val = b := congrArg Prod.snd he
        exact ⟨hA ▸ u.isLt, hB ▸ v.isLt⟩
      · contradiction
    let u : GridRow := ⟨a, hBounds.1⟩
    let v : GridRow := ⟨b, hBounds.2⟩
    have hPair := (mem_orderedPairs (r := u) (q := v)).mp hab
    rcases h with h | h
    · have hu : u = r := Fin.ext h
      exact hu ▸ hPair.2.1
    · have hv : v = r := Fin.ext h
      exact hv ▸ hPair.2.2.1
  · intro hR
    have hAvail : available present r = true := by
      unfold forcedOutgoing at hR
      simp only [Bool.and_eq_true] at hR
      exact hR.1
    have hLength := List.all_eq_true.mp hLive r (List.mem_finRange _)
    simp only [hAvail, Bool.not_true, Bool.false_or, beq_iff_eq] at hLength
    let cand := rowList.filter
      (fun q => forcedOutgoing present pairs vertical q && rowReach pairs vertical r q)
    have hCount : cand.length = 2 := hLength
    have hNoDup : cand.Nodup := (List.nodup_finRange _).filter _
    have hNe : ∃ q ∈ cand, q ≠ r := by
      obtain ⟨u, v, hCand⟩ := List.length_eq_two.mp hCount
      have uv : u ≠ v := by
        intro h
        subst v
        simp [hCand] at hNoDup
      by_cases h : u = r
      · exact ⟨v, by simp [hCand], by grind⟩
      · exact ⟨u, by simp [hCand], h⟩
    obtain ⟨q, hm, hn⟩ := hNe
    have hq := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, rowReach_iff] at hq
    rcases lt_or_gt_of_ne hn with hLt | hGt
    · exact ⟨(q.val, r.val), mem_orderedPairs.mpr ⟨hLt, hq.1, hR, hq.2.symm _ _⟩, by simp⟩
    · exact ⟨(r.val, q.val), mem_orderedPairs.mpr ⟨hGt, hR, hq.1, hq.2⟩, by simp⟩

end GridWidthSix
