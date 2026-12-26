module

public import NormalizationData

@[expose] public section

namespace RainbowTen

def decodeEdge (e : ℕ) : Edge := (Fin.ofNat 10 (e / 10), Fin.ofNat 10 e)

def decodeEdges (es : List ℕ) : Finset Edge :=
  (es.map decodeEdge).toFinset

def secondFactor (case : Bool) : Finset Edge :=
  if case then decodeEdges [3, 12, 49, 56, 78]
  else decodeEdges [9, 12, 34, 56, 78]

def thirdRepresentatives (case : Bool) : List (List ℕ) :=
  if case then thirdSplitRepresentatives else thirdCycleRepresentatives

def thirdRows (case : Bool) : List Row :=
  if case then thirdSplitRows else thirdCycleRows

def Row.vertex (r : Row) (i : Vertex) : Vertex :=
  Fin.ofNat 10 (r.digits / 10 ^ i.val)

def rowImage (r : Row) (s : Finset Edge) : Finset Edge :=
  s.image fun e => orderedEdge (r.vertex e.1) (r.vertex e.2)

def commonCheck (r : Row) : Bool :=
  decide (Function.Injective r.vertex) && decide (Function.Surjective r.vertex)

def secondCheck (r : Row) : Bool :=
  commonCheck r &&
  decide (rowImage r firstFactor = firstFactor) &&
  decide (rowImage r (decodeEdges r.edges) = secondFactor (r.target == 1))

def thirdCheck (case : Bool) (r : Row) : Bool :=
  commonCheck r &&
  ((decide (rowImage r firstFactor = firstFactor) &&
      decide (rowImage r (secondFactor case) = secondFactor case)) ||
    (decide (rowImage r firstFactor = secondFactor case) &&
      decide (rowImage r (secondFactor case) = firstFactor))) &&
  (match (thirdRepresentatives case)[r.target]? with
    | none => false
    | some spec => decide (rowImage r (decodeEdges r.edges) = decodeEdges spec))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem secondCoverage :
    secondRows.map (fun r => r.edges.map decodeEdge) =
      allMatchingsRaw.filter (fun m => m.all (fun e => decide (e ∉ firstFactor))) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem thirdCoverage (case : Bool) :
    (thirdRows case).map (fun r => r.edges.map decodeEdge) =
      allMatchingsRaw.filter (fun m =>
        m.all (fun e => decide (e ∉ firstFactor ∪ secondFactor case))) := by
  cases case <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem secondChecks : secondRows.all secondCheck = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem thirdChecks (case : Bool) : (thirdRows case).all (thirdCheck case) = true := by
  cases case <;> decide

noncomputable def Row.perm (r : Row) (h : commonCheck r = true) : Equiv.Perm Vertex := by
  simp [commonCheck, Bool.and_eq_true] at h
  exact Equiv.ofBijective r.vertex h

theorem rowImage_eq (r : Row) (h : commonCheck r = true) (s : Finset Edge) :
    rowImage r s = s.image (mapEdge (r.perm h)) := rfl

theorem secondNormalization {s : Finset Edge} (hs : Perfect s) (hd : Disjoint firstFactor s) :
    ∃ case : Bool, ∃ p : Equiv.Perm Vertex,
      firstFactor.image (mapEdge p) = firstFactor ∧
      s.image (mapEdge p) = secondFactor case := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_allMatchings.mpr hs)
  have hm : l ∈ secondRows.map (fun r => r.edges.map decodeEdge) := by
    rw [secondCoverage]
    refine List.mem_filter.mpr ⟨hl, List.all_eq_true.mpr ?_⟩
    intro e he
    exact decide_eq_true fun h => Finset.disjoint_left.mp hd h (List.mem_toFinset.mpr he)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have hcheck : secondCheck r = true := List.all_eq_true.mp secondChecks r hr
  simp only [secondCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact ⟨r.target == 1, r.perm hcheck.1.1, hcheck.1.2, hcheck.2⟩

theorem thirdNormalization (case : Bool) {s : Finset Edge}
    (hs : Perfect s) (hd : Disjoint (firstFactor ∪ secondFactor case) s) :
    ∃ spec ∈ thirdRepresentatives case, ∃ p : Equiv.Perm Vertex,
      ((firstFactor.image (mapEdge p) = firstFactor ∧
          (secondFactor case).image (mapEdge p) = secondFactor case) ∨
        (firstFactor.image (mapEdge p) = secondFactor case ∧
          (secondFactor case).image (mapEdge p) = firstFactor)) ∧
      s.image (mapEdge p) = decodeEdges spec := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (mem_allMatchings.mpr hs)
  have hm : l ∈ (thirdRows case).map (fun r => r.edges.map decodeEdge) := by
    rw [thirdCoverage]
    refine List.mem_filter.mpr ⟨hl, List.all_eq_true.mpr ?_⟩
    intro e he
    exact decide_eq_true fun h => Finset.disjoint_left.mp hd h (List.mem_toFinset.mpr he)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have hc : thirdCheck case r = true := List.all_eq_true.mp (thirdChecks case) r hr
  simp only [thirdCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  cases hspec : (thirdRepresentatives case)[r.target]? with
  | none => simp [hspec] at hc
  | some spec =>
    have hmem := List.mem_of_getElem? hspec
    have hresult : rowImage r (decodeEdges r.edges) = decodeEdges spec := by
      simpa only [hspec, decide_eq_true_eq] using hc.2
    exact ⟨spec, hmem, r.perm hc.1.1, hc.1.2, hresult⟩

#print axioms secondNormalization
#print axioms thirdNormalization

end RainbowTen
