module

public import RankedCNF
public import Rup

@[expose] public section

namespace RainbowTen


/-- A description of one input clause from the graph and the normalized triple. -/
inductive Origin
  | value (edge : ℕ)
  | exclusive (edge : ℕ) (k l : Value)
  | support (v : Vertex) (k : Value)
  | rank (edge : ℕ) (k : Value)
  | agreement (edge other : ℕ) (k : Value)
  | twoTail (matching : List ℕ) (k l : Value)
  | blocking (matching : List ℕ)
  deriving Inhabited

def Origin.clause (t : Triple) : Origin → Clause
  | .value edge =>
    valuesList.map fun k => (.color (decodeEdge edge) k,true)
  | .exclusive edge k l =>
    [(.color (decodeEdge edge) k,false),(.color (decodeEdge edge) l,false)]
  | .support v k =>
    (t.edges.filter fun e => incident e v).map fun e => (.color e k,true)
  | .rank edge k =>
    let e := decodeEdge edge
    (.color e k,false) :: ((anchorEdges t).filter fun f => edgeCode f < edgeCode e).map
      (fun f => (.color f (preceding k),true))
  | .agreement edge other k =>
    let e := decodeEdge edge
    let f := decodeEdge other
    [(.equality e f,false),(.color e k,false),(.color f k,true)]
  | .twoTail matching k l =>
    match t.residualEdges (decodeEdges matching) with
    | [e,f] => [(.color e k,false),(.color f l,false)]
    | _ => []
  | .blocking matching => blockingClause t (decodeEdges matching)

def Origin.valid (t : Triple) : Origin → Bool
  | .value _ => true
  | .exclusive _ k l => k != l
  | .support _ k => k != 0
  | .rank edge k => (anchorEdges t).contains (decodeEdge edge) && 2 ≤ k.val
  | .agreement _ _ _ => true
  | .twoTail matching k l =>
    matchingsChecked (matching.map decodeEdge) &&
      decide (t.admits (decodeEdges matching)) &&
      (t.residualEdges (decodeEdges matching)).length == 2 &&
      k != 0 && l != 0 && l != k
  | .blocking matching =>
    matchingsChecked (matching.map decodeEdge) &&
      decide (t.admits (decodeEdges matching)) &&
      (t.residualEdges (decodeEdges matching)).length > 2

private theorem length_two {α : Type*} (l : List α) (h : l.length = 2) :
    ∃ e f, l = [e,f] := by
  cases l with
  | nil => simp at h
  | cons e l =>
    cases l with
    | nil => simp at h
    | cons f l =>
      cases l with
      | nil => exact ⟨e,f,rfl⟩
      | cons g l => simp at h

theorem origin_satisfied (t : Triple) (x : Edge → Value)
    (h : ResidualCounterexample t x) (hr : RankedAtZero t x)
    (o : Origin) (ho : o.valid t = true) :
    (o.clause t).eval (valuation x) = true := by
  cases o with
  | value edge =>
    exact clause_of_mem (List.mem_map.mpr
      ⟨x (decodeEdge edge), List.mem_finRange _,rfl⟩) (by simp [valuation])
  | exclusive edge k l =>
    have hn : k ≠ l := by simpa [Origin.valid] using ho
    by_cases hx : x (decodeEdge edge) = k
    · have hf : x (decodeEdge edge) ≠ l := fun hv => hn (hx.symm.trans hv)
      exact clause_of_mem (l := (.color (decodeEdge edge) l,false)) (by simp [Origin.clause])
        (by simp [valuation,hf])
    · exact clause_of_mem (l := (.color (decodeEdge edge) k,false)) (by simp [Origin.clause])
        (by simp [valuation,hx])
  | support v k =>
    have hk : k ≠ 0 := by simpa [Origin.valid] using ho
    apply satisfies_support t x h
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hk⟩
  | rank edge k =>
    have hh : decodeEdge edge ∈ anchorEdges t ∧ 2 ≤ k.val := by
      simpa [Origin.valid, Bool.and_eq_true] using ho
    apply satisfies_rank t x hr
    refine List.mem_flatMap.mpr ⟨decodeEdge edge, hh.1, List.mem_map.mpr ⟨k, ?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hh.2⟩
  | agreement edge other k =>
    let e := decodeEdge edge
    let f := decodeEdge other
    by_cases hef : x e = x f
    · by_cases hek : x e = k
      · have hf : x f = k := hef.symm.trans hek
        exact clause_of_mem (l := (.color f k,true)) (by simp [Origin.clause,f])
          (by simp [valuation,hf])
      · exact clause_of_mem (l := (.color e k,false)) (by simp [Origin.clause,e])
          (by simp [valuation,hek])
    · exact clause_of_mem (l := (.equality e f,false)) (by simp [Origin.clause,e,f])
        (by simp [valuation,hef])
  | twoTail matching k l =>
    simp only [Origin.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨hm,ha⟩,ht⟩,hk⟩,hl⟩,hkl⟩ := ho
    have hs : Perfect (decodeEdges matching) := matchingsChecked_sound hm
    apply satisfies_twoTail t x h
    refine List.mem_flatMap.mpr ⟨decodeEdges matching, List.mem_filter.mpr
      ⟨mem_allMatchings.mpr hs,decide_eq_true ha⟩, ?_⟩
    obtain ⟨e,f,hpair⟩ := length_two _ ht
    simp only [Origin.clause,hpair,List.mem_flatMap,List.mem_map,List.mem_filter]
    exact ⟨k,by simp [nonzeroValues,valuesList,hk],l,
      ⟨by simp [nonzeroValues,valuesList,hl],by simpa using hkl⟩,rfl⟩
  | blocking matching =>
    simp only [Origin.valid, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hm,ha⟩,hl⟩ := ho
    have hs : Perfect (decodeEdges matching) := matchingsChecked_sound hm
    apply satisfies_blocking t x h
    refine List.mem_map.mpr ⟨decodeEdges matching, ?_,rfl⟩
    exact List.mem_filter.mpr ⟨mem_allMatchings.mpr hs, by simp [ha,hl]⟩

def slice (t : Triple) (parts : Array Origin) : CNF ℕ :=
  (⟨parts.map (Origin.clause t)⟩ : CNF Var).relabel Var.id

/-- List equality is sufficient for array equality. Comparing these lists
avoids two large array maps during kernel reduction of each certificate. -/
theorem slice_eq_of_list (t : Triple) (parts : Array Origin) (base : CNF ℕ)
    (h : (parts.toList.map (Origin.clause t)).map
      (fun cl => cl.map (fun l => (Var.id l.1, l.2))) = base.clauses.toList) :
    slice t parts = base := by
  apply CNF.eq_of_clauses
  apply Array.toList_inj.mp
  simpa only [slice, CNF.relabel, Array.toList_map] using h

/-- Every candidate coloring satisfies the checked graph constraints represented by
the selected origins, independently of the clause generator and SAT solver. -/
theorem root_sound (t : Triple) (parts : Array Origin)
    (valid : parts.all (Origin.valid t) = true) (trace : Array Rup.Receipt)
    (trace_ok : Rup.checked (slice t parts) trace = true)
    (x : Edge → Value) : ¬ ResidualCounterexample t x := by
  intro hx
  obtain ⟨y,hy,hr⟩ := counterexample_ranked hx
  let f : CNF Var := ⟨parts.map (Origin.clause t)⟩
  have hs : CNF.Sat (valuation y) f := by
    change (f.clauses.all fun cl => cl.eval (valuation y)) = true
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < parts.size := by simpa [f] using hi
    have hp := Array.all_eq_true.mp valid i hi'
    have ht := origin_satisfied t y hy hr (parts[i]'hi') hp
    simpa [f] using ht
  have hu := Rup.checked_sound (slice t parts) trace trace_ok
  have hu' : f.Unsat :=
    (CNF.unsat_relabel_iff (fun _ _ eq => Var.id_injective eq)).mp hu
  exact Bool.noConfusion ((hu' (valuation y)).symm.trans hs)

#print axioms root_sound

end RainbowTen
