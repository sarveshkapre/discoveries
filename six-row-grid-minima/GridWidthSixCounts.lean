module

public import GridWidthSixLocalTable
public import GridWidthSixExact

@[expose] public section

namespace GridWidthSix

def startingCounts (state : FrontierIndex) : ℕ := if state.val = 0 then 1 else 0

def structuralWeight (mask : Column) (source target : FrontierIndex) : ℕ :=
  structuralCount mask source target.val

def structuralCounts (input : FrontierIndex → ℕ) : List Column → FrontierIndex → ℕ
  | [] => input
  | mask :: rest => structuralCounts (countUpdate input (structuralWeight mask)) rest

lemma starts_same : Represents (1, 0) startingCounts := by
  unfold Represents disjointAt multiplicity capped startingCounts
  decide +kernel

lemma geometryStep_eq_pruned (mask : Column) (state : MultiplicityMasks) :
    geometryStep mask state = prunedStep (fun i : FrontierIndex => tile mask.val i.val) state := by
  let read (source : FrontierIndex) := computeTile mask.val source.val
  have hEq : read = fun source : FrontierIndex => tile mask.val source.val :=
    funext fun source => (all_tiles_checked mask source).symm
  have hDisjoint (source : FrontierIndex) (k : ℕ) : disjointAt (read source) k := by
    rw [hEq]
    change disjointAt (tile mask.val source.val) k
    rw [structural_tiles_checked mask source]
    exact (structuralTile_spec mask source k).1
  calc
    geometryStep mask state = filteredStep read state := rfl
    _ = prunedStep read state := filteredStep_eq_pruned read state hDisjoint
    _ = prunedStep (fun i : FrontierIndex => tile mask.val i.val) state := by rw [hEq]

lemma tile_represents (mask : Column) (source : FrontierIndex) :
    Represents (tile mask.val source.val) (structuralWeight mask source) := by
  intro target
  rw [structural_tiles_checked mask source]
  exact structuralTile_spec mask source target.val

private lemma gridWalk_cons (state : Option MultiplicityMasks) (mask : Column) (rest : List Column) :
    gridWalk state (mask :: rest) = gridWalk (state.bind (geometryStep mask)) rest := rfl

set_option maxHeartbeats 1000000 in
theorem gridWalk_represents (word : List Column) (input : FrontierIndex → ℕ)
    (state : Option MultiplicityMasks) (h : MaybeRepresents state input) :
    MaybeRepresents (gridWalk state word) (structuralCounts input word) := by
  induction word generalizing input state with
  | nil => exact h
  | cons mask rest ih =>
    have hn := prunedStep_represents h (tile_represents mask)
    have he : prunedStep (fun i : FrontierIndex => tile mask.val i.val) = geometryStep mask :=
      funext fun s => (geometryStep_eq_pruned mask s).symm
    rw [he] at hn
    rw [gridWalk_cons, structuralCounts]
    exact ih _ _ hn

/-- The packed frontier result denotes exactly one completion when the
uncapped recurrence gives count one for the completed-cycle state. -/
theorem uniquelyHamiltonian_iff_count_one (word : List Column) :
    uniquelyHamiltonian word ↔ structuralCounts startingCounts word 1 = 1 := by
  have h := gridWalk_represents word startingCounts (some (1, 0)) starts_same
  unfold uniquelyHamiltonian
  cases hg : gridWalk (some (1, 0)) word with
  | none =>
    rw [hg] at h
    simp only [MaybeRepresents] at h
    simp [h (1 : FrontierIndex)]
  | some bits =>
    rw [hg] at h
    simp only [MaybeRepresents] at h
    have hPair := h (1 : FrontierIndex)
    have hCount := ((multiplicity_eq_one hPair.1).symm.trans
      ((congrArg (fun n : ℕ => n = 1) hPair.2).to_iff.trans (capped_eq_one _)))
    simpa using hCount

end GridWidthSix
