module

public import GridWidthSixLocal
public import GridWidthSixSaturation
public import GridWidthSixTiles

@[expose] public section

namespace GridWidthSix

open Relation

abbrev FrontierIndex := Fin 52

def frontierPairs (incoming : FrontierIndex) : Incoming := frontierData[incoming.val]?.getD []

def pairIndex (pairs : Incoming) : ℕ := (frontierData.toList.idxOf? pairs).getD 52

lemma first_frontiers_empty : frontierPairs (0 : FrontierIndex) = [] ∧
    frontierPairs (1 : FrontierIndex) = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma legal_empty_column : ∀ incoming : FrontierIndex, ∀ vertical : Fin 32,
    legalDegrees 0 (frontierPairs incoming) vertical = true →
      vertical.val = 0 ∧ (incoming.val = 0 ∨ incoming.val = 1) := by
  decide +kernel

lemma legal_zero_for_empty : ∀ incoming : FrontierIndex, (incoming.val = 0 ∨ incoming.val = 1) →
    legalDegrees 0 (frontierPairs incoming) 0 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma live_pairIndex_valid : ∀ incoming : FrontierIndex, ∀ present : Fin 64, ∀ vertical : Fin 32,
    present.val ≠ 0 → incoming.val ≠ 1 →
    legalDegrees present (frontierPairs incoming) vertical = true →
    exactlyTwoStubs present (frontierPairs incoming) vertical = true →
    let next := orderedPairs (frontierPairs incoming) vertical (forcedOutgoing present (frontierPairs incoming) vertical)
    2 ≤ pairIndex next ∧ pairIndex next < 52 ∧ frontierData[pairIndex next]?.getD [] = next := by
  decide +kernel

def touchesOutgoing (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) : Bool :=
  (List.finRange 6).all fun r => !(available present r) ||
    (List.finRange 6).any fun q =>
      forcedOutgoing present pairs vertical q && rowReach pairs vertical r q

lemma touchesOutgoing_iff (present : Fin 64) (pairs : Incoming) (vertical : Fin 32) :
    touchesOutgoing present pairs vertical = true ↔
      ∀ r, available present r = true →
        ∃ q, forcedOutgoing present pairs vertical q = true ∧
          EqvGen (frontierColumn vertical (pairRelation pairs)) r q := by
  simp only [touchesOutgoing, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    rowReach_iff, true_and, or_iff_not_imp_left, Bool.not_eq_false]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- A column has at most six rows. Check directly that legal degrees and a
stub in each component force precisely two stubs in each component. -/
theorem coverage_gives_two : ∀ incoming : FrontierIndex, ∀ present : Fin 64, ∀ vertical : Fin 32,
    legalDegrees present (frontierPairs incoming) vertical = true →
    touchesOutgoing present (frontierPairs incoming) vertical = true →
    exactlyTwoStubs present (frontierPairs incoming) vertical = true := by
  decide +kernel

/-- The connectivity formulation of a legal local edge choice. -/
def structuralChoice (present : Fin 64) (incoming : FrontierIndex) (vertical : Fin 32) : Option ℕ :=
  if present.val == 0 then
    if vertical.val == 0 && (incoming.val == 0 || incoming.val == 1) then some incoming.val else none
  else if incoming.val == 1 then none
  else
    let pairs := frontierPairs incoming
    if legalDegrees present pairs vertical then
      if locallyClosed present pairs vertical then some 1
      else if exactlyTwoStubs present pairs vertical then
        some (pairIndex (orderedPairs pairs vertical (forcedOutgoing present pairs vertical)))
      else none
    else none

def structuralCount (present : Fin 64) (incoming : FrontierIndex) (outgoing : ℕ) : ℕ :=
  ((List.finRange 32).filter (fun v => structuralChoice present incoming v == some outgoing)).length

def increment (bits : ℕ × ℕ) (target : ℕ) : ℕ × ℕ :=
  let mark := (1 : ℕ) <<< target
  let repeated := bits.2 ||| (bits.1 &&& mark)
  let seen := bits.1 ||| mark
  (seen ^^^ (seen &&& repeated), repeated)

def structuralTile (present : Fin 64) (incoming : FrontierIndex) : ℕ × ℕ :=
  (List.finRange 32).foldl (fun bits vertical =>
    match structuralChoice present incoming vertical with
    | none => bits
    | some target => increment bits target) (0, 0)

private lemma increment_spec (bits : MultiplicityMasks) (target k : ℕ) (h : disjointAt bits k) :
    disjointAt (increment bits target) k ∧
      multiplicity (increment bits target) k = capped (multiplicity bits k + (if target = k then 1 else 0)) := by
  have hMark : disjointAt (((1 : ℕ) <<< target), 0) k := by simp [disjointAt]
  have hSpec := addMasks_spec bits (((1 : ℕ) <<< target), 0) k h hMark
  have hNext : addMasks bits (((1 : ℕ) <<< target), 0) = increment bits target := by
    simp [addMasks, increment]
  rw [hNext] at hSpec
  have hCount : multiplicity (((1 : ℕ) <<< target), 0) k = if target = k then 1 else 0 := by
    by_cases hEq : target = k
    · subst target
      simp [multiplicity, Nat.testBit_shiftLeft]
    · have hFalse : ((1 : ℕ) <<< target).testBit k = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : target ≤ k
        · simp only [hle, decide_true, Bool.true_and]
          have hpos : 1 ≤ k - target := by omega
          have hPow : 2 ^ 1 ≤ (2 : ℕ) ^ (k - target) := Nat.pow_le_pow_right (by decide) hpos
          exact Nat.testBit_lt_two_pow (show 1 < 2 ^ (k - target) by omega)
        · simp [hle]
      simp [multiplicity, hEq, hFalse]
  rwa [hCount] at hSpec

private lemma structuralFold_spec (present : Fin 64) (incoming : FrontierIndex) (k : ℕ)
    (verticals : List (Fin 32)) (bits : MultiplicityMasks) (h : disjointAt bits k) :
    let result := verticals.foldl (fun bits vertical =>
      match structuralChoice present incoming vertical with
      | none => bits
      | some target => increment bits target) bits
    disjointAt result k ∧
      multiplicity result k = capped (multiplicity bits k +
        (verticals.filter (fun v => structuralChoice present incoming v == some k)).length) := by
  induction verticals generalizing bits with
  | nil =>
    refine ⟨h, ?_⟩
    simp only [List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]
    unfold multiplicity capped disjointAt at *
    cases h₁ : bits.1.testBit k <;> cases h₂ : bits.2.testBit k <;> simp_all
  | cons v vs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hNext : structuralChoice present incoming v with
    | none => simpa using ih bits h
    | some target =>
      have hInc := increment_spec bits target k h
      obtain ⟨hv, hm⟩ := ih (increment bits target) hInc.1
      refine ⟨hv, ?_⟩
      rw [hm, hInc.2, capped_add, Nat.add_assoc]
      by_cases hEq : target = k <;> simp [hEq, Nat.add_comm]

theorem structuralTile_spec (present : Fin 64) (incoming : FrontierIndex) (k : ℕ) :
    disjointAt (structuralTile present incoming) k ∧
      multiplicity (structuralTile present incoming) k = capped (structuralCount present incoming k) := by
  have h := structuralFold_spec present incoming k (List.finRange 32) (0, 0) (by simp [disjointAt])
  simpa only [structuralTile, structuralCount, multiplicity, Nat.zero_testBit, Bool.toNat_false,
    Nat.mul_zero, Nat.zero_add] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem structural_tiles_checked : ∀ present : Fin 64, ∀ incoming : FrontierIndex,
    tile present.val incoming.val = structuralTile present incoming := by
  decide +kernel

end GridWidthSix
