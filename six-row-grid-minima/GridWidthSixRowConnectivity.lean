module

public import GridWidthSixGridCut
public import GridWidthSixData
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace GridWidthSix

open Relation

/-- Merge the labels of two equivalence classes. -/
def mergeLabels (labels : GridRow → GridRow) (edge : GridRow × GridRow) (r : GridRow) : GridRow :=
  if labels r = labels edge.1 then labels edge.2 else labels r

def componentLabels : List (GridRow × GridRow) → GridRow → GridRow
  | [] => id
  | e :: es => mergeLabels (componentLabels es) e

def listed (edges : List (GridRow × GridRow)) (r q : GridRow) : Prop := (r, q) ∈ edges

private lemma componentLabels_iff (edges : List (GridRow × GridRow)) (r q : GridRow) :
    componentLabels edges r = componentLabels edges q ↔ EqvGen (listed edges) r q := by
  induction edges generalizing r q with
  | nil =>
    constructor
    · intro eq
      change r = q at eq
      subst q
      exact .refl _
    · intro h
      induction h with
      | rel _ _ h => cases h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons e es ih =>
    have add {a b} (h : EqvGen (listed es) a b) : EqvGen (listed (e :: es)) a b :=
      EqvGen.mono (r := listed es) (p := listed (e :: es))
        (fun _ _ hm => List.mem_cons_of_mem _ hm) a b h
    constructor
    · intro h
      simp only [componentLabels, mergeLabels] at h
      split at h <;> split at h
      · rename_i h₁ h₂
        exact add ((ih _ _).mp (h₁.trans h₂.symm))
      · rename_i h₁ _
        exact .trans _ _ _ (add ((ih _ _).mp h₁))
          (.trans _ _ _ (.rel _ _ (by simp [listed])) (add ((ih _ _).mp h)))
      · rename_i _ h₂
        exact (.trans _ _ _ (add ((ih _ _).mp h₂))
          (.trans _ _ _ (.rel _ _ (by simp [listed])) (add ((ih _ _).mp h.symm))) :
            EqvGen (listed (e :: es)) q r).symm _ _
      · exact add ((ih _ _).mp h)
    · intro h
      induction h with
      | rel r q h =>
        change (r, q) ∈ e :: es at h
        rcases List.mem_cons.mp h with h | h
        · rw [← h]
          simp [componentLabels, mergeLabels]
        · simp only [componentLabels, mergeLabels]
          rw [(ih _ _).mpr (.rel _ _ h)]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def pairList (pairs : List (ℕ × ℕ)) : List (GridRow × GridRow) :=
  pairs.filterMap fun (r, q) => if h : r < 6 ∧ q < 6 then
    some (⟨r, h.1⟩, ⟨q, h.2⟩) else none

/-- Undirected virtual adjacency read from the frontier pairing. -/
def pairRelation (pairs : List (ℕ × ℕ)) (r q : GridRow) : Prop :=
  (r.val, q.val) ∈ pairs ∨ (q.val, r.val) ∈ pairs

private lemma pairList_iff (pairs : List (ℕ × ℕ)) (r q : GridRow) :
    (r, q) ∈ pairList pairs ↔ (r.val, q.val) ∈ pairs := by
  simp only [pairList, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    split at h
    · injection h with h
      cases h
      exact hab
    · contradiction
  · intro h
    refine ⟨(r.val, q.val), h, ?_⟩
    simp [r.isLt, q.isLt]

def verticalList (v : Fin 32) : List (GridRow × GridRow) :=
  ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] : List (GridRow × GridRow)).filter
    (fun edge => v.val.testBit edge.1.val)

private lemma verticalList_iff (v : Fin 32) (r q : GridRow) : oneColumn v r q ↔
    (r, q) ∈ verticalList v ∨ (q, r) ∈ verticalList v := by
  fin_cases r <;> fin_cases q <;> simp [oneColumn, verticalList, List.mem_filter]

private lemma listed_frontierColumn (pairs : List (ℕ × ℕ)) (v : Fin 32) (r q : GridRow) :
    frontierColumn v (pairRelation pairs) r q ↔
      listed (pairList pairs ++ verticalList v) r q ∨ listed (pairList pairs ++ verticalList v) q r := by
  simp only [frontierColumn, verticalList_iff, pairRelation, listed,
    List.mem_append, pairList_iff]
  tauto

/-- Connected-component labels for the one-column graph and its virtual edges. -/
def rowReach (pairs : List (ℕ × ℕ)) (vertical : Fin 32) (r q : GridRow) : Bool :=
  let labels := componentLabels (pairList pairs ++ verticalList vertical)
  labels r == labels q

theorem rowReach_iff (pairs : List (ℕ × ℕ)) (vertical : Fin 32) (r q : GridRow) :
    rowReach pairs vertical r q = true ↔ EqvGen (frontierColumn vertical (pairRelation pairs)) r q := by
  simp only [rowReach, beq_iff_eq, componentLabels_iff]
  constructor
  · apply EqvGen.mono
    intro a b h
    exact (listed_frontierColumn pairs vertical a b).mpr (.inl h)
  · intro h
    induction h with
    | rel a b h =>
      exact ((listed_frontierColumn pairs vertical a b).mp h).elim
        (fun h => .rel _ _ h) (fun h => .symm _ _ (.rel _ _ h))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

end GridWidthSix
