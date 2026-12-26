module

public import GridWidthSixSaturation
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

namespace GridWidthSix

/-- A history records the chosen vertical masks in reverse order and the
current frontier state. -/
structure History (w : ℕ) (α : Type) where
  verticals : List α
  state : Fin w

def extendHistory (choices : List α) (transition : Fin w → α → Option (Fin w))
    (history : History w α) : List (History w α) :=
  choices.filterMap fun a => (transition history.state a).map fun target =>
    ⟨a :: history.verticals, target⟩

def historiesAt (histories : List (History w α)) (target : Fin w) : ℕ :=
  histories.countP fun history => history.state == target

def choiceCount (choices : List α) (transition : Fin w → α → Option (Fin w))
    (source target : Fin w) : ℕ :=
  choices.countP (fun a => transition source a == some target)

lemma extensions_count (choices : List α) (transition : Fin w → α → Option (Fin w))
    (history : History w α) (target : Fin w) :
    historiesAt (extendHistory choices transition history) target =
      choiceCount choices transition history.state target := by
  simp only [historiesAt, extendHistory, List.countP_filterMap, choiceCount]
  congr 1
  funext a
  cases transition history.state a <;> simp

private lemma indicator_sum (i : Fin w) (f : Fin w → ℕ) :
    ((List.finRange w).map (fun j => if i = j then f j else 0)).sum = f i := by
  have h := List.sum_map_eq_nsmul_single i (l := List.finRange w)
    (f := fun j => if i = j then f j else 0) (fun j hn _ => if_neg hn.symm)
  have hCount : (List.finRange w).count i = 1 := by
    rw [(List.nodup_finRange w).count, if_pos (List.mem_finRange i)]
  simpa [hCount] using h

private lemma group_by_state (histories : List (History w α)) (f : Fin w → ℕ) :
    (histories.map (fun history => f history.state)).sum =
      ((List.finRange w).map (fun j => historiesAt histories j * f j)).sum := by
  induction histories with
  | nil => simp [historiesAt]
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, historiesAt, List.countP_cons,
      beq_iff_eq, Nat.add_mul] at ih ⊢
    rw [List.sum_map_add, ih]
    have hSum : ((List.finRange w).map (fun j => (if h.state = j then 1 else 0) * f j)).sum = f h.state := by
      have he : (fun j => (if h.state = j then 1 else 0) * f j) =
          (fun j => if h.state = j then f j else 0) := by
        funext j
        by_cases hj : h.state = j <;> simp [hj]
      rw [he]
      exact indicator_sum h.state f
    rw [hSum, Nat.add_comm]

theorem history_count_update (histories : List (History w α)) (choices : List α)
    (transition : Fin w → α → Option (Fin w)) (target : Fin w) :
    historiesAt (histories.flatMap (extendHistory choices transition)) target =
      countUpdate (historiesAt histories) (choiceCount choices transition) target := by
  change (histories.flatMap (extendHistory choices transition)).countP
    (fun history => history.state == target) = _
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  change (histories.map (fun h => historiesAt (extendHistory choices transition h) target)).sum = _
  simp only [extensions_count]
  exact group_by_state histories (fun j => choiceCount choices transition j target)

end GridWidthSix
