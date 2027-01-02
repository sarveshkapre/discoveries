import Sharing.Scalar.Events

/-! # Event calendars

Only the first n−1 arrivals can appear on a calendar. A vertex enters its
own event at most once, and then only at a single completion. Two later
groups can consume a single date, in which case the calendar is short.
-/

namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}

def dates (T : Family n) (i : Fin n) : Family n :=
  univ.filter fun e ↦ e ∈ events T (last e) ∧ (i ∈ left T e ∨ i ∈ right T e)

@[simp] theorem on_date : e ∈ dates T i ↔
    e ∈ events T (last e) ∧ (i ∈ left T e ∨ i ∈ right T e) := by simp [dates]

theorem left_early (a : i ∈ left T e) : Early i := by
  unfold left at a
  split at a
  · next h => exact lt_of_le_of_lt (Nat.succ_le_succ (le_last a)) h.2
  · exact lt_of_le_of_lt (in_prev.mp a).2 (last e).isLt

theorem early (a : e ∈ dates T i) : Early i := by
  rcases (on_date.mp a).2 with l|r
  · exact left_early l
  unfold right at r
  split at r
  · exact lt_of_le_of_lt (in_prev.mp r).2 (last _).isLt
  · exact left_early r

theorem schedule (T : Family n) (i : Fin n) :
    dates T i ⊆ (later T i).image (name T) ∪ (if Links T i then back T i else ∅) := by
  intro e h
  obtain ⟨b,l⟩ := on_date.mp h
  have old := (in_back.mp (stored b)).1
  have own (m : i ∈ left T e) :
      e ∈ (later T i).image (name T) ∪ (if Links T i then back T i else ∅) := by
    have use (x : i ∈ prev e) : e ∈ (later T i).image (name T) :=
      mem_image.mpr ⟨e,in_later.mpr ⟨old,x⟩,event_is_name b⟩
    unfold left at m
    split at m
    · next z =>
      rcases (le_last m).eq_or_lt with rfl|lt
      · rw [if_pos z]; exact mem_union_right _ (stored b)
      exact mem_union_left _ (use (in_prev.mpr ⟨m,lt⟩))
    · exact mem_union_left _ (use m)
  rcases l with l|l
  · exact own l
  unfold right at l
  split at l
  · next a =>
    have x := (in_back.mp (joint_main a).2.1).1
    exact mem_union_left _ (mem_image.mpr ⟨_, in_later.mpr ⟨x,l⟩, (joint_data a).2.2⟩)
  exact own l

theorem calendar_size (T : Family n) (i : Fin n) :
    #(dates T i) ≤ #((later T i).image (name T)) + (if Links T i then 1 else 0) := by
  refine (card_le_card (schedule T i)).trans ((card_union_le _ _).trans ?_)
  by_cases h : Links T i <;> simp [h]
  exact h.1.le

theorem max_dates (g : Valid T d) (i : Fin n) :
    #(dates T i) ≤ d ∧ (¬Links T i → #(dates T i) ≤ d - #(back T i)) := by
  have b := g.split i
  have size := calendar_size T i
  have le : #((later T i).image (name T)) ≤ #(later T i) := card_image_le
  by_cases h : Links T i
  · rw [if_pos h] at size
    have := h.1
    exact ⟨by omega,fun x ↦ (x h).elim⟩
  rw [if_neg h] at size
  exact ⟨by omega,fun _ ↦ by omega⟩

/-- A common member spends two incidences in one event. -/
theorem short (g : Valid T d) (a : Joint T e)
    (x : i ∈ left T e) (y : i ∈ right T e) : #(dates T i) < d := by
  rw [joint_left a] at x
  rw [joint_right a] at y
  obtain ⟨p,q,ne⟩ := joint_main a
  have h : name T e = name T (mate T e) := by
    exact (event_is_name (joint_data a).1).trans (joint_data a).2.2.symm
  have lt : #((later T i).image (name T)) < #(later T i) := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    exact ne ((card_image_iff.mp eq) (in_later.mpr ⟨(in_back.mp p).1,x⟩)
      (in_later.mpr ⟨(in_back.mp q).1,y⟩) h)
  have b := g.split i
  have size := calendar_size T i
  split at size
  · next u => have := u.1; omega
  · omega

theorem seen_date (T : Family n) (l : last e ≤ v) :
    e ∈ dates (past T v) i ↔ e ∈ dates T i := by
  rw [on_date,on_date,seen_events T l,(seen_sides T l).1,(seen_sides T l).2]

end
end Extra
