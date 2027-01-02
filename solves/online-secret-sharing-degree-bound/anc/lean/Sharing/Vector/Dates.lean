import Sharing.Vector.Batch
import Sharing.Scalar.Events

/-! # A calendar of blocks

An earlier participant appears on the date of each later group. The
participant who finishes a single group before the last time also
uses its own date. Sharing a date between two groups shortens the list.
-/
namespace VectorSharing
abbrev Day (n : ℕ) := Block (Hyper.Edge n)
end VectorSharing

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}

def time (e : Day n) := last e.a
def batch (T : Family n) (v : Fin n) : Finset (Day n) := partition (back T v)
def Occurs (T : Family n) (e : Day n) := e ∈ batch T (time e)

theorem starts (m : e ∈ batch T v) : time e = v :=
  (in_back.mp ((partitions (back T v)).inside e m (x:=e.a) (by simp))).2

theorem Occurs.of_batch (m : e ∈ batch T v) : Occurs T e := by
  rwa [Occurs,starts m]

theorem Occurs.proper (a : Occurs T e) : e.Proper :=
  (partitions _).proper _ a

theorem Occurs.part (a : Occurs T e) (m : A ∈ e.members) : A ∈ T ∧ last A = time e :=
  in_back.mp ((partitions _).inside e a m)

theorem Occurs.distinct (a : Occurs T e) (q : e.Joint) : ¬Links T (time e) := by
  intro l
  have f := l.unique (in_back.mpr (a.part (A:=e.a) (by simp)))
  have g := l.unique (in_back.mpr (a.part (A:=e.c) (by simp)))
  exact q (f.trans g.symm)

theorem Occurs.sole (a : Occurs T e) (q : ¬e.Joint) :
    #(back T (time e)) = 1 := ((partitions _).large _ a).resolve_left q

theorem unique_date (a : Occurs T e) (b : Occurs T f) (x : A ∈ e.members)
    (y : A ∈ f.members) : e = f := by
  have same := (a.part x).2.symm.trans (b.part y).2
  exact (partitions (back T (time e))).separate _ a _ (by rw [same]; exact b) _ x y

def assigned (T : Family n) (A : Edge n) :=
  if h : A ∈ T then ((partitions (back T (last A))).cover A (in_back.mpr ⟨h,rfl⟩)).choose
  else (⟨A,A,A⟩ : Day n)

theorem match_day (a : Occurs T e) (m : A ∈ e.members) : assigned T A = e := by
  have h := (a.part m).1
  have j := ((partitions (back T (last A))).cover A (in_back.mpr ⟨h,rfl⟩)).choose_spec
  rw [assigned,dif_pos h]
  exact unique_date (Occurs.of_batch j.1) a j.2 m

def side (T : Family n) (e : Day n) (A : Edge n) :=
  if Links T (time e) then A else prev A

def dates (T : Family n) (i : Fin n) : Finset (Day n) :=
  univ.filter fun e ↦ Occurs T e ∧ ∃ A ∈ e.members, i ∈ side T e A

@[simp] theorem on_date : e ∈ dates T i ↔
    Occurs T e ∧ ∃ A ∈ e.members, i ∈ side T e A := by simp [dates]

theorem early (h : e ∈ dates T i) : Early i := by
  obtain ⟨a,A,m,u⟩ := on_date.mp h
  have eq := (a.part m).2
  unfold side at u
  split at u
  · next l => exact lt_of_le_of_lt (Nat.succ_le_succ ((le_last u).trans_eq eq)) l.2
  exact lt_of_le_of_lt (in_prev.mp u).2 (last A).isLt

theorem schedule (T : Family n) (i : Fin n) :
    dates T i ⊆ (later T i).image (assigned T) ∪
      (if Links T i then (back T i).image (assigned T) else ∅) := by
  intro e h
  obtain ⟨a,A,m,u⟩ := on_date.mp h
  have use (x : i ∈ prev A) : e ∈ (later T i).image (assigned T) :=
    mem_image.mpr ⟨A,in_later.mpr ⟨(a.part m).1,x⟩,match_day a m⟩
  unfold side at u
  split at u
  · next z =>
    rcases (le_last u).eq_or_lt with q|lt
    · have eq := q.trans (a.part m).2
      rw [if_pos (eq.symm ▸ z)]
      exact mem_union_right _ (mem_image.mpr ⟨_,in_back.mpr ⟨(a.part m).1,q.symm⟩,match_day a m⟩)
    exact mem_union_left _ (use (in_prev.mpr ⟨u,lt⟩))
  exact mem_union_left _ (use u)

theorem calendar_size (T : Family n) (i : Fin n) :
    #(dates T i) ≤ #((later T i).image (assigned T)) + (if Links T i then 1 else 0) := by
  refine (card_le_card (schedule T i)).trans ((card_union_le _ _).trans ?_)
  by_cases h : Links T i
  · rw [if_pos h,if_pos h]
    exact Nat.add_le_add_left (card_image_le.trans h.1.le) _
  simp [h]

theorem max_dates (g : Valid T d) (i : Fin n) :
    #(dates T i) ≤ d ∧ (¬Links T i → #(dates T i) ≤ d - #(back T i)) := by
  have b := g.split i
  have size := calendar_size T i
  have le : #((later T i).image (assigned T)) ≤ #(later T i) := card_image_le
  by_cases h : Links T i
  · rw [if_pos h] at size
    have := h.1
    exact ⟨by omega,fun x ↦ (x h).elim⟩
  rw [if_neg h] at size
  exact ⟨by omega,fun _ ↦ by omega⟩

def Multiple (T : Family n) (e : Day n) (i : Fin n) : Prop :=
  ∃ A ∈ e.members, ∃ B ∈ e.members, A ≠ B ∧ i ∈ side T e A ∧ i ∈ side T e B

theorem short (g : Valid T d) (a : Occurs T e) (q : e.Joint)
    (h : Multiple T e i) : #(dates T i) < d := by
  obtain ⟨A,u,B,v,ne,x,y⟩ := h
  rw [side, if_neg (a.distinct q)] at x y
  have lt : #((later T i).image (assigned T)) < #(later T i) := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    exact ne ((card_image_iff.mp eq) (in_later.mpr ⟨(a.part u).1,x⟩)
      (in_later.mpr ⟨(a.part v).1,y⟩) ((match_day a u).trans (match_day a v).symm))
  have b := g.split i
  have size := calendar_size T i
  split at size
  · next l => have := l.1; omega
  · omega

theorem seen_batch (T : Family n) (l : w ≤ v) : batch (past T v) w = batch T w := by
  rw [batch,batch,seen T l]

theorem seen_date (T : Family n) (l : time e ≤ v) :
    e ∈ dates (past T v) i ↔ e ∈ dates T i := by
  simp only [on_date,Occurs,seen_batch T l,side,Extra.seen_links T l]

end
end VectorSharing
