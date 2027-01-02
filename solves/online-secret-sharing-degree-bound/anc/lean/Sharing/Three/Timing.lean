import Sharing.Sharp.Optimal
import Sharing.Copy.ThreeGroups

/-! # The first two completions and the roles they leave open
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Initial (T : Family n) (i : Fin n) := #(past T i) < 2
def Opens (T : Family n) (e : Edge n) := e ∈ T ∧ Initial T (last e)
def FirstPair (T : Family n) (e : Edge n) := Opens T e ∧ #e = 2
def FirstTriple (T : Family n) (e : Edge n) := Opens T e ∧ #e = 3
def Tall (T : Family n) (i : Fin n) := ¬Initial T i ∨ ∃ e, FirstPair T e ∧ i ∈ e

def clock (T : Family n) : Fin n := (univ.filter fun i ↦ ¬Initial T i).inf id

theorem past_mono (T : Family n) (l : i ≤ j) : past T i ⊆ past T j :=
  fun _ h ↦ in_past.mpr ⟨(in_past.mp h).1,(in_past.mp h).2.trans l⟩

theorem Initial.before (a : Initial T j) (l : i ≤ j) : Initial T i :=
  (card_le_card (past_mono T l)).trans_lt a

theorem Initial.at_most (a : Initial T i) (m : e ∈ T) (r : last e ≤ i)
    (l : f ∈ T) (s : last f ≤ i) : e = f := by
  by_contra ne
  have b : ({e,f} : Family n) ⊆ past T i := by simp [insert_subset_iff,m,l,r,s]
  have c := (card_le_card b).trans_lt a
  simp [ne] at c

theorem Opens.unique (x : Opens T e) (y : Opens T f) : e = f := by
  rcases le_total (last e) (last f) with r|r
  · exact y.2.at_most x.1 r y.1 le_rfl
  exact x.2.at_most x.1 le_rfl y.1 r

theorem Opens.first (x : Opens T e) (m : f ∈ T) : last e ≤ last f :=
  le_of_not_gt fun l ↦ l.ne (congrArg last (x.2.at_most m l.le x.1 le_rfl))

theorem Opens.solo (x : Opens T e) : ¬Sink T (last e) := by
  intro t
  obtain ⟨a,b,c⟩ := two le_rfl t
  exact c (x.2.at_most (in_back.mp a).1 (advancing a).le (in_back.mp b).1 (advancing b).le)

theorem clock_data (a : ¬Initial T v) : clock T ≤ v ∧ ¬ Initial T (clock T) := by
  let S := univ.filter fun i ↦ ¬Initial T i
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,a⟩
  obtain ⟨i,hi,m⟩ := inf_mem_of_nonempty (f:=id) (show S.Nonempty from ⟨_,hv⟩)
  refine ⟨inf_le (f:=id) hv,?_⟩
  unfold clock
  rw [←m]
  exact (mem_filter.mp hi).2

theorem later_clock (a : Initial T i) (b : ¬Initial T v) : i < clock T :=
  lt_of_not_ge fun l ↦ (clock_data b).2 (a.before l)

theorem old_after (he : e ∈ T) (o : old T i e) : ¬Initial T (last e) := by
  obtain ⟨g,m,_,l⟩ := o
  exact fun a ↦ l.ne (congrArg last (a.at_most m l.le he le_rfl))

theorem at_two (t : Sink T v) : ¬Initial T v := by
  obtain ⟨x,y,b⟩ := two le_rfl t
  exact fun a ↦ b (a.at_most (in_back.mp x).1 (advancing x).le (in_back.mp y).1 (advancing y).le)

end
end Three
