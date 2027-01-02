import Sharing.Three.Late

/-! # A double completion leaves just one other group
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Single (T : Family n) (e : Edge n) := e ∈ T ∧ ¬ Sink T (last e)
def Serial (T : Family n) := ∀ i, ¬Sink T i

theorem first_parts (s : Sink T v) :
    first T v ∈ T ∧ second T v ∈ T ∧ last (first T v) = v ∧ last (second T v) = v ∧
    first T v ≠ second T v := by
  obtain ⟨l,r,n⟩ := two le_rfl s
  exact ⟨(in_back.mp l).1,(in_back.mp r).1,advancing l,advancing r,n⟩

theorem only_two_dates (h : Shape T) (s : Sink T v) : ∃ g, Single T g := by
  obtain ⟨l,r,x,y,d⟩ := first_parts s
  have a : ¬ T ⊆ ({first T v,second T v} : Family n) := by
    intro sub
    have u := card_le_card sub
    rw [h.2.1] at u
    simp [d] at u
  obtain ⟨g,m,ng⟩ := not_subset.mp a
  refine ⟨g,m,fun u ↦ ?_⟩
  simp only [mem_insert,mem_singleton,not_or] at ng
  have t := three_groups h m l ng.1 r ng.2 d
  obtain ⟨a,b,eq⟩ := two le_rfl u
  have gv : last g ≠ v := fun e ↦ (either s (in_back.mpr ⟨m,e⟩)).elim ng.1 ng.2
  have k (q : Edge n) (hq : q ∈ back T (last g)) : q = g := by
    obtain ⟨inT,date⟩ := in_back.mp hq
    rw [t,mem_insert,mem_insert,mem_singleton] at inT
    rcases inT with rfl|rfl|rfl
    · rfl
    · exact (gv (date.symm.trans x)).elim
    exact (gv (date.symm.trans y)).elim
  exact eq ((k _ a).trans (k _ b).symm)

theorem Single.all (q : Single T g) (h : Shape T) (s : Sink T v) :
    T = {g,first T v,second T v} := by
  obtain ⟨l,r,x,y,d⟩ := first_parts s
  have a : last g ≠ v := fun e ↦ q.2 (e.symm ▸ s)
  exact three_groups h q.1 l (by rintro rfl; exact a x) r (by rintro rfl; exact a y) d

theorem Single.unique (q : Single T g) (h : Shape T) (s : Sink T v) (a : Single T e) :
    e = g := by
  have u := a.1
  rw [q.all h s,mem_insert,mem_insert,mem_singleton] at u
  obtain ⟨_,_,x,y,_⟩ := first_parts s
  have off : last e ≠ v := fun e ↦ a.2 (e.symm ▸ s)
  rcases u with rfl|rfl|rfl
  · rfl
  · exact (off x).elim
  exact (off y).elim

theorem sink_unique (h : Shape T) (s : Sink T v) (u : Sink T w) : w = v := by
  obtain ⟨g,q⟩ := only_two_dates h s
  obtain ⟨l,_,x,_,_⟩ := first_parts u
  have k := (q.all h s).subset l
  rw [mem_insert,mem_insert,mem_singleton] at k
  rcases k with z|z|z
  · exact (q.2 (by rwa [←z,x])).elim
  · exact x.symm.trans ((congrArg last z).trans (first_parts s).2.2.1)
  exact x.symm.trans ((congrArg last z).trans (first_parts s).2.2.2.1)

theorem opposite_sides (h : Shape T) (s : Sink T v) : Disjoint (left T v) (right T v) := by
  obtain ⟨l,r,x,y,d⟩ := first_parts s
  rw [right,if_pos s]
  exact disjoint_left.mpr fun _ i j ↦
    unequal_time h l r d i (in_prev.mp j).1 (x.trans y.symm)

theorem left_lt (s : Sink T v) (m : i ∈ left T v) : i < v :=
  (in_prev.mp m).2.trans_eq (first_parts s).2.2.1

theorem right_lt (s : Sink T v) (m : i ∈ right T v) : i < v := by
  rw [right,if_pos s] at m
  exact (in_prev.mp m).2.trans_eq (first_parts s).2.2.2.1

end
end Three
