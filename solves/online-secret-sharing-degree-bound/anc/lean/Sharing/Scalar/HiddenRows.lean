import Sharing.Scalar.RowBalance
import Sharing.Scalar.CrossPairs
import Sharing.Scalar.CommonDates

/-! # Equations seen by a losing coalition

Only observed row outputs need to stay fixed. The exception is a single
completion that assigns a future anchor. Its equation must hold with the
prescribed change in that anchor even when the recipient is missing.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}

abbrev Cell (n : ℕ) := Edge n × ℕ
def cell (T : Family n) (d : ℕ) (e p : Edge n) : Cell n := (p,slot T d p e)

def Active (T : Family n) (I e : Edge n) :=
  e ∈ events T (last e) ∧ (last e ∈ I ∨ Links T (last e))

def hidden (T : Family n) (I e : Edge n) :=
  cross (left T e \ I) (right T e \ I)

def row (T : Family n) (I : Edge n) (d : ℕ) (e : Edge n) : Finset (Cell n) :=
  if Active T I e then (hidden T I e).image (cell T d e) else ∅

variable {x y : Cell n}

theorem entry : x ∈ row T I d e ↔
    Active T I e ∧ x.1 ∈ hidden T I e ∧ x.2 = slot T d x.1 e := by
  by_cases a : Active T I e
  · rcases x with ⟨p,r⟩
    simp [row,a,cell,eq_comm]
  simp [row,a]

theorem on_both (a : e ∈ events T (last e)) (m : p ∈ cross (left T e) (right T e)) :
    e ∈ common T p := by
  obtain ⟨i,hi,j,hj,_,rfl⟩ := crossing.mp m
  rw [mem_common,forall_mem_insert]
  refine ⟨on_date.mpr ⟨a,Or.inl hi⟩,?_⟩
  intro u hu
  rw [mem_singleton.mp hu]
  exact on_date.mpr ⟨a,Or.inr hj⟩

theorem present (u : x ∈ row T I d e) : e ∈ common T x.1 := by
  obtain ⟨a,g,_⟩ := entry.mp u
  rw [hidden,remaining] at g
  exact on_both a.1 (mem_filter.mp g).1

theorem active_sides (no : ¬ wins T I) (a : Active T I e) :
    (left T e \ I).Nonempty ∧ (right T e \ I).Nonempty := by
  have he := (in_back.mp (stored a.1)).1
  have l : (left T e \ I).Nonempty := by
    unfold left
    split
    · exact sdiff_nonempty.mpr (fun h ↦ no ⟨e,he,h⟩)
    · next h =>
      obtain ⟨i,hi,m⟩ := missing no he (a.2.resolve_right h)
      exact ⟨i,mem_sdiff.mpr ⟨hi,m⟩⟩
  refine ⟨l,?_⟩
  unfold right
  split
  · next j =>
    obtain ⟨q,r⟩ := in_back.mp (joint_main j).2.1
    have obs := a.2.resolve_right (fun h ↦ not_joint h j)
    obtain ⟨i,hi,m⟩ := missing no q (by rwa [r])
    exact ⟨i,mem_sdiff.mpr ⟨hi,m⟩⟩
  exact l

/-- The pair list determines the hidden label set, even after forgetting
the calendar index. -/
theorem project (a : Active T I e) :
    (row T I d e).image Prod.fst = hidden T I e := by
  rw [row,if_pos a,image_image]
  exact image_id

theorem alternate (hard : ¬ Single (row T I d) e) (m : x ∈ row T I d e) :
    ∃ f, e ≠ f ∧ x ∈ row T I d f := by
  by_contra! h
  apply hard
  exact ⟨x,m,eq_singleton_iff_unique_mem.mpr ⟨(sees _).mpr m,
    fun f hf ↦ by by_contra neq; exact h f (Ne.symm neq) ((sees _).mp hf)⟩⟩

theorem repeat_dates (g : Valid T d) (hd : 2 ≤ d)
    (u : x ∈ row T I d e) (w : x ∈ row T I d f) (ne : e ≠ f) (a : i ∈ x.1) :
    common T x.1 = dates T i ∧ #(dates T i) = d ∧
    (index T x.1 e = d-2 ∧ index T x.1 f = d-1 ∨
     index T x.1 e = d-1 ∧ index T x.1 f = d-2) :=
  collision g hd (present u) (present w) ne
    ((entry.mp u).2.2.symm.trans (entry.mp w).2.2) a

theorem full (g : Valid T d) (hd : 2 ≤ d) (hard : ¬Single (row T I d) e)
    (u : x ∈ row T I d e) (a : i ∈ x.1) : common T x.1 = dates T i ∧ #(dates T i) = d := by
  obtain ⟨_,ne,w⟩ := alternate hard u
  have r := repeat_dates g hd u w ne a
  exact ⟨r.1,r.2.1⟩

end
end Extra
