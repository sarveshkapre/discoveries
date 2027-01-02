import Sharing.Scalar.Pairing

/-! # Which groups receive a separate scalar?

Every event combines either two completed groups or one by itself.
A single completion before the final time also assigns the new anchor.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {T : Family n} {e f : Edge n} {v w : Fin n}

def Early (v : Fin n) := v.val + 1 < n

def Links (T : Family n) (v : Fin n) := #(back T v) = 1 ∧ Early v

def events (T : Family n) (v : Fin n) : Family n := (pairing (back T v)).keep
def name (T : Family n) (e : Edge n) : Edge n := (pairing (back T (last e))).assign e
def mate (T : Family n) (e : Edge n) : Edge n := (pairing (back T (last e))).mate e
def Joint (T : Family n) (e : Edge n) := (pairing (back T (last e))).paired e

theorem event_count : #(events T v) = (#(back T v) + 1) / 2 := (pairing (back T v)).size

theorem stored (m : e ∈ events T v) : e ∈ back T v :=
  (pairing (back T v)).sub m

theorem named (he : e ∈ back T v) : name T e ∈ events T v := by
  rw [name,(in_back.mp he).2]
  exact (pairing (back T v)).goes _ he

theorem date (he : e ∈ T) : last (name T e) = last e :=
  (in_back.mp (stored (named (in_back.mpr ⟨he,rfl⟩)))).2

theorem event_is_name (he : e ∈ events T v) : name T e = e := by
  rw [name,(in_back.mp (stored he)).2]
  exact (pairing (back T v)).stays _ he

theorem other (he : e ∈ T) (omitted : e ∉ events T (last e)) :
    Joint T (name T e) ∧ mate T (name T e) = e := by
  have x : e ∈ back T (last e) \ events T (last e) :=
    mem_sdiff.mpr ⟨in_back.mpr ⟨he,rfl⟩,omitted⟩
  rw [Joint,mate,date he]
  exact ⟨(pairing (back T (last e))).paired_at x, (pairing (back T (last e))).back x⟩

theorem joint_data (a : Joint T e) :
    e ∈ events T (last e) ∧ mate T e ∈ back T (last e) \ events T (last e) ∧
    name T (mate T e) = e := by
  have t := (pairing (back T (last e))).partner e a
  have old : mate T e ∈ back T (last e) := (mem_sdiff.mp t.1).1
  refine ⟨?_, t.1, ?_⟩
  · have k := (pairing (back T (last e))).goes _ old
    rwa [show (pairing (back T (last e))).assign (mate T e) = e from t.2] at k
  rw [name,(in_back.mp old).2]
  exact t.2

theorem joint_main (a : Joint T e) :
    e ∈ back T (last e) ∧ mate T e ∈ back T (last e) ∧ e ≠ mate T e := by
  obtain ⟨m,h,_⟩ := joint_data a
  obtain ⟨b,x⟩ := mem_sdiff.mp h
  exact ⟨stored m,b,fun eq ↦ x (eq ▸ m)⟩

theorem Links.member (a : Links T v) : first T v ∈ back T v :=
  selected (card_pos.mp (by rw [a.1]; decide))

theorem Links.unique (a : Links T v) (he : e ∈ back T v) : e = first T v :=
  card_le_one.mp a.1.le _ he _ a.member

theorem main (a : Links T v) : first T v ∈ events T v := by
  have h := named a.member
  rwa [a.unique (stored h)] at h

theorem not_joint (a : Links T (last e)) : ¬ Joint T e := by
  intro j
  obtain ⟨x,y,z⟩ := joint_main j
  exact z ((a.unique x).trans (a.unique y).symm)

def left (T : Family n) (e : Edge n) : Edge n :=
  if Links T (last e) then e else prev e

def right (T : Family n) (e : Edge n) : Edge n :=
  if Joint T e then prev (mate T e) else left T e

theorem joint_left (a : Joint T e) : left T e = prev e :=
  if_neg (fun h ↦ not_joint h a)

theorem joint_right (a : Joint T e) : right T e = prev (mate T e) := if_pos a

theorem seen_first (T : Family n) (l : w ≤ v) : first (past T v) w = first T w := by
  simp only [first,seen T l]
theorem seen_links (T : Family n) (l : w ≤ v) : Links (past T v) w ↔ Links T w := by
  simp only [Links,seen T l]
theorem seen_events (T : Family n) (l : w ≤ v) : events (past T v) w = events T w := by
  exact congrArg (fun A ↦ (pairing A).keep) (seen T l)
theorem seen_joint (T : Family n) (l : last e ≤ v) : Joint (past T v) e ↔ Joint T e := by
  exact iff_of_eq (congrArg (fun A ↦ (pairing A).paired e) (seen T l))
theorem seen_sides (T : Family n) (l : last e ≤ v) :
    left (past T v) e = left T e ∧ right (past T v) e = right T e := by
  have m : mate (past T v) e = mate T e :=
    congrArg (fun A ↦ (pairing A).mate e) (seen T l)
  simp only [right,left,Links,seen_joint T l,m,seen T l]
  constructor <;> congr 2

end
end Extra
