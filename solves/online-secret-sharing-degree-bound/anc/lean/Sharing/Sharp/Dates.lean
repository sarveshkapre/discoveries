import Sharing.Scalar.Events
import Sharing.Scalar.CrossPairs

/-! # What the dealer has seen

A double completion is a sink. Its two earlier sets are always
projected in different directions. At an ordinary nonfinal completion
the last participant contributes the residual as a new primary.
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Sink (T : Family n) (v : Fin n) := #(back T v) = 2
def Live (T : Family n) (v : Fin n) := Early v ∧ #(back T v) < 2

def prior (T : Family n) := T.filter fun e ↦ Early (last e)
def sinks (T : Family n) := univ.filter fun i ↦ Early i ∧ Sink T i

/-- At the last step only, each earlier person may have one fewer
reserve than usual. Any earlier sink prevents this loss. -/
def Short (T : Family n) (v : Fin n) := ¬ Early v ∧ ¬ (sinks T).Nonempty
def Patch (T : Family n) (v : Fin n) :=
  Short T v ∧ #(back T v) = 1 ∧ (prior T).Nonempty
def Thin (T : Family n) (v : Fin n) := Sink T v ∨ Patch T v

def points (T : Family n) (e : Edge n) :=
  if Links T (last e) then e else prev e

def Active (T : Family n) (I e : Edge n) :=
  e ∈ T ∧ (Links T (last e) ∨ last e ∈ I)

def old (T : Family n) (i : Fin n) (e : Edge n) :=
  ∃ f ∈ T, i ∈ f ∧ last f < last e
def Uses (T : Family n) (i : Fin n) (e : Edge n) :=
  i ∈ prev e ∧ old T i e ∧ ¬Short T (last e)

def Solo (T : Family n) (i : Fin n) (e : Edge n) :=
  ∀ f ∈ T, i ∈ f → last f = last e → f = e
def singles (T : Family n) (e : Edge n) := (prev e).filter fun i ↦ Solo T i e

def internal (T : Family n) (e : Edge n) :=
  if Short T (last e) ∧ Thin T (last e) then
    Extra.cross (singles T e) (singles T e) else ∅

def slope (T : Family n) (e : Edge n) (F : Type) [Field F] : F :=
  if e = first T (last e) then 0 else 1

omit [NeZero n] in
theorem end_eq (a : ¬Early v) (b : ¬Early w) : v = w := by
  unfold Early at *
  omega

theorem terminal (a : ¬Early v) : past T v = T := by
  ext e
  simp only [in_past]
  unfold Early at a
  exact and_iff_left (by omega)

theorem before (h : i ∈ prev e) : Early i := by
  have c := (in_prev.mp h).2
  unfold Early
  omega

theorem advancing (h : e ∈ back T v) : last e = v := (in_back.mp h).2

theorem back_mem (h : e ∈ T) : e ∈ back T (last e) := in_back.mpr ⟨h,rfl⟩

theorem either (a : Sink T v) (h : e ∈ back T v) :
    e = first T v ∨ e = second T v := by
  obtain ⟨u,w,d⟩ := two le_rfl a
  have eq : back T v = {first T v,second T v} :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff,u,w]) (by simp [d,show #(back T v) = 2 from a])).symm
  simpa only [eq,mem_insert,mem_singleton] using h

theorem back_size (h : Valid T 2) (v : Fin n) : #(back T v) ≤ 2 :=
  le_trans (Nat.le_add_right _ _) (h.split v)

theorem live_before (h : Valid T 2) (he : e ∈ T) (hi : i ∈ prev e) : Live T i :=
  ⟨before hi,h.before he hi⟩

theorem in_points (hi : i ∈ points T e) : i ∈ e := by
  unfold points at hi
  split at hi
  · exact hi
  exact (in_prev.mp hi).1

theorem contributes (hi : i ∈ prev e) : i ∈ points T e := by
  unfold points
  split
  · exact (in_prev.mp hi).1
  exact hi

theorem missing (no : ¬wins T I) (a : Active T I e) :
    (points T e \ I).Nonempty := by
  unfold points
  split
  · exact sdiff_nonempty.mpr fun sub ↦ no ⟨e,a.1,sub⟩
  · next l =>
    obtain ⟨i,hi,off⟩ := Hyper.missing no a.1 (a.2.resolve_left l)
    exact ⟨i,mem_sdiff.mpr ⟨hi,off⟩⟩

omit [NeZero n] in
theorem only_two (h : Valid T 2) (he : e ∈ T) (hf : f ∈ T)
    (ne : e ≠ f) (ie : i ∈ e) (jf : i ∈ f) (hg : g ∈ T) (ig : i ∈ g) :
    g = e ∨ g = f := by
  have eq : ({e,f} : Family n) = incident T i := by
    apply eq_of_subset_of_card_le
    · simp [incident,insert_subset_iff,he,hf,ie,jf]
    · exact (h.degree i).trans_eq (by simp [ne])
  have t : g ∈ incident T i := mem_filter.mpr ⟨hg,ig⟩
  simpa [←eq] using t

theorem double (h : Valid T 2) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (time : last e = last f) : Sink T (last e) := by
  have sub : ({e,f} : Family n) ⊆ back T (last e) :=
    insert_subset (back_mem he) (singleton_subset_iff.mpr (in_back.mpr ⟨hf,time.symm⟩))
  exact le_antisymm (back_size h _) ((card_le_card sub).trans' (by simp [ne]))

end
end Incidence
