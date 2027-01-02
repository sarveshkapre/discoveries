import Sharing.Three.Meeting

/-! # Which coordinates each earlier person contributes
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Mated (T : Family n) (i : Fin n) := ∃ e, FirstPair T e ∧ i ∈ e
def mate (T : Family n) (i : Fin n) :=
  if m : ∃ j, i ≠ j ∧ FirstPair T {i,j} then m.choose else i

theorem partner_data (u : Mated T i) : i ≠ mate T i ∧ FirstPair T {i,mate T i} := by
  have b : ∃ j, i ≠ j ∧ FirstPair T {i,j} := by
    obtain ⟨e,t,m⟩ := u
    have a : (e.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem m,t.2]; decide)
    obtain ⟨j,hj⟩ := a
    obtain ⟨ne,l⟩ := mem_erase.mp hj
    exact ⟨j,ne.symm,by rwa [←exact_pair t.2 m l ne.symm]⟩
  rw [mate,dif_pos b]
  exact b.choose_spec

theorem Mated.first (u : Mated T i) : Initial T i := by
  obtain ⟨e,m,h⟩ := u
  exact m.1.2.before (le_last h)

def Ordinary (T : Family n) (e : Edge n) := ¬ Sink T (last e)
def area (T : Family n) (e : Edge n) := if Ordinary T e then e else prev e
def Active (T : Family n) (I e : Edge n) :=
  e ∈ T ∧ (Ordinary T e ∨ last e ∈ I)

theorem area_sub : area T e ⊆ e := by
  unfold area
  split
  · exact Subset.rfl
  exact erase_subset _ _

theorem absent (no : ¬wins T I) (m : Active T I e) : (area T e \ I).Nonempty := by
  unfold area
  split
  · exact sdiff_nonempty.mpr fun b ↦ no ⟨e,m.1,b⟩
  · next a =>
    obtain ⟨i,hi,off⟩ := Hyper.missing no m.1 (m.2.resolve_left a)
    exact ⟨i,mem_sdiff.mpr ⟨hi,off⟩⟩

def solo (T : Family n) (e : Edge n) (i : Fin n) := old T i e ∧ Tall T i
def inclined (T : Family n) (e : Edge n) (i : Fin n) := old T i e ∧ ¬Weak T

def scale (T : Family n) (e : Edge n) (F : Type) [Field F] : F :=
  if Twice T (last e) then 2 else 1

def vector (z : Fin n → F) (T : Family n) (e : Edge n)
    (i : Fin n) (a : Plane F) (b : F) :=
  scale T e F • a + if inclined T e i then b • (-z i, (1:F)) else 0

def rate (T : Family n) (e : Edge n) (i : Fin n) (a b : F) :=
  if solo T e i then b else a

def inner (T : Family n) (e : Edge n) :=
  if FirstTriple T e then Extra.cross e e else ∅

def outside (T : Family n) (v : Fin n) := Extra.cross (left T v) (right T v)
def source (T : Family n) (v : Fin n) (p : Edge n) := (address (left T v) (right T v) p).1

def fee (T : Family n) (v : Fin n) (p : Edge n) (a : Fin n → F) (b : Edge n → F) :=
  if FirstPair T p then -a (source T v p) else b p

theorem scale_one (m : Ordinary T e) : scale T e F = 1 :=
  if_neg fun h ↦ m h.2.1

theorem opened (m : Opens T e) : Ordinary T e := m.solo

end
end Three
