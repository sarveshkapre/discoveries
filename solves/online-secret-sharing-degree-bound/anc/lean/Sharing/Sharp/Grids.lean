import Sharing.Sharp.Independence
import Sharing.Scalar.RowBalance

/-! # Which pairs can pay a joint coordinate?
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def left (T : Family n) (v : Fin n) := prev (first T v)
def right (T : Family n) (v : Fin n) :=
  if Sink T v then prev (second T v) else select (prior T)
def common (T : Family n) (v : Fin n) := left T v ∩ right T v
def across (T : Family n) (v : Fin n) :=
  if Sink T v then right T v else right T v \ left T v
def grid (T : Family n) (v : Fin n) := Extra.cross (left T v) (across T v)
def bill (T : Family n) (I : Edge n) (v : Fin n) :=
  if v ∈ I ∧ Thin T v then Extra.cross (left T v \ I) (across T v \ I) else ∅

theorem charged : p ∈ bill T I v ↔
    (v ∈ I ∧ Thin T v) ∧ p ∈ grid T v ∧ ∀ i ∈ p, i ∉ I := by
  rw [bill,Extra.remaining]
  split <;> simp_all [grid]

theorem Thin.head (a : Thin T v) : first T v ∈ back T v := by
  apply selected
  apply card_pos.mp
  rcases a with b|b
  · rw [b]; decide
  · rw [b.2.1]; decide

theorem Patch.single (a : Patch T v) (h : e ∈ back T v) : e = first T v := by
  have m : Thin T v := Or.inr a
  exact card_eq_one.mp a.2.1 |>.elim fun _ eq ↦
    (mem_singleton.mp (eq ▸ h)).trans (mem_singleton.mp (eq ▸ m.head)).symm

theorem Patch.alone (a : Patch T v) (b : Thin T w) : v = w := by
  apply end_eq a.1.1
  rcases b with r|r
  · exact fun y ↦ a.1.2 ⟨_,mem_filter.mpr ⟨mem_univ _,y,r⟩⟩
  exact r.1.1

theorem both_sinks (a : Thin T v) (b : Thin T w) (ne : v ≠ w) :
    Sink T v ∧ Sink T w :=
  ⟨a.resolve_right (fun r ↦ ne (r.alone b)),b.resolve_right (fun r ↦ ne (r.alone a).symm)⟩

theorem at_sink (s : Sink T v) (m : p ∈ grid T v) (h : i ∈ p) :
    ∃ e ∈ back T v, i ∈ prev e := by
  obtain ⟨a,b,_⟩ := two le_rfl s
  rw [grid,across,if_pos s,right,if_pos s] at m
  obtain ⟨u,hu,t,ht,_,rfl⟩ := Extra.crossing.mp m
  rcases (show i = u ∨ i = t by simpa using h) with rfl|rfl
  · exact ⟨_,a,hu⟩
  exact ⟨_,b,ht⟩

theorem again (d : ¬Extra.Single (bill T I) v) (m : p ∈ bill T I v) :
    ∃ w, v ≠ w ∧ p ∈ bill T I w := by
  by_contra! k
  exact d ⟨_,m,eq_singleton_iff_unique_mem.mpr ⟨(Extra.sees _).mpr m,fun w h ↦
    (by_contradiction (k w · ((Extra.sees _).mp h)) : v = w).symm⟩⟩

theorem same_date (h : Valid T 2) (a : p ∈ bill T I v) (b : g ∈ bill T I v)
    (ip : i ∈ p) (ig : i ∈ g) (r : v ≠ w) (s : v ≠ j)
    (u : p ∈ bill T I w) (t : g ∈ bill T I j) : w = j := by
  obtain ⟨sv,sw⟩ := both_sinks (charged.mp a).1.2 (charged.mp u).1.2 r
  have sj := (both_sinks (charged.mp b).1.2 (charged.mp t).1.2 s).2
  obtain ⟨e,he,ie⟩ := at_sink sv (charged.mp a).2.1 ip
  obtain ⟨f,hf,if'⟩ := at_sink sw (charged.mp u).2.1 ip
  obtain ⟨k,hk,ik⟩ := at_sink sj (charged.mp t).2.1 ig
  have ne : e ≠ f := fun eq ↦ r ((advancing he).symm.trans (eq.symm ▸ advancing hf))
  rcases only_two h (in_back.mp he).1 (in_back.mp hf).1 ne (in_prev.mp ie).1
      (in_prev.mp if').1 (in_back.mp hk).1 (in_prev.mp ik).1 with rfl|rfl
  · exact (s ((advancing he).symm.trans (advancing hk))).elim
  exact (advancing hf).symm.trans (advancing hk)

end
end Incidence
