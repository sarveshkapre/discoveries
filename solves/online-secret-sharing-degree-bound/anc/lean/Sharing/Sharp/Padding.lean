import Sharing.Sharp.Addresses

/-! # One address per unordered pair, with a specified side for a patch
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def address (A B p : Edge n) : Fin n × Fin n :=
  if a : p ∈ Extra.cross A B then
    let b := Extra.crossing.mp a
    (b.choose,b.choose_spec.2.choose)
  else (0,0)

theorem addressed {A B : Edge n} (a : p ∈ Extra.cross A B) :
    (address A B p).1 ∈ A ∧ (address A B p).2 ∈ B ∧
    (address A B p).1 ≠ (address A B p).2 ∧ p = {(address A B p).1,(address A B p).2} := by
  rw [address,dif_pos a]
  have t := (Extra.crossing.mp a).choose_spec
  exact ⟨t.1,t.2.choose_spec⟩

def pad (T : Family n) (r : Seeds F n) (A B p : Edge n) :=
  slot T r (address A B p).1 (address A B p).2

def interior (T : Family n) (r : Seeds F n) (e : Edge n) :=
  ∑ p ∈ internal T e, pad T r (singles T e) (singles T e) p • up F

def outer (T : Family n) (r : Seeds F n) (v : Fin n) :=
  ∑ p ∈ grid T v, pad T r (left T v) (across T v) p

/-- Both sides can read any crossing pair at a double completion.
A single terminal patch needs only its left endpoint. -/
theorem partner (h : Valid T 2) (a : Thin T v) (iL : i ∈ left T v)
    (ja : j ∈ across T v) : Future T v i ∧ Live T j ∧ j < v := by
  refine ⟨⟨_,a.head,iL⟩,?_⟩
  rcases a with s|s
  · rw [across,if_pos s,right,if_pos s] at ja
    have t : Future T v j := ⟨_,(two le_rfl s).2.1,ja⟩
    exact ⟨t.live h,t.lt⟩
  rw [across,if_neg s.not_sink] at ja
  have m := (le_last (mem_sdiff.mp ja).1).trans_lt s.earlier
  have l := s.1.1
  have early : Early j := by unfold Early at *; omega
  have bd := back_size h j
  have ne : ¬Sink T j := fun r ↦ s.1.2 ⟨_,mem_filter.mpr ⟨mem_univ _,early,r⟩⟩
  exact ⟨⟨early,lt_of_le_of_ne bd ne⟩,m⟩

end
end Incidence
