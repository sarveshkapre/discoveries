import Sharing.Sharp.Interaction

/-! # An earlier use supplies a reserve or the omitted direction

A missing participant on two sides of the same double completion
already forces two different directions.
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {ω : Weight F n}

theorem weak_is_thin (g : Valid T 2) (he : e ∈ T) (sh : Short T (last e))
    (hf : f ∈ T) (time : last f < last e) : Thin T (last e) := by
  by_cases a : #(back T (last e)) = 2
  · exact .inl a
  have size := card_pos.mpr (show (back T (last e)).Nonempty from ⟨e,back_mem he⟩)
  have top := back_size g (last e)
  have early : Early (last f) := by unfold Early; omega
  exact .inr ⟨sh,by omega,⟨f,mem_filter.mpr ⟨hf,early⟩⟩⟩

def EndRow (T : Family n) (I : Edge n) (ω : Weight F n) (i : Fin n)
    (e f : Edge n) :=
  f ∈ T ∧ Short T (last f) ∧ Thin T (last f) ∧ i ∈ singles T f ∧ i ∉ I ∧
    ω f ≠ 0 ∧ (e = f ∨ ∀ x, ω e x + ω f x = 0)

namespace Relation
variable (b : Relation z T I ω)
include b

theorem transfer (g : Valid T 2) (a : ω e ≠ 0) (mi : i ∈ hidden T I e)
    (ne : e ≠ f) (mj : i ∈ hidden T I f) (c : ω f ≠ 0) (time : last e < last f) :
    ω f (ray (z i)) = 0 ∨
    (EndRow T I ω i e f ∧ EndRow T I ω i f f) := by
  have ie := in_points (mem_sdiff.mp mi).1
  have jf := in_points (mem_sdiff.mp mj).1
  have prev : i ∈ prev f := in_prev.mpr ⟨jf,lt_of_le_of_lt (le_last ie) time⟩
  by_cases sh : Short T (last f)
  · have thin := weak_is_thin g (b.present c) sh (b.present a) time
    have solo : Solo T i f := by
      intro q hq iq date
      exact (only_two g (b.present a) (b.present c) ne ie jf hq iq).resolve_left
        (fun eq ↦ time.ne (eq ▸ date))
    have single : i ∈ singles T f := mem_filter.mpr ⟨prev,solo⟩
    have out := (mem_sdiff.mp mi).2
    exact .inr ⟨⟨b.present c,sh,thin,single,out,c,.inr (b.opposite g a mi ne mj c)⟩,
      ⟨b.present c,sh,thin,single,out,c,.inl rfl⟩⟩
  exact .inl (b.spare g c mj ⟨prev,⟨e,b.present a,ie,time⟩,sh⟩)

theorem direction (g : Valid T 2) (a : ω e ≠ 0) (mi : i ∈ hidden T I e) :
    ω e (ray (z i)) = 0 ∨ ∃ f, EndRow T I ω i e f := by
  obtain ⟨f,ne,mj,c⟩ := b.other a mi
  rcases lt_trichotomy (last e) (last f) with lt|eq|gt
  · rcases b.transfer g a mi ne mj c lt with d|d
    · have q := b.opposite g a mi ne mj c (ray (z i))
      exact .inl (by simpa [d] using q)
    exact .inr ⟨f,d.1⟩
  · have u := b.present a
    have v := b.present c
    have x := b.blind e (.inl (double g u v ne eq))
    have y := b.blind f (.inl (double g v u ne.symm eq.symm))
    have other := b.opposite g a mi ne mj c (ray (slope T f F))
    rw [y,add_zero] at other
    exact (directions g u v ne eq (difference x other a)).elim
  rcases b.transfer g c mj ne.symm mi a gt with d|d
  · exact .inl d
  exact .inr ⟨e,d.2⟩

theorem end_direction (u : EndRow T I ω i e f) : ω e (ray (slope T f F)) = 0 := by
  have t := b.blind f u.2.2.1
  rcases u.2.2.2.2.2.2 with rfl|d
  · exact t
  simpa [t] using d (ray (slope T f F))

end Relation

end
end Incidence
