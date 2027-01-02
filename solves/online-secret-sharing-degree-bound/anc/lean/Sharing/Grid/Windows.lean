import Sharing.Grid.Lines

/-! # Enlarging two layers one coordinate at a time
-/
namespace Layered
open Finset
noncomputable section
open scoped Classical
variable {k h : ℕ} [NeZero h]

/-- Addresses in the present and preceding layer with a prescribed suffix. -/
def window (t : ZMod h) (j : ℕ) (a : Address k h) : Finset (Address k h) :=
  univ.filter fun z ↦ (z.2 = a.2 ∨ z.2 = a.2-t) ∧
    ∀ i : Fin k, j ≤ i.val → z.1 i = a.1 i

variable (t : ZMod h) (a : Address k h) (j : Fin k)

@[simp] theorem member (m : ℕ) (z : Address k h) :
    z ∈ window t m a ↔ (z.2 = a.2 ∨ z.2 = a.2-t) ∧
      ∀ i : Fin k, m ≤ i.val → z.1 i = a.1 i := by simp [window]

@[simp] theorem here (m : ℕ) : a ∈ window t m a :=
  (member t a m a).mpr ⟨.inl rfl,fun _ _ ↦ rfl⟩

def advance (t : ZMod h) (j : Fin k) (a : Address k h) :=
  a + shift (some (some j)) t

/-- The previous layer supplies the other neighbor used at this step. -/
def witness (t : ZMod h) (a : Address k h) := a - shift (some none) t

@[simp] theorem witness_mem (m : ℕ) : witness t a ∈ window t m a := by
  simp [witness,shift]

theorem nested : window t j.val a ⊆ window t (j.val+1) a := by
  intro z u
  obtain ⟨l,o⟩ := (member t a _ _).mp u
  exact (member t a _ _).mpr ⟨l,fun i hi ↦ o i (by omega)⟩

theorem next_eq : window t (j.val+1) (advance t j a) = window t (j.val+1) a := by
  have eq (i : Fin k) (hi : j.val+1 ≤ i.val) : (advance t j a).1 i = a.1 i := by
    simp [advance,shift,show i ≠ j by omega]
  have d : (advance t j a).2 = a.2 := by simp [advance,shift]
  ext z
  rw [member,member,d]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦
    forall_congr' fun hi ↦ by rw [eq i hi]

theorem across (p : t ≠ 0) : a ∉ window t j.val (advance t j a) := by
  intro ha
  have z := ((member t _ _ _).mp ha).2 j le_rfl
  simp [advance,shift,p] at z

/-- Only the matching under consideration can cross to the old window. -/
theorem crossing (p : t ≠ 0) (s : Direction k)
    (m : advance t j a - shift s t ∈ window t j.val a) :
    advance t j a - shift s t = a := by
  have eq := ((member t _ _ _).mp m).2 j le_rfl
  rcases s with _|(_|i)
  · simp [advance,shift,p] at eq
  · simp [advance,shift,p] at eq
  by_cases v : j = i
  · subst i
    exact add_sub_cancel_right _ _
  simp [advance,shift,v,p] at eq

/-- At the last step the next layer sees just this one left neighbor.
Distinctness from the preceding layer is why we require 2t ≠ 0. -/
theorem final_cross (p : t ≠ 0) (q : t+t ≠ 0) (s : Direction k)
    (m : a + shift (some none) t - shift s t ∈ window t k a) :
    a + shift (some none) t - shift s t = a := by
  obtain ⟨l,_⟩ := (member t _ _ _).mp m
  have ne : a.2+t ≠ a.2-t := by
    intro eq
    apply q
    exact add_left_cancel (by rw [←add_assoc,eq,sub_add_cancel,add_zero] :
      a.2+(t+t) = a.2+0)
  rcases s with _|(_|i)
  · simp [shift,p,ne] at l
  · exact add_sub_cancel_right _ _
  simp [shift,p,ne] at l

end
end Layered
