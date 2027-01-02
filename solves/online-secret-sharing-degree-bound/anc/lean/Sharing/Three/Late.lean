import Sharing.Three.Order

/-! # All but the last two groups are already known
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem before_clock (a : i < clock T) : Initial T i :=
  by_contradiction fun m ↦ a.not_ge (clock_data m).1

theorem clock_late (a : ¬Early (clock T)) (m : ¬Initial T v) : ¬Early v := by
  have u := (clock_data m).1
  unfold Early at *
  omega

theorem last_double (h : Shape T) (a : ¬Early (clock T)) (m : ¬Initial T v) :
    Sink T v := by
  have u := clock_late a m
  have le : #(T \ back T v) ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have y (r : Edge n) (hr : r ∈ T \ back T v) : last r < clock T := by
      obtain ⟨b,k⟩ := mem_sdiff.mp hr
      have l : last r ≠ v := fun l ↦ k (in_back.mpr ⟨b,l⟩)
      have c := end_eq u a
      unfold Early at *
      omega
    have x := y e he
    have z := y f hf
    exact Opens.unique ⟨(mem_sdiff.mp he).1,before_clock x⟩ ⟨(mem_sdiff.mp hf).1,before_clock z⟩
  rw [card_sdiff_of_subset (show back T v ⊆ T from filter_subset _ _),h.2.1] at le
  have d := back_size h.1 v
  unfold Sink
  omega

theorem live_time (h : Shape T) (m : ¬Initial T v) (a : ¬Sink T v) : Early (clock T) :=
  by_contradiction fun k ↦ a (last_double h k m)

theorem older_group (l : ¬Early (clock T)) (hf : f ∈ T) (a : last f < v) : Opens T f := by
  have u : last f < clock T := by unfold Early at *; omega
  exact ⟨hf,before_clock u⟩

def Weak (T : Family n) := ¬Early (clock T) ∧ ∃ g, FirstTriple T g

def Twice (T : Family n) (v : Fin n) := Weak T ∧ Sink T v ∧
  ∃ g, FirstTriple T g ∧ left T v ⊆ g ∧ right T v ⊆ g

theorem tall_of_last (h : Shape T) (w : ¬Weak T) (l : ¬Early (clock T))
    (o : old T i e) : ∃ f, FirstPair T f ∧ i ∈ f := by
  obtain ⟨f,hf,m,t⟩ := o
  have u := older_group l hf t
  exact ⟨f,⟨u,(h.2.2.2 _ hf).resolve_left fun y ↦ w ⟨l,f,u,y⟩⟩,m⟩

theorem old_person (m : old T i e) : i < last e := by
  obtain ⟨f,_,k,u⟩ := m
  exact (le_last k).trans_lt u

theorem never_old (m : Opens T e) (i : Fin n) : ¬old T i e :=
  fun o ↦ old_after m.1 o m.2

theorem early_clock_one (h : Shape T) (m : old T i e) (he : e ∈ T) (s : ¬Sink T (last e)) :
    Early (clock T) := live_time h (old_after he m) s

end
end Three
