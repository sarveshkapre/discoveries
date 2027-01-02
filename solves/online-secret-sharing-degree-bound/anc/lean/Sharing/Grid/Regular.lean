import Sharing.Grid.Incidence

/-! # Exactly one line per direction at each point
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

omit [NeZero h] in
theorem other (w : Wide r h) (i : Fin r) : ∃ l : Fin r, i ≠ l := by
  have := w.many
  by_cases hi : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp at this; omega⟩
  exact ⟨⟨0,by omega⟩,fun u ↦ hi (congrArg Fin.val u)⟩

def ray (i : Fin r) (a : Address k h) (j : Direction k) :=
  line e (a - shift j i.val) j

omit [NeZero h] in
@[simp] theorem own (i : Fin r) (a : Address k h) (j : Direction k) :
    e (i,a) ∈ ray e i a j := by
  simp [ray]

omit [NeZero h] in
theorem partner (i l : Fin r) (a : Address k h) (j : Direction k) :
    e (l,a + shift j ((l.val:ZMod h) - (i.val:ZMod h))) ∈ ray e i a j := by
  rw [ray,in_line,shift_sub]
  abel

theorem passage (i : Fin r) (a : Address k h) (j : Direction k) :
    ray e i a j ∈ grid e := (in_grid e).mpr ⟨_,_,rfl⟩

omit [NeZero h] in
theorem different (w : Wide r h) (i : Fin r) (a : Address k h) :
    Function.Injective (ray e i a) := by
  intro j t same
  obtain ⟨l,il⟩ := other w i
  exact (common_line e w il (own e i a j) (partner e i l a j) (own e i a t)
    (same ▸ partner e i l a j : e _ ∈ ray e i a t)).1

theorem regular (w : Wide r h) (v : Fin n) : #(incident (grid e) v) = k+2 := by
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective v
  have all : incident (grid e) (e (i,a)) = univ.image (ray e i a) := by
    ext g
    rw [incident,mem_filter,mem_image]
    constructor
    · rintro ⟨m,hg⟩
      obtain ⟨x,j,rfl⟩ := (in_grid e).mp m
      rw [(in_line e).mp hg]
      exact ⟨j,mem_univ _,by simp [ray]⟩
    rintro ⟨j,_,rfl⟩
    exact ⟨passage e i a j,own e i a j⟩
  rw [all,card_image_of_injective _ (different e w i a)]
  simp [Direction]

theorem valid (w : Wide r h) : Valid (grid e) (k+2) := by
  refine ⟨fun g hg ↦ card_pos.mp ((line_size e hg).symm ▸ Nat.lt_of_lt_of_le (by decide) w.many),
    fun g hg f hf s ↦ eq_of_subset_of_card_le s ((line_size e hf).trans (line_size e hg).symm).le,
    fun v ↦ (regular e w v).le⟩

end
end Layered
