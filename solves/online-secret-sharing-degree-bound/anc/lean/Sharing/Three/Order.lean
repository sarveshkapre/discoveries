import Sharing.Three.Timing

/-! # Intersections of one triple and two pairs
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

omit [NeZero n] in
theorem unique_triple (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (u : #e = 3) (v : #f = 3) :
    e = f := by
  obtain ⟨g,k⟩ := card_eq_one.mp h.2.2.1
  have a : e ∈ T.filter (fun r ↦ #r = 3) := mem_filter.mpr ⟨he,u⟩
  have b : f ∈ T.filter (fun r ↦ #r = 3) := mem_filter.mpr ⟨hf,v⟩
  rw [k,mem_singleton] at a b
  exact a.trans b.symm

omit [NeZero n] in
theorem at_pair (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f) :
    #e = 2 ∨ #f = 2 := by
  by_contra! p
  exact ne (unique_triple h he hf ((h.2.2.2 _ he).resolve_right p.1)
    ((h.2.2.2 _ hf).resolve_right p.2))

omit [NeZero n] in
theorem exact_pair (u : #e = 2) (a : i ∈ e) (b : j ∈ e) (ne : i ≠ j) :
    e = {i,j} :=
  (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
    (by simp [ne,u])).symm

omit [NeZero n] in
theorem one_shared (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (a : i ∈ e) (b : i ∈ f) (c : j ∈ e) (d : j ∈ f) : i = j := by
  by_contra k
  rcases at_pair h he hf ne with x|y
  · exact ne (h.1.minimal _ he _ hf (by rw [exact_pair x a c k]; simp [insert_subset_iff,b,d]))
  exact ne (h.1.minimal _ hf _ he (by rw [exact_pair y b d k]; simp [insert_subset_iff,a,c])).symm

theorem unequal_time (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (a : i ∈ prev e) (b : i ∈ f) : last e ≠ last f := by
  intro q
  exact (in_prev.mp a).2.ne (one_shared h he hf ne (in_prev.mp a).1 b
    (h.1.mem he) (by rw [q]; exact h.1.mem hf))

omit [NeZero n] in
theorem three_groups (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (u : e ≠ f)
    (hg : g ∈ T) (v : e ≠ g) (w : f ≠ g) : T = {e,f,g} :=
  (eq_of_subset_of_card_le (by simp [insert_subset_iff,he,hf,hg])
    (by simp [u,v,w,h.2.1])).symm

theorem thin_prefix (h : Shape T) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (a : v < last e) (b : v < last f) : Initial T v := by
  have sub : past T v ⊆ (T.erase e).erase f := by
    intro g m
    obtain ⟨mg,l⟩ := in_past.mp m
    exact mem_erase.mpr ⟨fun q ↦ b.not_ge (q ▸ l),mem_erase.mpr ⟨fun q ↦ a.not_ge (q ▸ l),mg⟩⟩
  apply (card_le_card sub).trans_lt
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hf⟩),card_erase_of_mem he,h.2.1]
  decide

theorem sink_initial (h : Shape T) (s : Sink T v) (l : i < v) : Initial T i := by
  obtain ⟨x,y,b⟩ := two le_rfl s
  exact thin_prefix h (in_back.mp x).1 (in_back.mp y).1 b
    (by rwa [advancing x]) (by rwa [advancing y])

end
end Three
