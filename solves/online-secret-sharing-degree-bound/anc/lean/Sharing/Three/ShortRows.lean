import Sharing.Three.Choose

/-! # Only an opening triple can contain two repeated people without an extra scalar
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Free (T : Family n) (i : Fin n) :=
  Tall T i ∨ ∀ e ∈ T, ∀ f ∈ T, i ∈ e → i ∈ f → e = f

theorem multiple (m : ¬Free T i) (e : Edge n) :
    ∃ f ∈ T, e ≠ f ∧ i ∈ f := by
  by_contra! u
  have unique (f) (hf : f ∈ T) (b : i ∈ f) : e = f :=
    by_contradiction fun ne ↦ u _ hf ne b
  exact m (Or.inr fun f hf g hg b c ↦ (unique _ hf b).symm.trans (unique _ hg c))

theorem Serial.opens (r : Serial T) (h : Shape T) : ∃ g, Opens T g := by
  obtain ⟨g,hg,m⟩ := exists_min_image T last (card_pos.mp (by rw [h.2.1]; decide))
  refine ⟨g,hg,?_⟩
  apply Nat.lt_succ_of_le
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨u,x⟩ := in_past.mp he
  obtain ⟨v,y⟩ := in_past.mp hf
  have t := (x.antisymm (m _ u)).trans (m _ v |>.antisymm y)
  exact by_contradiction fun ne ↦ r _ (double h.1 u v ne t)

theorem few (r : Serial T) (h : Shape T) (he : e ∈ T) (b : ¬ FirstTriple T e)
    (l : i ∈ e) (u : j ∈ e) (a : ¬Free T i) (c : ¬ Free T j) : i = j := by
  obtain ⟨g,k⟩ := r.opens h
  by_cases eq : e = g
  · subst g
    have p : FirstPair T e := ⟨k,(h.2.2.2 _ he).resolve_left (fun x ↦ b ⟨k,x⟩)⟩
    exact (a (.inl (.inr ⟨_,p,l⟩))).elim
  by_cases s : #e = 2
  · have z : Tall T (last e) := .inl fun q ↦ eq (Opens.unique ⟨he,q⟩ k)
    by_contra ne
    have m := (exact_pair s l u ne).subset (h.1.mem he)
    rw [mem_insert,mem_singleton] at m
    rcases m with d|d
    · exact a (.inl (d ▸ z))
    exact c (.inl (d ▸ z))
  have gp : FirstPair T g := ⟨k,(at_pair h he k.1 eq).resolve_left s⟩
  obtain ⟨f,hf,ne,fi⟩ := multiple a e
  have z : f ≠ g := fun e ↦ a (.inl (.inr ⟨g,gp,e ▸ fi⟩))
  obtain ⟨p,hp,t,pj⟩ := multiple c e
  have d := (three_groups h he hf ne k.1 eq z).subset hp
  rw [mem_insert,mem_insert,mem_singleton] at d
  rcases d with rfl|rfl|rfl
  · contradiction
  · exact one_shared h he hf ne l fi u pj
  exact (c (.inl (.inr ⟨_,gp,pj⟩))).elim

end
end Three
