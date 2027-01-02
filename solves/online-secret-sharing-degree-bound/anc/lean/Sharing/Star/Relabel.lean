import Sharing.Comparison.RestrictionToPairs

/-! # Move the prescribed leaves into any old positions
-/
namespace StarPrefix
open Finset Hyper
noncomputable section
variable {P : Type} [DecidableEq P] {U : Finset P}

theorem align [Finite P] {A B : Finset P} (size : #A = #B) :
    ∃ f : Equiv.Perm P, A.map f.toEmbedding = B := by
  let e := equivOfCardEq size
  let f := Equiv.extendSubtype (p:=fun z ↦ z ∈ A) (q:=fun z ↦ z ∈ B) e
  refine ⟨f,eq_of_subset_of_card_le ?_ (by rw [card_map,size])⟩
  intro v h
  obtain ⟨a,ha,rfl⟩ := mem_map.mp h
  exact Equiv.extendSubtype_mem e a ha

/-- We may shuffle a single pool and leave all other positions fixed. -/
theorem arrange {A L : Finset P} (sa : A ⊆ U) (sl : L ⊆ U) (size : #A = #L) :
    ∃ f : Equiv.Perm P, A.map f.toEmbedding = L ∧ U.map f.toEmbedding = U ∧
      ∀ v ∉ U, f v = v := by
  let incl (s : Finset P) := s.subtype (fun x ↦ x ∈ U)
  have eq : #(incl A) = #(incl L) := by
    simp only [incl,card_subtype,filter_mem_eq_inter,inter_eq_left.mpr sa,
      inter_eq_left.mpr sl,size]
  obtain ⟨g,hg⟩ := align eq
  let u := Equiv.refl {x // x ∈ U}
  let f := g.extendDomain u
  have act (x : P) (hx : x ∈ U) : f x = (g ⟨x,hx⟩).val :=
    g.extendDomain_apply_subtype u hx
  refine ⟨f,eq_of_subset_of_card_le ?_ (by rw [card_map,size]),
    eq_of_subset_of_card_le ?_ (by rw [card_map]),fun _ m ↦ g.extendDomain_apply_not_subtype u m⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have z : g ⟨x,sa hx⟩ ∈ incl L :=
      hg ▸ mem_map.mpr ⟨_,(mem_subtype.mpr hx),rfl⟩
    rw [Equiv.coe_toEmbedding,act x (sa hx)]
    exact mem_subtype.mp z
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  rw [Equiv.coe_toEmbedding,act x hx]
  exact (g ⟨x,hx⟩).property

theorem initial {n : ℕ} (A : Edge n) (small : #A < n) :
    ∃ f : Equiv.Perm (Fin n), ∀ i ∈ A.map f.toEmbedding, ∀ j ≤ i, j ∈ A.map f.toEmbedding := by
  let t : Fin n := ⟨#A,small⟩
  obtain ⟨f,hf⟩ := align (show #A = #(Iio t) by rw [Fin.card_Iio])
  exact ⟨f,by rw [hf]; exact fun _ hi _ h ↦ mem_Iio.mpr (lt_of_le_of_lt h (mem_Iio.mp hi))⟩

theorem qualified {n : ℕ} (A : Family n) (f : Equiv.Perm (Fin n)) (I : Edge n) :
    wins (OnlineSharing.permute f A) I ↔ wins A (I.map f.toEmbedding) := by
  have cancel (J : Edge n) : (J.map f.symm.toEmbedding).map f.toEmbedding = J := by
    ext
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨g,m,s⟩
    obtain ⟨b,bm,rfl⟩ := mem_image.mp m
    exact ⟨b,bm,by simpa only [cancel] using (map_subset_map (f:=f.toEmbedding)).mpr s⟩
  rintro ⟨b,bm,s⟩
  refine ⟨b.map f.symm.toEmbedding,mem_image.mpr ⟨b,bm,rfl⟩,?_⟩
  apply (map_subset_map (f:=f.toEmbedding)).mp
  rwa [cancel]

end
end StarPrefix
