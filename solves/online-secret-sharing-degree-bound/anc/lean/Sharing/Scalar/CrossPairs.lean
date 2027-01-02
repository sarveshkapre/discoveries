import Sharing.Model.Families

/-! # The graph of hidden pairs

An ordinary group uses a clique. Two groups together use the cross pairs
of their earlier parts. Remove the diagonals and count an unordered pair
only once, even if both orientations occur.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {A B C D p I : Edge n} {i j k : Fin n}

def cross (A B : Edge n) : Family n :=
  univ.filter fun p ↦ ∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ p = {i,j}

@[simp] theorem crossing : p ∈ cross A B ↔ ∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ p = {i,j} := by
  simp [cross]

theorem member (x : i ∈ A) (y : j ∈ B) (ne : i ≠ j) : {i,j} ∈ cross A B :=
  crossing.mpr ⟨_,x,_,y,ne,rfl⟩

theorem opposite (m : ({i,j} : Edge n) ∈ cross A B) :
    i ∈ A ∧ j ∈ B ∨ i ∈ B ∧ j ∈ A := by
  obtain ⟨u,hu,v,hv,ne,eq⟩ := crossing.mp m
  have x : u = i ∨ u = j := by
    simpa using (show u ∈ ({i,j} : Edge n) by rw [eq]; simp)
  have y : v = i ∨ v = j := by
    simpa using (show v ∈ ({i,j} : Edge n) by rw [eq]; simp)
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> first | contradiction | tauto

theorem remaining : cross (A \ I) (B \ I) = (cross A B).filter (fun p ↦ ∀ i ∈ p, i ∉ I) := by
  ext p
  rw [crossing,mem_filter,crossing]
  constructor
  · rintro ⟨i,hi,j,hj,ne,rfl⟩
    obtain ⟨x,a⟩ := mem_sdiff.mp hi
    obtain ⟨y,b⟩ := mem_sdiff.mp hj
    exact ⟨⟨_,x,_,y,ne,rfl⟩,by simp [a,b]⟩
  · rintro ⟨⟨i,hi,j,hj,ne,rfl⟩,h⟩
    exact ⟨i,mem_sdiff.mpr ⟨hi,h _ (by simp)⟩,j,mem_sdiff.mpr ⟨hj,h _ (by simp)⟩,ne,rfl⟩

theorem support (z : (cross A B).Nonempty) :
    (cross A B).biUnion id = A ∪ B := by
  ext i
  rw [mem_biUnion,mem_union]
  constructor
  · rintro ⟨p,m,h⟩
    obtain ⟨u,hu,v,hv,_,rfl⟩ := crossing.mp m
    rcases (show i = u ∨ i = v by simpa using h) with rfl|rfl
    · exact .inl hu
    · exact .inr hv
  · intro h
    obtain ⟨p,m⟩ := z
    obtain ⟨u,hu,v,hv,ne,rfl⟩ := crossing.mp m
    rcases h with a|b
    · by_cases eq : i = v
      · exact ⟨_,member hu hv ne, by simp [eq]⟩
      exact ⟨_,member a hv eq,by simp⟩
    · by_cases eq : u = i
      · exact ⟨_,member hu hv ne,by simp [eq]⟩
      exact ⟨_,member hu b eq,by simp⟩

theorem no_pair (x : A.Nonempty) (y : B.Nonempty) (z : ¬(cross A B).Nonempty) :
    #(A ∩ B) = 1 := by
  have same (i) (hi : i ∈ A) (j) (hj : j ∈ B) : i = j := by
    by_contra h
    exact z ⟨_,member hi hj h⟩
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  obtain rfl := same i hi j hj
  exact card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨hi,hj⟩,fun t ht ↦ same t (mem_inter.mp ht).1 i hj⟩⟩

/-- A nonempty clique that is also a disjoint grid is a single edge. -/
theorem only_edge (ne : (cross A A).Nonempty) (eq : cross A A = cross B C)
    (dis : Disjoint B C) : #A = 2 := by
  obtain ⟨p,hp⟩ := ne
  have m := hp
  rw [eq] at m
  obtain ⟨i,hi,j,hj,ij,rfl⟩ := crossing.mp m
  have both : i ∈ A ∧ j ∈ A := (opposite hp).elim id id
  have sub : A ⊆ ({i,j} : Edge n) := by
    intro k hk
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    have y := opposite (eq ▸ member hk both.1 h.1 : ({k,i} : Edge n) ∈ cross B C)
    have z := opposite (eq ▸ member hk both.2 h.2 : ({k,j} : Edge n) ∈ cross B C)
    have a := Finset.disjoint_left.mp dis hi
    have b := Finset.disjoint_right.mp dis hj
    exact Finset.disjoint_left.mp dis (z.resolve_right (fun e ↦ b e.2)).1
      (y.resolve_left (fun e ↦ a e.2)).1
  have same : A = {i,j} :=
    Subset.antisymm sub (insert_subset both.1 (singleton_subset_iff.mpr both.2))
  simp [same,ij]

end
end Extra
