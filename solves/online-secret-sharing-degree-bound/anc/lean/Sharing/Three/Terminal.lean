import Sharing.Three.Planes

/-! # At the exceptional last step both sides are singletons
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem short_pair (h : Shape T) (g3 : FirstTriple T g) (s : Sink T v) (m : e ∈ back T v) :
    ∃ i, prev e = {i} := by
  have d : g ≠ e := fun q ↦ g3.1.solo (by rwa [q,advancing m])
  have k := (in_back.mp m).1
  have c := (at_pair h g3.1.1 k d).resolve_left (by rw [g3.2]; decide)
  exact card_eq_one.mp (by rw [prev,card_erase_of_mem (h.1.mem k),c])

theorem short_groups (h : Shape T) (w : Weak T) :
    ∃ v g i j, Sink T v ∧ FirstTriple T g ∧ left T v = {i} ∧ right T v = {j} ∧ i ≠ j := by
  have u : ¬ Initial T ((Finset.univ : Edge n).max' univ_nonempty) := by
    let v : Fin n := (univ : Edge n).max' univ_nonempty
    have eq : past T v = T := by
      ext e
      rw [in_past]
      exact and_iff_left (le_max' _ _ (mem_univ _))
    change ¬Initial T v
    rw [Initial,eq,h.2.1]
    decide
  have s := last_double h w.1 u
  obtain ⟨g,t⟩ := w.2
  obtain ⟨l,r,_⟩ := two le_rfl s
  obtain ⟨i,hi⟩ := short_pair h t s l
  obtain ⟨j,hj⟩ := short_pair h t s r
  have k := opposite_sides h s
  rw [left,right,if_pos s,hi,hj] at k
  exact ⟨_,g,i,j,s,t,hi,by rwa [right,if_pos s],by simpa using k⟩

theorem twice_iff (g3 : FirstTriple T g) (w : Weak T) (s : Sink T v)
    (l : left T v = {i}) (r : right T v = {j}) :
    Twice T v ↔ i ∈ g ∧ j ∈ g := by
  constructor
  · rintro ⟨_,_,e,a,x,y⟩
    rw [g3.1.unique a.1]
    exact ⟨x (by simp [l]),y (by simp [r])⟩
  exact fun z ↦ ⟨w,s,_,g3,by simp [l,z.1],by simp [r,z.2]⟩

omit [NeZero n] in
theorem one_change {G : Edge n} (z : (G \ I).Nonempty) (y : Plane F) :
    ∃ u : Fin n → Plane F, (∀ i ∈ I, u i = 0) ∧
      (∑ i ∈ G, u i = y) ∧ (∀ i ∉ G, u i = 0) := by
  obtain ⟨k,hk⟩ := z
  obtain ⟨m,b⟩ := mem_sdiff.mp hk
  refine ⟨fun i ↦ if i = k then y else 0,fun i h ↦ if_neg (ne_of_mem_of_not_mem h b),
    by simp [m],fun i h ↦ if_neg (ne_of_mem_of_not_mem m h).symm⟩

end
end Three
