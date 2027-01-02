import Sharing.Three.Terminal

/-! # Split the change in half precisely when both neighbors belong to the old triple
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
theorem twins (two : (2:F) ≠ 0) (y : Plane F) (m : (g \ I).Nonempty)
    (ne : i ≠ j) (off : v ∈ I → i ∉ I ∧ j ∉ I) (d : F)
    (cost : d = if i ∈ g ∧ j ∈ g then 2 else 1) :
    ∃ u : Fin n → Plane F, (∀ k ∈ I, u k = 0) ∧ (∑ k ∈ g, u k = y) ∧
      (v ∈ I → d • u i = y ∧ d • u j = y) := by
  by_cases a : v ∈ I
  case neg =>
    obtain ⟨u,b,c,_⟩ := one_change m y
    exact ⟨u,b,c,fun l ↦ (a l).elim⟩
  obtain ⟨l,r⟩ := off a
  have dn : d ≠ 0 := by rw [cost]; split <;> first | exact two | exact one_ne_zero
  let z := d⁻¹ • y
  let t := if i ∈ g ∨ j ∈ g then (0 : Plane F) else y
  obtain ⟨u',b',c',e⟩ := one_change m y
  let u := if i ∈ g ∨ j ∈ g then (0 : Fin n → Plane F) else u'
  have b (k) (p : k ∈ I) : u k = 0 := by unfold u; split <;> first | rfl | exact b' k p
  have c : ∑ k ∈ g, u k = t := by unfold u t; split <;> simp [c']
  have fix (k) (p : k = i ∨ k = j) : u k = 0 := by
    unfold u
    split
    · rfl
    · next h =>
      apply e
      intro hk
      apply h
      rcases p with rfl|rfl <;> simp [hk]
  refine ⟨fun k ↦ u k + ((if k = i then z else 0) + (if k = j then z else 0)),?_,?_,?_⟩
  · intro k hk
    simp [b k hk,ne_of_mem_of_not_mem hk l,ne_of_mem_of_not_mem hk r]
  · rw [sum_add_distrib,sum_add_distrib,c]
    simp only [sum_ite_eq',t]
    by_cases x : i ∈ g <;> by_cases w : j ∈ g
    · simp [x,w]
      unfold z
      rw [←two_smul F,show d = 2 by simp [cost,x,w]]
      exact smul_inv_smul₀ two _
    · simp [x,w,z,cost]
    · simp [x,w,z,cost]
    simp [x,w]
  intro _
  simp [fix i (Or.inl rfl),fix j (Or.inr rfl),ne,ne.symm,z,smul_inv_smul₀ dn]

end
end Three
