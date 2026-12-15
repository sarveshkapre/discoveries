import MaskFibers

namespace OrientationRectangles

open Finset

/-- The number of universal masks bounds any lower bound that holds on a restriction. -/
theorem maskCount_ge_rank {k b : Nat} (D : Diagram (Fin k)) {X Y : Type*}
    (rows : X → Set (Fin k × Bool)) (cols : Y → Set (Fin k × Bool))
    (lower : ∀ n, ZeroCover (fun x y => universal D (rows x) (cols y)) (Fin n) → b ≤ n) :
    b ≤ maskCount D := by
  classical
  let e := Fintype.equivFin (Masks D)
  obtain ⟨L,R,H⟩ := restriction_cover D rows cols
  rw [maskCount,Nat.card_eq_fintype_card]
  apply lower
  refine ⟨fun j => L (e.symm j),fun j => R (e.symm j),?_⟩
  intro u v
  rw [H]
  exact ⟨fun ⟨m,hm⟩ => ⟨e m,by simpa using hm⟩,fun ⟨n,hn⟩ => ⟨e.symm n,hn⟩⟩

theorem multiplicity_excess {k : Nat} (D : Diagram (Fin k)) (m : Masks D) :
    multiplicity D m + maskCount D ≤ 2^k+1 := by
  classical
  have term (a : Masks D) : multiplicity D a = 1 + (multiplicity D a - 1) := by
    have := fiber_positive D a
    omega
  have all : (∑ a : Masks D, (1 + (multiplicity D a - 1))) = 2^k :=
    (Finset.sum_congr rfl (fun a _ => (term a).symm)).trans (fiber_sum D)
  have le : multiplicity D m - 1 ≤ ∑ a : Masks D, (multiplicity D a - 1) :=
    Finset.single_le_sum (f := fun a => multiplicity D a - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  have total : Fintype.card (Masks D) + (∑ a : Masks D, (multiplicity D a - 1)) = 2^k := by
    simpa [Finset.sum_add_distrib] using all
  have pos := fiber_positive D m
  change multiplicity D m + Nat.card (Masks D) ≤ _
  rw [Nat.card_eq_fintype_card]
  omega

/-- The second possibility is a k-gate acyclic circuit. Gate g forms its raw
intersection, then every other gate can read g on one arm; all their outputs
are united. The first possibility uses k independent intersections. -/
theorem near_full_form {k : Nat} (D : Diagram (Fin k)) (near : 2^k ≤ maskCount D + 1) :
    (∀ raw, accepts D raw ↔ ∃ i, ∀ b, (i,b) ∈ raw) ∨
    ∃ (g : Fin k) (o : Fin k → Bool), ∀ raw, accepts D raw ↔
      ∃ i, i ≠ g ∧ (i,o i) ∈ raw ∧ ((i,!(o i)) ∈ raw ∨ ∀ b, (g,b) ∈ raw) := by
  classical
  by_cases there : ∃ m : Masks D, short D m
  · right
    obtain ⟨⟨_,o,rfl⟩,hs⟩ := there
    let ref : Masks D := ⟨mask D o,o,rfl⟩
    have d := defect_budget D
    have small : Nat.card {m : Masks D // short D m} ≤ 1 := by omega
    have : Subsingleton {m : Masks D // short D m} :=
      Finite.card_le_one_iff_subsingleton.1 small
    have unique (m : Masks D) (h : short D m) : m = ref :=
      congrArg Subtype.val (Subsingleton.elim (⟨m,h⟩ : {a : Masks D // short D a}) ⟨ref,hs⟩)
    obtain ⟨g,absent⟩ := (short_iff D o).1 hs
    have power := multiplicity_excess D ref
    change multiplicity D ⟨mask D o,o,rfl⟩ + maskCount D ≤ _ at power
    rw [fiber_exact] at power
    have only : Nat.card {i // ¬ Reached D o i} ≤ 1 := by
      by_contra! h
      have bound : (2:Nat)^2 ≤ 2^Nat.card {i // ¬ Reached D o i} :=
        Nat.pow_le_pow_right (by decide) h
      change 4 ≤ 2^Nat.card {i // ¬ Reached D o i} at bound
      omega
    have : Subsingleton {i // ¬ Reached D o i} :=
      Finite.card_le_one_iff_subsingleton.1 only
    have reach {i} (dif : i ≠ g) : Reached D o i := by
      by_contra hi
      exact dif (congrArg Subtype.val (Subsingleton.elim (⟨i,hi⟩ : {j // ¬ Reached D o j}) ⟨g,absent⟩))
    refine ⟨g,o,fun raw => ?_⟩
    rw [flat_and_short]
    constructor
    · rintro ⟨⟨j,hj⟩,cuts⟩
      by_cases eq : j=g
      · obtain ⟨⟨i,b⟩,⟨hi,hb⟩,hr⟩ := cuts ref hs
        exact ⟨i,fun ig => absent (ig ▸ hi),hb.symm ▸ hr,Or.inr (eq ▸ hj)⟩
      · exact ⟨j,eq,hj _,Or.inl (hj _)⟩
    · rintro ⟨i,ig,hi,other⟩
      refine ⟨?_,?_⟩
      · rcases other with hi' | hg
        · exact ⟨i,fun b => by cases hoi : o i <;> cases b <;> simp_all⟩
        · exact ⟨g,hg⟩
      · intro m hm
        rw [unique m hm]
        exact ⟨(i,o i),⟨reach ig,rfl⟩,hi⟩
  · left
    intro raw
    rw [flat_and_short]
    exact ⟨And.left,fun h => ⟨h,fun m hm => (there ⟨m,hm⟩).elim⟩⟩

theorem near_full_of_rank {k : Nat} (D : Diagram (Fin k)) {X Y : Type*}
    (rows : X → Set (Fin k × Bool)) (cols : Y → Set (Fin k × Bool))
    (lower : ∀ n, ZeroCover (fun x y => universal D (rows x) (cols y)) (Fin n) →
      2^k-1 ≤ n) :
    (∀ raw, accepts D raw ↔ ∃ i, ∀ b, (i,b) ∈ raw) ∨
    ∃ (g : Fin k) (o : Fin k → Bool), ∀ raw, accepts D raw ↔
      ∃ i, i ≠ g ∧ (i,o i) ∈ raw ∧ ((i,!(o i)) ∈ raw ∨ ∀ b, (g,b) ∈ raw) := by
  apply near_full_form
  have bound := maskCount_ge_rank D rows cols lower
  omega

#print axioms near_full_form
#print axioms near_full_of_rank
end OrientationRectangles
