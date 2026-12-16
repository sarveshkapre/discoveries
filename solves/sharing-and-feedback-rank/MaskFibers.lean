import OrientationRectangles

namespace OrientationRectangles
open Finset
variable {I : Type*}

theorem mask_eq_iff (D : Diagram I) (o p : I → Bool) :
    mask D o = mask D p ↔ ∀ i, Reached D o i → o i = p i := by
  constructor
  · intro eq i hi
    have h : (i,o i) ∈ mask D o := ⟨hi,rfl⟩
    rw [eq] at h
    exact h.2.symm
  · exact mask_congr D

noncomputable def choicesOutside (D : Diagram I) (o : I → Bool) :
    {p // mask D p = mask D o} ≃ ({i // ¬ Reached D o i} → Bool) := by
  classical
  let fill (f : {i // ¬ Reached D o i} → Bool) (i : I) : Bool :=
    if h : Reached D o i then o i else f ⟨i,h⟩
  have good (f) : mask D (fill f) = mask D o :=
    (mask_congr D (o:=o) (p:=fill f) (fun j hj => by simp [fill,hj])).symm
  refine ⟨fun p i => p.val i.val,fun f => ⟨fill f,good f⟩,?_,?_⟩
  · intro p
    apply Subtype.ext
    funext i
    by_cases hi : Reached D o i
    · simpa [fill,hi] using (mask_eq_iff D o p.val).1 p.property.symm i hi
    · simp [fill,hi]
  · intro f
    funext i
    simp [fill,i.property]

def short (D : Diagram I) (m : Masks D) : Prop :=
  ∃ i, ∀ b : Bool, (i,b) ∉ m.val

theorem short_iff (D : Diagram I) (o : I → Bool) :
    short D ⟨mask D o,o,rfl⟩ ↔ ∃ i, ¬ Reached D o i := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,fun hi => h (o i) ⟨hi,rfl⟩⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,fun _ hm => hi hm.1⟩

theorem flat_and_short (D : Diagram I) (raw : Set (I × Bool)) :
    accepts D raw ↔ (∃ i, ∀ b, (i,b) ∈ raw) ∧
      ∀ m : Masks D, short D m → ∃ z ∈ m.val, z ∈ raw := by
  classical
  constructor
  · intro yes
    constructor
    · by_contra! none
      choose o ho using none
      have dis : Disjoint (mask D o) raw := by
        apply Set.disjoint_left.mpr
        rintro ⟨i,b⟩ ⟨_,eq⟩ hy
        exact ho i (eq.symm ▸ hy)
      exact ((false_iff_cut D raw).2 ⟨o,dis⟩) yes
    · intro m _
      obtain ⟨o,ho⟩ := m.property
      by_contra! bad
      exact ((false_iff_cut D raw).2 ⟨o,by rw [ho]; exact Set.disjoint_left.mpr bad⟩) yes
  · rintro ⟨⟨i,ri⟩,cuts⟩
    by_contra no
    obtain ⟨o,dis⟩ := (false_iff_cut D raw).1 no
    by_cases hi : Reached D o i
    · exact Set.disjoint_left.mp dis ⟨hi,rfl⟩ (ri (o i))
    · obtain ⟨z,hz,r⟩ := cuts ⟨mask D o,o,rfl⟩ ((short_iff D o).2 ⟨i,hi⟩)
      exact Set.disjoint_left.mp dis hz r

noncomputable def maskCount {k : Nat} (D : Diagram (Fin k)) : Nat := Nat.card (Masks D)

noncomputable def multiplicity {k : Nat} (D : Diagram (Fin k)) (m : Masks D) : Nat :=
  Nat.card {o : Fin k → Bool // mask D o = m.val}

theorem fiber_exact {k : Nat} (D : Diagram (Fin k)) (o : Fin k → Bool) :
    multiplicity D ⟨mask D o,o,rfl⟩ = 2^Nat.card {i // ¬ Reached D o i} := by
  classical
  unfold multiplicity
  rw [Nat.card_congr (choicesOutside D o)]
  simp

noncomputable instance masksFintype {k : Nat} (D : Diagram (Fin k)) : Fintype (Masks D) :=
  Fintype.ofFinite _

theorem fiber_sum {k : Nat} (D : Diagram (Fin k)) :
    ∑ m : Masks D, multiplicity D m = 2^k := by
  classical
  let proj := Set.rangeFactorization (mask D)
  have eq (m : Masks D) : multiplicity D m = Fintype.card {o // proj o = m} := by
    let e : {o // mask D o = m.val} ≃ {o // proj o = m} :=
      Equiv.subtypeEquivRight (fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
    exact (Nat.card_congr e).trans Nat.card_eq_fintype_card
  simp_rw [eq]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv proj)]
  simp

theorem fiber_positive {k : Nat} (D : Diagram (Fin k)) (m : Masks D) :
    1 ≤ multiplicity D m := by
  rcases m with ⟨_,o,rfl⟩
  rw [fiber_exact]
  exact Nat.one_le_pow _ _ (by decide)

theorem fiber_short {k : Nat} (D : Diagram (Fin k)) (m : Masks D) (hm : short D m) :
    2 ≤ multiplicity D m := by
  classical
  rcases m with ⟨_,o,rfl⟩
  obtain ⟨i,hi⟩ := (short_iff D o).1 hm
  have : Nonempty {j // ¬ Reached D o j} := ⟨⟨i,hi⟩⟩
  have pos : 0 < Nat.card {j // ¬ Reached D o j} := Nat.card_pos
  rw [fiber_exact]
  exact Nat.le_self_pow (by omega) 2

theorem defect_budget {k : Nat} (D : Diagram (Fin k)) :
    maskCount D + Nat.card {m : Masks D // short D m} ≤ 2^k := by
  classical
  rw [← fiber_sum D,maskCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  calc
    _ = ∑ m : Masks D, (1 + if short D m then 1 else 0) := by simp [Finset.sum_add_distrib,Fintype.card_subtype]
    _ ≤ _ := Finset.sum_le_sum (fun m _ => by
      by_cases hm : short D m
      · simpa [hm] using fiber_short D m hm
      · simpa [hm] using fiber_positive D m)

#print axioms choicesOutside
#print axioms flat_and_short
#print axioms fiber_exact
#print axioms defect_budget
end OrientationRectangles
