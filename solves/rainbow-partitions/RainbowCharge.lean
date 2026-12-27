import Mathlib.Data.Set.BooleanAlgebra

/-!
The residual of two representatives is recorded modulo complementation.
The colour of the residual chooses the first representative, even when
the original (disjoint) pair came without an order.
-/
namespace RainbowCharge
open Set
variable {α β : Type} {f : Set α → β} {R : Set (Set α)}

structure Rules (f : Set α → β) (R : Set (Set α)) : Prop where
  mirror : ∀ X, f Xᶜ = f X
  triple : ∀ X Y, X.Nonempty → Y.Nonempty → Disjoint X Y → X ∪ Y ≠ univ →
    f X = f Y ∨ f (X ∪ Y) = f X ∨ f (X ∪ Y) = f Y
  proper : ∀ X ∈ R, X.Nonempty ∧ X ≠ univ
  distinct : InjOn f R
  minimal : ∀ X ∈ R, ∀ A : Set α, A.Nonempty → A ⊂ X → f A ≠ f X

structure Charge (f : Set α → β) (R : Set (Set α)) (A B C : Set α) : Prop where
  left : A ∈ R
  right : B ∈ R
  separated : Disjoint A C
  first : f C = f A
  second : f (A ∪ C) = f B

theorem nested (r : Rules f R) {A B} (a : A ∈ R) (b : B ∈ R) (ab : A ⊂ B) :
    Charge f R A B (B \ A) := by
  have e : A ∪ (B \ A) = B := union_sdiff_cancel ab.1
  have ne : (B \ A).Nonempty := Set.sdiff_nonempty.mpr ab.2
  have dj : Disjoint A (B \ A) := by
    exact Set.disjoint_left.mpr (fun _ i j => j.2 i)
  have sm : B \ A ⊂ B := by
    refine ⟨fun _ t => t.1, ?_⟩
    obtain ⟨x, hx⟩ := (r.proper A a).1
    exact fun h => (h (ab.1 hx)).2 hx
  refine ⟨a,b,dj,?_,congrArg f e⟩
  have t := r.triple _ _ (r.proper A a).1 ne dj (by rw [e]; exact (r.proper B b).2)
  rw [e] at t
  rcases t with h|h|h
  · exact h.symm
  · exact (r.minimal B b A (r.proper A a).1 ab h.symm).elim
  · exact (r.minimal B b _ ne sm h.symm).elim

lemma swapped {A B : Set α} (h : Disjoint A B) :
    A ∪ (A ∪ B)ᶜ = Bᶜ := by
  ext x
  simp only [mem_union, mem_compl_iff]
  by_cases hx : x ∈ A
  · have hh := Set.disjoint_left.mp h hx
    simp [hx,hh]
  · simp [hx]

theorem apart (r : Rules f R) {A B} (a : A ∈ R) (b : B ∈ R)
    (ab : A ≠ B) (dj : Disjoint A B) :
    Charge f R A B (A ∪ B)ᶜ ∨ Charge f R B A (A ∪ B)ᶜ := by
  have proper : A ∪ B ≠ univ := by
    intro e
    have l := swapped dj
    rw [e, compl_univ, Set.union_empty] at l
    exact ab (r.distinct a b ((congrArg f l).trans (r.mirror B)))
  have t := r.triple A B (r.proper A a).1 (r.proper B b).1 dj proper
  rcases t with h|h|h
  · exact (ab (r.distinct a b h)).elim
  · left
    refine ⟨a,b,Set.disjoint_left.mpr (fun _ i j => j (Or.inl i)),
      (r.mirror _).trans h, ?_⟩
    rw [swapped dj,r.mirror]
  · right
    refine ⟨b,a,Set.disjoint_left.mpr (fun _ i j => j (Or.inr i)),
      (r.mirror _).trans h, ?_⟩
    rw [union_comm A B,swapped dj.symm,r.mirror]

theorem unique (r : Rules f R) {A B C A' B' C'}
    (p : Charge f R A B C) (q : Charge f R A' B' C')
    (same : C = C' ∨ C = C'ᶜ) : A = A' ∧ B = B' ∧ C = C' := by
  have fc : f C = f C' := by
    rcases same with h|h
    · rw [h]
    · rw [h,r.mirror]
  have first : A = A' :=
    r.distinct p.left q.left (p.first.symm.trans (fc.trans q.first))
  subst A'
  have third : C = C' := by
    rcases same with h|h
    · exact h
    obtain ⟨x,hx⟩ := (r.proper A p.left).1
    have v : x ∈ C := by rw [h]; exact Set.disjoint_left.mp q.separated hx
    exact (Set.disjoint_left.mp p.separated hx v).elim
  subst C'
  exact ⟨rfl,r.distinct p.right q.right (p.second.symm.trans q.second),rfl⟩

#print axioms nested
#print axioms apart
#print axioms unique
end RainbowCharge
