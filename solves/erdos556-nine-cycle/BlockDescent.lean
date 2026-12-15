import Mathlib

/-! Descending through a binary template using path witnesses.
    The labels along a branch are supplied by the application. -/
namespace BlockDescent
variable {V C : Type*}

inductive Template (V C : Type*) where
  | leaf : C → Template V C
  | split : C → (V → Prop) → (V → Prop) → Template V C → Template V C → Template V C

def Good (edges : V → C → Prop) (cycles target : ℕ) :
    Template V C → (C → Prop) → Prop
  | .leaf c, banned =>
      (∀ i, ¬ banned i → i = c) ∧ ((∀ x i, edges x i → i = c) → target ≤ cycles)
  | .split c A B left right, banned =>
      (∀ x y, A x → B y → edges x c → edges y c → target ≤ cycles) ∧
      Good (fun v i => A v ∧ edges v i) cycles target left (fun i => banned i ∨ i = c) ∧
      Good (fun v i => B v ∧ edges v i) cycles target right (fun i => banned i ∨ i = c)

theorem descend (tree : Template V C) {cycles target : ℕ}
    {edges : V → C → Prop} {banned : C → Prop}
    (g : Good edges cycles target tree banned)
    (ok : ∀ v i, edges v i → ¬ banned i)
    : target ≤ cycles := by
  induction tree generalizing edges banned with
  | leaf c =>
    rw [Good] at g
    exact g.2 (fun v i e => g.1 i (ok v i e))
  | split c A B left right l r =>
    rw [Good] at g
    by_cases h : ∃ v, A v ∧ edges v c
    · obtain ⟨x,hx,e⟩ := h
      by_cases k : ∃ v, B v ∧ edges v c
      · obtain ⟨y,hy,f⟩ := k
        exact g.1 x y hx hy e f
      apply r g.2.2
      rintro v i ⟨hv,f⟩ (b|rfl)
      · exact ok v i f b
      · exact k ⟨v,hv,f⟩
    · apply l g.2.1
      rintro v i ⟨hv,f⟩ (b|rfl)
      · exact ok v i f b
      · exact h ⟨v,hv,f⟩

theorem root (tree : Template V C) {n r : ℕ} {E : V → C → Prop}
    (g : Good E n r tree (fun _ => False)) : r ≤ n :=
  descend tree g (by simp)

#print axioms descend
#print axioms root
end BlockDescent
