import Sharing.Three.Assign

/-! # When all three completions are single
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def Closed (I : Edge n) (b : Edge n → F) := ∀ p, ∀ i ∈ p, i ∈ I → b p = 0

structure ScalarPlan (T : Family n) (I : Edge n) (s : F)
    (a b : Fin n → F) (q : Edge n → F) : Prop where
  fixed : ∀ i ∈ I, a i = 0 ∧ b i = 0
  hidden : Closed I q
  single : ∀ e, Single T e → (∑ i ∈ e, rate T e i (a i) (b i)) + ∑ p ∈ inner T e, q p = s
  joint : ∀ v ∈ I, Sink T v → ∑ p ∈ outside T v, fee T v p a q = s

theorem interior_payment (no : ¬wins T I) (u : FirstTriple T e) (s : F) :
    ∃ q : Edge n → F, Closed I q ∧
    (∑ i ∈ e, nominal s I i) + ∑ p ∈ inner T e, q p = s := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬e ⊆ I from fun b ↦ no ⟨_,u.1.1,b⟩)
  obtain ⟨a,c⟩ := mem_sdiff.mp hi
  by_cases b : ∃ j ∈ e, j ∉ I ∧ i ≠ j
  · obtain ⟨j,d,f,ne⟩ := b
    let r := s - ∑ i ∈ e, nominal s I i
    refine ⟨fun p ↦ if p = {i,j} then r else 0,?_,?_⟩
    · intro p k l m
      apply if_neg
      rintro rfl
      rcases (show k = i ∨ k = j by simpa using l) with rfl|rfl <;> contradiction
    have mem : ({i,j} : Edge n) ∈ inner T e := by
      rw [inner,if_pos u]
      exact Extra.member a d ne
    simp only [sum_ite_eq',if_pos mem,r,add_sub_cancel]
  refine ⟨0,fun _ _ _ _ ↦ rfl,?_⟩
  simp only [Pi.zero_apply,sum_const_zero,add_zero]
  rw [sum_eq_single_of_mem i a,nominal,if_neg c]
  intro j m l
  exact if_pos (by_contradiction fun f ↦ b ⟨j,m,f,l.symm⟩)

theorem pay_clique (no : ¬wins T I) (s : F) :
    ∃ q : Edge n → F, Closed I q ∧ ∀ e, FirstTriple T e →
      (∑ i ∈ e, nominal s I i) + ∑ p ∈ inner T e, q p = s := by
  by_cases z : ∃ e, FirstTriple T e
  · obtain ⟨e,u⟩ := z
    obtain ⟨q,a,b⟩ := interior_payment no u s
    exact ⟨q,a,fun f v ↦ by rwa [v.1.unique u.1]⟩
  exact ⟨0,fun _ _ _ _ ↦ rfl,fun e u ↦ (z ⟨e,u⟩).elim⟩

theorem serial_solution (h : Shape T) (r : Serial T) (no : ¬wins T I) (s : F) :
    ∃ a b q, ScalarPlan T I s a b q := by
  obtain ⟨q,c,paid⟩ := pay_clique no s
  have find (e : Edge n) : ∃ f, Payment T I s f ∧ (e ∈ T →
      (∑ i ∈ e, f i) + ∑ p ∈ inner T e, q p = s) := by
    by_cases u : FirstTriple T e
    · exact ⟨nominal s I,⟨fun _ m ↦ if_pos m,fun _ _ ↦ rfl⟩,fun _ ↦ paid _ u⟩
    by_cases d : e ∈ T
    · obtain ⟨f,a,b⟩ := payout h r no s d u
      exact ⟨f,a,fun _ ↦ by simp [inner,u,b]⟩
    exact ⟨nominal s I,⟨fun _ m ↦ if_pos m,fun _ _ ↦ rfl⟩,fun e ↦ (d e).elim⟩
  choose t fixed data using find
  obtain ⟨a,b,u,ok⟩ := distribute h s t fixed
  refine ⟨a,b,q,u,c,?_,fun v _ m ↦ (r v m).elim⟩
  intro e m
  rw [sum_congr rfl (ok e m)]
  exact data e m.1

end
end Three
