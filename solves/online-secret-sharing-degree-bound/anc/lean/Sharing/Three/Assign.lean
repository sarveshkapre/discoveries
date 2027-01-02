import Sharing.Three.ShortRows

/-! # Paying any shortfall at a freely adjustable incidence
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def nominal (s : F) (I : Edge n) (i : Fin n) := if i ∈ I then 0 else s

def Payment (T : Family n) (I : Edge n) (s : F) (r : Fin n → F) :=
  (∀ i ∈ I, r i = 0) ∧ (∀ i, ¬ Free T i → r i = nominal s I i)

theorem payout (h : Shape T) (r : Serial T) (no : ¬wins T I) (s : F)
    (he : e ∈ T) (ne : ¬FirstTriple T e) :
    ∃ f, Payment T I s f ∧ ∑ i ∈ e, f i = s := by
  have m := sdiff_nonempty.mpr (show ¬e ⊆ I from fun y ↦ no ⟨_,he,y⟩)
  by_cases c : ∃ i ∈ e \ I, Free T i
  · obtain ⟨i,b,k⟩ := c
    obtain ⟨hi,off⟩ := mem_sdiff.mp b
    let d := s - ∑ j ∈ e, nominal s I j
    refine ⟨fun j ↦ nominal s I j + (if j = i then d else 0),⟨?_,?_⟩,?_⟩
    · intro j hj
      simp [nominal,hj,ne_of_mem_of_not_mem hj off]
    · intro j a
      simp [show j ≠ i from fun eq ↦ a (eq.symm ▸ k)]
    simp [sum_add_distrib,hi,d]
  obtain ⟨i,b⟩ := m
  refine ⟨nominal s I,⟨fun j hj ↦ if_pos hj,fun _ _ ↦ rfl⟩,?_⟩
  obtain ⟨hi,off⟩ := mem_sdiff.mp b
  rw [sum_eq_single_of_mem i hi]
  · exact if_neg off
  intro j hj d
  apply if_pos
  by_contra k
  exact d (few r h he ne hj hi (fun q ↦ c ⟨_,mem_sdiff.mpr ⟨hj,k⟩,q⟩)
    (fun q ↦ c ⟨_,b,q⟩))

theorem distribute (h : Shape T) (s : F) (t : Edge n → Fin n → F)
    (fix : ∀ e, Payment T I s (t e)) :
    ∃ a b : Fin n → F, (∀ i ∈ I, a i = 0 ∧ b i = 0) ∧
      ∀ e, Single T e → ∀ i ∈ e, rate T e i (a i) (b i) = t e i := by
  let R (i : Fin n) (e : Edge n) := Single T e ∧ i ∈ e
  have one (v : Prop) : ∃ y : Fin n → F, (∀ i ∈ I, y i = 0) ∧
      ∀ i e, R i e ∧ (solo T e i ↔ v) → y i = t e i := by
    apply choose_value I _ (fun i e ↦ t e i)
    · rintro i e f ⟨⟨a,l⟩,p⟩ ⟨⟨b,w⟩,q⟩
      by_cases k : Free T i
      · have z : e = f := by
          rcases k with k|k
          · apply tracks h a.1 b.1 (i:=i)
            · rwa [area,Ordinary,if_pos a.2]
            · rwa [area,Ordinary,if_pos b.2]
            simpa only [solo,k,and_true] using p.trans q.symm
          exact k e a.1 f b.1 l w
        rw [z]
      rw [(fix e).2 _ k,(fix f).2 _ k]
    exact fun i m e _ ↦ (fix e).1 _ m
  obtain ⟨a,aa,ab⟩ := one False
  obtain ⟨b,ba,bb⟩ := one True
  refine ⟨a,b,fun _ m ↦ ⟨aa _ m,ba _ m⟩,fun e he i hi ↦ ?_⟩
  unfold rate
  split
  · next r => exact bb i e ⟨⟨he,hi⟩,iff_true_intro r⟩
  · next r => exact ab i e ⟨⟨he,hi⟩,iff_false_intro r⟩

end
end Three
