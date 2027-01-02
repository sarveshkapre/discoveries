import Sharing.Three.Roles

/-! # A first and a second incidence give unambiguous addresses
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
theorem choose_value {R : Type} [Zero R] (I : Edge n)
    (use : Fin n → Edge n → Prop) (value : Fin n → Edge n → R)
    (agree : ∀ i, ∀ e f, use i e → use i f → value i e = value i f)
    (fixed : ∀ i ∈ I, ∀ e, use i e → value i e = 0) :
    ∃ x : Fin n → R, (∀ i ∈ I, x i = 0) ∧ ∀ i e, use i e → x i = value i e := by
  let x (i : Fin n) := if h : ∃ e, use i e then value i h.choose else 0
  refine ⟨x,fun i m ↦ ?_,fun i e h ↦ ?_⟩
  · unfold x
    split
    · next b => exact fixed _ m _ b.choose_spec
    rfl
  have b : ∃ e, use i e := ⟨_,h⟩
  unfold x
  rw [dif_pos b]
  exact agree _ _ _ b.choose_spec h

theorem tracks (h : Shape T) (he : e ∈ T) (hf : f ∈ T)
    (a : i ∈ area T e) (b : i ∈ area T f) (eq : old T i e ↔ old T i f) : e = f := by
  have l := area_sub a
  have r := area_sub b
  by_contra ne
  have z : last e ≠ last f := by
    intro t
    have s := double h.1 he hf ne t
    rw [area,if_neg (fun k ↦ k s)] at a
    exact unequal_time h he hf ne a r t
  rcases lt_or_gt_of_ne z with t|t
  · exact no_old h.1 he hf ne l r t.le (eq.mpr ⟨_,he,l,t⟩)
  exact no_old h.1 hf he (Ne.symm ne) r l t.le (eq.mp ⟨_,hf,r,t⟩)

def InRow (T : Family n) (I : Edge n) (i : Fin n) (e : Edge n) :=
  Active T I e ∧ i ∈ area T e

theorem separate (h : Shape T) (t : Edge n → Fin n → F)
    (fixed : ∀ e, ∀ i ∈ I, t e i = 0) :
    ∃ a b : Fin n → F, (∀ i ∈ I, a i = 0 ∧ b i = 0) ∧
      ∀ i e, InRow T I i e → (if old T i e then b i else a i) = t e i := by
  have u (v : Prop) : ∃ x : Fin n → F, (∀ i ∈ I, x i = 0) ∧
      ∀ i e, InRow T I i e ∧ (old T i e ↔ v) → x i = t e i := by
    apply choose_value I _ (fun i e ↦ t e i)
    · rintro i e f ⟨⟨a,l⟩,p⟩ ⟨⟨b,r⟩,q⟩
      rw [tracks h a.1 b.1 l r (p.trans q.symm)]
    exact fun i m e _ ↦ fixed e i m
  obtain ⟨a,aa,ab⟩ := u False
  obtain ⟨b,ba,bb⟩ := u True
  refine ⟨a,b,fun i m ↦ ⟨aa i m,ba i m⟩,fun i e he ↦ ?_⟩
  split
  · next r => exact bb i e ⟨he,iff_true_intro r⟩
  · next r => exact ab i e ⟨he,iff_false_intro r⟩

end
end Three
