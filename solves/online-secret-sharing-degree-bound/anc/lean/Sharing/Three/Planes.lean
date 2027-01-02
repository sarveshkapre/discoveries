import Sharing.Three.Choose

/-! # The affine splitting lemma also handles the two extra coordinates
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

def PlanePlan (T : Family n) (I : Edge n) (z : Fin n → F) (y : Plane F)
    (u : Fin n → Plane F) (r : Fin n → F) :=
  (∀ i ∈ I, u i = 0 ∧ r i = 0) ∧
  ∀ e, Active T I e → ∑ i ∈ area T e, vector z T e i (u i) (r i) = y

theorem regular {z : Fin n → F} (h : Shape T) (inj : Function.Injective z)
    (no : ¬wins T I) (y : Plane F) (w : ¬ Weak T) : ∃ u r, PlanePlan T I z y u r := by
  have split (e : Edge n) : ∃ t : Fin n → F, (∀ i ∈ I, t i = 0) ∧ (Active T I e →
      (∑ i ∈ area T e, t i) = y.2 ∧
      (∑ i ∈ area T e, z i * t i) = (∑ i ∈ area T e, Slope.offset z I y.1 y.2 i) - y.1) := by
    by_cases a : Active T I e
    · obtain ⟨i,hi⟩ := absent no a
      obtain ⟨m,b⟩ := mem_sdiff.mp hi
      obtain ⟨t,p,s⟩ := Slope.balance inj m b y.1 y.2
      exact ⟨t,p,fun _ ↦ s⟩
    exact ⟨0,fun _ _ ↦ rfl,fun b ↦ (a b).elim⟩
  choose t fixed rows using split
  obtain ⟨a,b,c,d⟩ := separate h t fixed
  let u (i : Fin n) : Plane F := (Slope.offset z I y.1 y.2 i - z i * a i,a i)
  refine ⟨u,b-a,?_,fun e he ↦ ?_⟩
  · intro i m
    simp [u,Slope.offset,m,(c _ m).1,(c _ m).2]
  have l : ∀ i ∈ area T e, vector z T e i (u i) ((b-a) i) =
      (Slope.offset z I y.1 y.2 i - z i * t e i,t e i) := by
    intro i hi
    have p := d _ _ ⟨he,hi⟩
    have q : ¬Twice T (last e) := fun m ↦ w m.1
    rw [vector,scale,if_neg q,one_smul,←p]
    by_cases v : old T i e
    · rw [if_pos (show inclined T e i from ⟨v,w⟩),if_pos v]
      ext <;> simp [u]
      ring
    rw [if_neg (fun k ↦ v k.1),if_neg v,add_zero]
  rw [sum_congr rfl l]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [sum_sub_distrib,(rows _ he).2,sub_sub_cancel]
  rw [Prod.snd_sum]
  exact (rows _ he).1

end
end Three
