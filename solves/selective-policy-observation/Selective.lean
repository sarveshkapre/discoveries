import Observation
namespace Policy
universe u v w

def Mixed {W : Type u} {V : Type v} (L U : W → Prop) (coarse : W → V) (v : V) : Prop :=
  ∃ x y, L x ∧ ¬ U y ∧ coarse x = v ∧ coarse y = v

def observed {W : Type u} {V : Type v} {T : Type w} (coarse : W → V)
    (fine : W → T) (lookup : V → Bool) (x : W) : Sum V T :=
  if lookup (coarse x) then Sum.inr (fine x) else Sum.inl (coarse x)

-- Exactly which visible classes require the extra trusted lookup.
theorem selective_iff {W : Type u} {V : Type v} {T : Type w}
    (L U : W → Prop) (coarse : W → V) (fine : W → T)
    (hFine : ∃ q, Fits L U fine q) (lookup : V → Bool) :
    (∃ q, Fits L U (observed coarse fine lookup) q) ↔
    ∀ v, Mixed L U coarse v → lookup v = true := by
  constructor
  · intro feasible v hm
    obtain ⟨x,y,hx,hy,ex,ey⟩ := hm
    cases h : lookup v with
    | true => rfl
    | false =>
      exfalso
      apply hy
      apply (realizable L U _).mp feasible x y hx
      simp [observed, ex, ey, h]
  · intro cover
    apply (realizable L U _).mpr
    intro x y hx he
    cases h₁ : lookup (coarse x) <;> cases h₂ : lookup (coarse y) <;>
      simp [observed, h₁, h₂] at he
    · apply Classical.byContradiction
      intro hy
      have h := cover (coarse x) ⟨x,y,hx,hy,rfl,he.symm⟩
      simp [h₁] at h
    · exact (realizable L U fine).mp hFine x y hx he

end Policy
#print axioms Policy.selective_iff

namespace Policy

def Varies {W : Type u} {V : Type v} (p : W → Prop) (coarse : W → V) (v : V) : Prop :=
  ∃ x y, p x ∧ ¬ p y ∧ coarse x = v ∧ coarse y = v

theorem mixed_iff_both_vary {W : Type u} {V : Type v} (L U : W → Prop)
    (coarse : W → V) (consistent : ∀ x, L x → U x) (v : V) :
    Mixed L U coarse v ↔ Varies L coarse v ∧ Varies U coarse v := by
  constructor
  · rintro ⟨x,y,lx,uy,hx,hy⟩
    exact ⟨⟨x,y,lx,fun ly => uy (consistent y ly),hx,hy⟩,
      ⟨x,y,consistent x lx,uy,hx,hy⟩⟩
  · rintro ⟨⟨x,_,lx,_,hx,_⟩,⟨_,y,_,uy,_,hy⟩⟩
    exact ⟨x,y,lx,uy,hx,hy⟩

end Policy
#print axioms Policy.mixed_iff_both_vary
