import Std

namespace Policy
universe u v w

-- A view is the entire request as seen by the decision function.
def Fits {W : Type u} {V : Type v} (L U : W → Prop)
    (view : W → V) (allow : V → Prop) : Prop :=
  (∀ x, L x → allow (view x)) ∧ (∀ x, allow (view x) → U x)

def Least {W : Type u} {V : Type v} (L : W → Prop)
    (view : W → V) (v : V) : Prop := ∃ x, L x ∧ view x = v

def Greatest {W : Type u} {V : Type v} (U : W → Prop)
    (view : W → V) (v : V) : Prop := ∀ x, view x = v → U x

theorem interval {W : Type u} {V : Type v} (L U : W → Prop)
    (view : W → V) (allow : V → Prop) :
    Fits L U view allow ↔
    (∀ v, Least L view v → allow v) ∧ (∀ v, allow v → Greatest U view v) := by
  constructor
  · rintro ⟨hL, hU⟩
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact hL x hx
    · intro v hv x he
      exact hU x (he.symm ▸ hv)
  · rintro ⟨hl, hu⟩
    exact ⟨fun x hx => hl _ ⟨x, hx, rfl⟩, fun x hx => hu _ hx x rfl⟩

theorem realizable {W : Type u} {V : Type v} (L U : W → Prop) (view : W → V) :
    (∃ allow, Fits L U view allow) ↔
    (∀ x y, L x → view x = view y → U y) := by
  constructor
  · rintro ⟨allow, hL, hU⟩ x y hx he
    exact hU y (he ▸ hL x hx)
  · intro h
    refine ⟨Least L view, fun x hx => ⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨x, hx, he⟩
    exact h x y hx he

theorem liftRefinement {W : Type u} {V : Type v} {T : Type w}
    (L U : W → Prop) (fine : W → T) (forget : T → V) (allow : V → Prop)
    (h : Fits L U (fun x => forget (fine x)) allow) :
    Fits L U fine (fun t => allow (forget t)) := h

end Policy

#print axioms Policy.interval
#print axioms Policy.realizable
#print axioms Policy.liftRefinement
