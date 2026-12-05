import Mathlib

namespace AffineSurround

variable {X U Z Y : Type*}
variable [AddCommGroup X] [AddCommGroup U] [AddCommGroup Z] [AddCommGroup Y]

theorem affineOffset (L : X →+ Y) (x offset : X) (constant extra : Y) :
    L (x + offset) + constant + extra = L x + constant + (L offset + extra) := by
  rw [map_add]
  abel

theorem composeOffset (L : X →+ U) (Q : X →+ Y) (P : Z →+ Y)
    (core : U → Z) (x delta : X) (xi u : U) (w : Z) (q eta : Y)
    (h : L delta = xi + u) :
    Q x + P (core (L x + xi + u) + w) + q + eta =
      (Q (x + delta) + P (core (L (x + delta))) + q) +
        (P w + eta - Q delta) := by
  have hcore : L x + xi + u = L (x + delta) := by
    rw [map_add, h, add_assoc]
  rw [hcore, P.map_add, Q.map_add]
  abel

theorem liftOffset (L : X →+ U) (Q : X →+ Y) (P : Z →+ Y)
    (core : U → Z) (xi u : U) (q eta : Y) (surjective : Function.Surjective L) :
    ∃ delta, ∀ x w,
      Q x + P (core (L x + xi + u) + w) + q + eta =
        (Q (x + delta) + P (core (L (x + delta))) + q) +
          (P w + eta - Q delta) := by
  obtain ⟨delta, h⟩ := surjective (xi + u)
  exact ⟨delta, fun x w => composeOffset L Q P core x delta xi u w q eta h⟩

end AffineSurround

#print axioms AffineSurround.affineOffset
#print axioms AffineSurround.composeOffset
#print axioms AffineSurround.liftOffset
