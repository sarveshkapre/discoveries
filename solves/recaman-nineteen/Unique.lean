import Chord
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WitnessDescent
open Finset

def Rise (u : ℕ → ℤ) (t : ℕ) : Prop :=
  u (t+1) = u t + 1 ∧ ∃ s, Witness u s t

end WitnessDescent
