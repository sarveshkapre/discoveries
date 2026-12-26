import Linear

namespace Unified.Opening

open Seven

/-- For every hidden value, the two visible entries determine exactly one pair of pads.
The inverse first removes the hidden value from the copy, then removes that pad from the sum. -/
def observedPair (m : F) : (F × F) ≃ (F × F) where
  toFun r := (r.1 + m, r.2 + r.1)
  invFun z := (z.1 - m, z.2 - (z.1 - m))
  left_inv := by
    rintro ⟨u, w⟩
    simp
  right_inv := by
    rintro ⟨v, y⟩
    simp

/-- The two rows in the page 2 thought experiment agree modulo 67. -/
theorem same_observation :
    observedPair 29 (11, 17) = (40, 28) ∧ observedPair 10 (30, 65) = (40, 28) := by
  decide +kernel

end Unified.Opening
