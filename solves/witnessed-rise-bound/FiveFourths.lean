import Sound
import Sweep

namespace WitnessDescent

/-- Chardine's witness condition, arbitrary starting height and finite horizon.
The finite evaluation uses Lean's compiler. See Reverse.sound for its justification. -/
theorem five_fourths {u : ℕ → ℤ} {N : ℕ} (h : UnitWalk u N) :
    4 * (rises u N).card ≤ 5 * (downs u 0 N).card := by
  have h1 := Reverse.sound (q := 4) (by decide) Reverse.search_four h
  omega

#print axioms five_fourths
end WitnessDescent
