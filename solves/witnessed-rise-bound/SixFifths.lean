import Sound
import SixFifthsCheck

namespace WitnessDescent

/-- A finite compiler-backed search, transferred by the suffix invariant
to Chardine's full class of integer walks of arbitrary finite length. -/
theorem six_fifths {u : ℕ → ℤ} {N : ℕ} (h : UnitWalk u N) :
    5 * (rises u N).card ≤ 6 * (downs u 0 N).card := by
  have h1 := Reverse.sound (q := 5) (by decide) Reverse.search_five h
  omega

#print axioms Reverse.run_eq
#print axioms Reverse.sound
#print axioms six_fifths
end WitnessDescent
