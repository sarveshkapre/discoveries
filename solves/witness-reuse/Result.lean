import FourSources
import Tenth
namespace Reused
open WitnessDescent WitnessDescent.Gate
open Valley (U localWalk)
variable {u : ℕ → ℤ} {a t N : ℕ}

theorem ten_costs (h : UnitWalk u N) (lo : a ≤ t) (hi : t ≤ N) (le : tax u a t ≤ 10) :
    U (localWalk u a) (t-a) ≤ 27 := ten correct10 h lo hi le

theorem obstruction (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) :
    ∃ j < N, Rise u j ∧ 0 ≤ balance u (Rise u) j ∧ balance u (Rise u) j ≤ 6 ∧
    ∀ s, Witness u s j → 39 ≤ j-s ∧ 0 ≤ balance u (Rise u) s ∧
      4 + balance u (Rise u) s ≤ (needs u s j).card :=
  four_needed correct10 h bad

theorem three_suffice (h : UnitWalk u N)
    (ok : ∀ j < N, Rise u j → ∃ s, Witness u s j ∧
      (j-s ≤ 38 ∨ ∃ S, Covers u s j S ∧ S.card ≤ 3)) :
    (rises u N).card ≤ (downs u 0 N).card := plain correct10 h ok

theorem adjusted (h : UnitWalk u N)
    (ok : ∀ j < N, Rise u j → 0 ≤ balance u (Rise u) j → balance u (Rise u) j ≤ 6 →
      ∃ s, Witness u s j ∧ (j-s ≤ 38 ∨ ∃ S, Covers u s j S ∧
         (S.card : ℤ) ≤ 3 + balance u (Rise u) s)) :
    (rises u N).card ≤ (downs u 0 N).card := three_starts correct10 h ok
end Reused
#print axioms Reused.ten_costs
#print axioms Reused.obstruction
#print axioms Reused.three_suffice
#print axioms Reused.adjusted
