import Results
import Crossing
namespace Valley
open WitnessDescent WitnessDescent.Gate
variable {u : ℕ → ℤ} {N : ℕ}

theorem necessary (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) : Interference u N :=
  crossed h (critical_window h bad)

theorem sparse_bound (h : UnitWalk u N) (s : Sparse u N) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  exact excludes s (necessary h bad)

/-- A version needing no balance computation. -/
theorem two_outside (h : UnitWalk u N)
    (s : ∀ t < N, Rise u t → ∃ a, Witness u a t ∧
      (t-a ≤ 38 ∨ (outside u a t).card ≤ 2)) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  obtain ⟨n,hn,_,_,t,lt,_,hit,_,all⟩ := necessary h bad
  obtain ⟨a,w,opt⟩ := s t (lt.trans_le hn) hit
  obtain ⟨long,many,_⟩ := all a w
  omega

end Valley
#print axioms Valley.necessary
#print axioms Valley.sparse_bound
#print axioms Valley.two_outside
