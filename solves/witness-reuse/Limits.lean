import Walk
import Checked
namespace Valley
open WitnessDescent
variable {u : ℕ → ℤ} {n k : ℕ}

theorem caps (h : UnitWalk u n) (small : E u n ≤ k) (size : k ≤ 9) :
    U u n ≤ cap k := transfer h small (all_caps checked k size)

theorem twenty (h : UnitWalk u n) (hu : 20 ≤ U u n) : 9 ≤ E u n := by
  by_contra! low
  have bound : U u n ≤ 19 := caps h (k:=8) (by omega) (by decide)
  omega

theorem twentyThree (h : UnitWalk u n) (hu : 23 ≤ U u n) : 10 ≤ E u n := by
  by_contra! low
  have bound : U u n ≤ 22 := caps h (k:=9) (by omega) (by decide)
  omega

end Valley
#print axioms Valley.caps
