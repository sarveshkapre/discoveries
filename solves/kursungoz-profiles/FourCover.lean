import FourLead
import FourFirst
import FourSteady
import FourLast
import FourJoins

/-! Assemble the unbounded residue classes.  The power-series coefficient
identifications are hypotheses of the theorem in FourShape. -/
namespace Four
set_option maxHeartbeats 8000000

theorem early_pos (m k : ℤ) (hk : 1 ≤ k) (he : k ≤ m) : strict (early m) k := by
  let x := m-k
  have hx : 0 ≤ x := by unfold x; omega
  have ex : m = k+x := by unfold x; omega
  by_cases h : k ≤ 5
  · interval_cases k
    · rw [ex]; exact leadSmall1 x hx
    · rw [ex]; exact leadSmall2 x hx
    · rw [ex]; exact leadSmall3 x hx
    · rw [ex]; exact leadSmall4 x hx
    · rw [ex]; exact leadSmall5 x hx
  let v := k/6-1
  have hv : 0 ≤ v := by unfold v; omega
  have e : k = 6*v+6+k%6 := by unfold v; omega
  rw [ex,e]
  have zl0 : 0 ≤ k%6 := by omega
  have zu0 : k%6 < 6 := by omega
  interval_cases k%6
  · rw [show 6*v+6+0 = 6*v+6 by omega]
    exact lead0 v x hv hx
  · rw [show 6*v+6+1 = 6*v+7 by omega]
    exact lead1 v x hv hx
  · rw [show 6*v+6+2 = 6*v+8 by omega]
    exact lead2 v x hv hx
  · rw [show 6*v+6+3 = 6*v+9 by omega]
    exact lead3 v x hv hx
  · rw [show 6*v+6+4 = 6*v+10 by omega]
    exact lead4 v x hv hx
  · rw [show 6*v+6+5 = 6*v+11 by omega]
    exact lead5 v x hv hx

theorem steady_pos (j : ℤ) (hj : 1 ≤ j) : strict (cnt 3) j := by
  by_cases h : j ≤ 5
  · interval_cases j <;> unfold strict cnt raw <;> decide
  let v := j/6-1
  have hv : 0 ≤ v := by unfold v; omega
  have e : j = 6*v+6+j%6 := by unfold v; omega
  rw [e]
  have zl0 : 0 ≤ j%6 := by omega
  have zu0 : j%6 < 6 := by omega
  interval_cases j%6
  · convert steady0 v hv using 1; omega
  · convert steady1 v hv using 1; omega
  · convert steady2 v hv using 1; omega
  · convert steady3 v hv using 1; omega
  · convert steady4 v hv using 1; omega
  · convert steady5 v hv using 1; omega

theorem later_pos (m u : ℤ) (hm : 1 ≤ m) (hu : 1 ≤ u) (hh : 2*u-2 ≤ m) :
    strict (back m) (m+u) := by
  by_cases hs : u ≤ 3
  · interval_cases u
    · let w := (m-1)/3
      have hw : 0 ≤ w := by unfold w; omega
      have em : m = 3*w+1+(m-1)%3 := by unfold w; omega
      rw [em]
      have zl0 : 0 ≤ (m-1)%3 := by omega
      have zu0 : (m-1)%3 < 3 := by omega
      interval_cases (m-1)%3
      · convert laterSmall10 w hw using 2 <;> omega
      · convert laterSmall11 w hw using 2 <;> omega
      · convert laterSmall12 w hw using 2 <;> omega
    · let w := (m-2)/3
      have hw : 0 ≤ w := by unfold w; omega
      have em : m = 3*w+2+(m-2)%3 := by unfold w; omega
      rw [em]
      have zl0 : 0 ≤ (m-2)%3 := by omega
      have zu0 : (m-2)%3 < 3 := by omega
      interval_cases (m-2)%3
      · convert laterSmall20 w hw using 2 <;> omega
      · convert laterSmall21 w hw using 2 <;> omega
      · convert laterSmall22 w hw using 2 <;> omega
    · let w := (m-4)/3
      have hw : 0 ≤ w := by unfold w; omega
      have em : m = 3*w+4+(m-4)%3 := by unfold w; omega
      rw [em]
      have zl0 : 0 ≤ (m-4)%3 := by omega
      have zu0 : (m-4)%3 < 3 := by omega
      interval_cases (m-4)%3
      · convert laterSmall30 w hw using 2 <;> omega
      · convert laterSmall31 w hw using 2 <;> omega
      · convert laterSmall32 w hw using 2 <;> omega
  let v := (u-4)/2
  let w := (m-(2*u-2))/3
  have hv : 0 ≤ v := by unfold v; omega
  have hw : 0 ≤ w := by unfold w; omega
  have eu : u = 2*v+4+(u-4)%2 := by unfold v; omega
  have em : m = 4*v+6+2*((u-4)%2)+3*w+(m-(2*u-2))%3 := by unfold w; omega
  rw [em]
  conv => rhs; rhs; rw [eu]
  have zl0 : 0 ≤ (u-4)%2 := by omega
  have zu0 : (u-4)%2 < 2 := by omega
  have zl1 : 0 ≤ (m-(2*u-2))%3 := by omega
  have zu1 : (m-(2*u-2))%3 < 3 := by omega
  interval_cases (u-4)%2 <;> interval_cases (m-(2*u-2))%3
  · convert later00 v w hv hw using 2 <;> omega
  · convert later01 v w hv hw using 2 <;> omega
  · convert later02 v w hv hw using 2 <;> omega
  · convert later10 v w hv hw using 2 <;> omega
  · convert later11 v w hv hw using 2 <;> omega
  · convert later12 v w hv hw using 2 <;> omega

#print axioms early_pos
#print axioms steady_pos
#print axioms later_pos
end Four
