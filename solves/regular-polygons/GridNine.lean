import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! All normalized noncentral support tuples for 9 sides on
the 36th-root grid, checked via the residue recurrence in the paper.
A zero return from indexOfH indicates an impossible next angle. -/
namespace GridNine
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

def M : ℕ := 32^12+32^0-32^6
def h (i : ℕ) : ℕ := (32^i+32^(36-i))%M

def H (x : ℕ) : ℕ :=
  (if x < 9 then
    (if x < 5 then
      (if x < 3 then
        (if x < 2 then
          (if x == 1 then 1116892706547695649 else 0)
        else
          (if x == 2 then 1151795603627312129 else 0))
      else
        (if x < 4 then
          (if x == 3 then 1152886319161081857 else 0)
        else
          (if x == 4 then 1152920404022526977 else 0)))
    else
      (if x < 7 then
        (if x < 6 then
          (if x == 5 then 1152921469206921249 else 0)
        else
          (if x == 6 then 1 else 0))
      else
        (if x < 8 then
          (if x == 7 then 1116892740873879553 else 0)
        else
          (if x == 8 then 1151796703137890305 else 0))))
  else
    (if x < 13 then
      (if x < 11 then
        (if x < 10 then
          (if x == 9 then 0 else 0)
        else
          (if x == 10 then 1124800395214848 else 0))
      else
        (if x < 12 then
          (if x == 11 then 36028762659225600 else 0)
        else
          (if x == 12 then 1152921503533105152 else 0)))
    else
      (if x < 15 then
        (if x < 14 then
          (if x == 13 then 34326183904 else 0)
        else
          (if x == 14 then 1099510578176 else 0))
      else
        (if x < 16 then
          (if x == 15 then 35184372023296 else 0)
        else
          (if x < 17 then
            (if x == 16 then 1125899905793024 else 0)
          else
            (if x == 17 then 36028796985409504 else 0))))))

def indexOfH (x : ℕ) : ℕ :=
  (if x < 36028796985409504 then
    (if x < 35184372023296 then
      (if x < 34326183904 then
        (if x < 1 then
          (if x == 0 then 9 else 0)
        else
          (if x == 1 then 6 else 0))
      else
        (if x < 1099510578176 then
          (if x == 34326183904 then 13 else 0)
        else
          (if x == 1099510578176 then 14 else 0)))
    else
      (if x < 1125899905793024 then
        (if x < 1124800395214848 then
          (if x == 35184372023296 then 15 else 0)
        else
          (if x == 1124800395214848 then 10 else 0))
      else
        (if x < 36028762659225600 then
          (if x == 1125899905793024 then 16 else 0)
        else
          (if x == 36028762659225600 then 11 else 0))))
  else
    (if x < 1151796703137890305 then
      (if x < 1116892740873879553 then
        (if x < 1116892706547695649 then
          (if x == 36028796985409504 then 17 else 0)
        else
          (if x == 1116892706547695649 then 1 else 0))
      else
        (if x < 1151795603627312129 then
          (if x == 1116892740873879553 then 7 else 0)
        else
          (if x == 1151795603627312129 then 2 else 0)))
    else
      (if x < 1152920404022526977 then
        (if x < 1152886319161081857 then
          (if x == 1151796703137890305 then 8 else 0)
        else
          (if x == 1152886319161081857 then 3 else 0))
      else
        (if x < 1152921469206921249 then
          (if x == 1152920404022526977 then 4 else 0)
        else
          (if x < 1152921503533105152 then
            (if x == 1152921469206921249 then 5 else 0)
          else
            (if x == 1152921503533105152 then 12 else 0))))))

theorem checked (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i < 18) :
    H i = h i ∧ indexOfH (H i) = i := by
  interval_cases i <;> decide +kernel

def rem (a b c : ℕ) : ℕ := (H a+(1+H 4)*(H c+M-H b))%M

def meet (a b : ℕ) : Bool :=
  decide (a ≤ b+4) && decide (b ≤ a+4) && decide (4 ≤ a+b) && decide (a+b ≤ 32)

def start (a b c : ℕ) : Bool :=
  decide (1 ≤ a) &&
  decide (a ≤ b) &&
  decide (a ≤ c) &&
  decide (a+b ≤ 18) &&
  decide (a+c ≤ 18) &&
  meet a b &&
  meet b c

def finish (a b c d e f g h i : ℕ) : Bool :=
  decide (b ≤ i) && meet i a &&
  (!(a == b) || !(a == c) || !(a == d) || !(a == e) || !(a == f) || !(a == g) || !(a == h) || !(a == i)) &&
  !((H a+H b+H c+H d+H e+H f+H g+H h+H i)%M == 0)

def row (a b c : ℕ) : Option (List ℕ) :=
  if start a b c then
    let d := indexOfH (rem a b c)
    if decide (a ≤ d) && decide (a+d ≤ 18) && meet c d then
      let e := indexOfH (rem b c d)
      if decide (a ≤ e) && decide (a+e ≤ 18) && meet d e then
        let f := indexOfH (rem c d e)
        if decide (a ≤ f) && decide (a+f ≤ 18) && meet e f then
          let g := indexOfH (rem d e f)
          if decide (a ≤ g) && decide (a+g ≤ 18) && meet f g then
            let h := indexOfH (rem e f g)
            if decide (a ≤ h) && decide (a+h ≤ 18) && meet g h then
              let i := indexOfH (rem f g h)
              if decide (a ≤ i) && decide (a+i ≤ 18) && meet h i then
                if finish a b c d e f g h i then some [a,b,c,d,e,f,g,h,i] else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

def rows (a : ℕ) : List (List ℕ) :=
  (List.range 18).flatMap fun b => (List.range 18).filterMap (row a b)

def table : List (List ℕ) :=
  []

theorem calculation : (List.range 10).flatMap rows = table := by
  decide +kernel

theorem classification (a b c d e f g h i : ℕ)
    (ha : a ≤ 9) (hb : b < 18) (hc : c < 18)
    (hd : 1 ≤ d ∧ d < 18)
    (he : 1 ≤ e ∧ e < 18)
    (hf : 1 ≤ f ∧ f < 18)
    (hg : 1 ≤ g ∧ g < 18)
    (hh : 1 ≤ h ∧ h < 18)
    (hi : 1 ≤ i ∧ i < 18)
    (hs : start a b c) (hfin : finish a b c d e f g h i)
    (testd : (decide (a ≤ d) && decide (a+d ≤ 18) && meet c d) = true)
    (teste : (decide (a ≤ e) && decide (a+e ≤ 18) && meet d e) = true)
    (testf : (decide (a ≤ f) && decide (a+f ≤ 18) && meet e f) = true)
    (testg : (decide (a ≤ g) && decide (a+g ≤ 18) && meet f g) = true)
    (testh : (decide (a ≤ h) && decide (a+h ≤ 18) && meet g h) = true)
    (testi : (decide (a ≤ i) && decide (a+i ≤ 18) && meet h i) = true)
    (rd : H d = rem a b c)
    (re : H e = rem b c d)
    (rf : H f = rem c d e)
    (rg : H g = rem d e f)
    (rh : H h = rem e f g)
    (ri : H i = rem f g h) :
    [a,b,c,d,e,f,g,h,i] ∈ table := by
  rw [← calculation]
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc, ?_⟩
  have invd := (checked d hd.1 hd.2).2
  have inve := (checked e he.1 he.2).2
  have invf := (checked f hf.1 hf.2).2
  have invg := (checked g hg.1 hg.2).2
  have invh := (checked h hh.1 hh.2).2
  have invi := (checked i hi.1 hi.2).2
  simp only [row,hs,hfin,← rd,invd,testd,← re,inve,teste,← rf,invf,testf,← rg,invg,testg,← rh,invh,testh,← ri,invi,testi,if_true]

end GridNine
#print axioms GridNine.classification
