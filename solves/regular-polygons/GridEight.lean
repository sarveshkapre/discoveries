import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! All normalized noncentral support tuples for 8 sides on
the 48th-root grid, checked via the residue recurrence in the paper.
A zero return from indexOfH indicates an impossible next angle. -/
namespace GridEight
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

def M : ℕ := 32^16+32^0-32^8
def h (i : ℕ) : ℕ := (32^i+32^(48-i))%M

def H (x : ℕ) : ℕ :=
  (if x < 12 then
    (if x < 6 then
      (if x < 3 then
        (if x < 2 then
          (if x == 1 then 1171146887750606861107233 else 0)
        else
          (if x == 2 then 1207745227992813325517825 else 0))
      else
        (if x < 4 then
          (if x == 3 then 1208888926125382277562369 else 0)
        else
          (if x < 5 then
            (if x == 4 then 1208924666692025058328577 else 0)
          else
            (if x == 5 then 1208925783584732677701633 else 0))))
    else
      (if x < 9 then
        (if x < 7 then
          (if x == 6 then 1208925818487630829978625 else 0)
        else
          (if x < 8 then
            (if x == 7 then 1208925819578379650727969 else 0)
          else
            (if x == 8 then 1 else 0)))
      else
        (if x < 10 then
          (if x == 9 then 1171146887785756873457665 else 0)
        else
          (if x < 11 then
            (if x == 10 then 1207745229118712158617601 else 0)
          else
            (if x == 11 then 1208888962154179262939137 else 0)))))
  else
    (if x < 18 then
      (if x < 15 then
        (if x < 13 then
          (if x == 12 then 0 else 0)
        else
          (if x < 14 then
            (if x == 13 then 36857459350400139264 else 0)
          else
            (if x == 14 then 1180590494817504460800 else 0)))
      else
        (if x < 16 then
          (if x == 15 then 37778931827772789620736 else 0)
        else
          (if x < 17 then
            (if x == 16 then 1208925819613529663078400 else 0)
          else
            (if x == 17 then 35150012350432 else 0))))
    else
      (if x < 21 then
        (if x < 19 then
          (if x == 18 then 1125898833099776 else 0)
        else
          (if x < 20 then
            (if x == 19 then 36028796985376768 else 0)
          else
            (if x == 20 then 1152921504604749824 else 0)))
      else
        (if x < 22 then
          (if x == 21 then 36893488147385516032 else 0)
        else
          (if x < 23 then
            (if x == 22 then 1180591620716337560576 else 0)
          else
            (if x == 23 then 37778931862922801971168 else 0))))))

def indexOfH (x : ℕ) : ℕ :=
  (if x < 37778931862922801971168 then
    (if x < 1152921504604749824 then
      (if x < 35150012350432 then
        (if x < 1 then
          (if x == 0 then 12 else 0)
        else
          (if x == 1 then 8 else 0))
      else
        (if x < 1125898833099776 then
          (if x == 35150012350432 then 17 else 0)
        else
          (if x < 36028796985376768 then
            (if x == 1125898833099776 then 18 else 0)
          else
            (if x == 36028796985376768 then 19 else 0))))
    else
      (if x < 1180590494817504460800 then
        (if x < 36857459350400139264 then
          (if x == 1152921504604749824 then 20 else 0)
        else
          (if x < 36893488147385516032 then
            (if x == 36857459350400139264 then 13 else 0)
          else
            (if x == 36893488147385516032 then 21 else 0)))
      else
        (if x < 1180591620716337560576 then
          (if x == 1180590494817504460800 then 14 else 0)
        else
          (if x < 37778931827772789620736 then
            (if x == 1180591620716337560576 then 22 else 0)
          else
            (if x == 37778931827772789620736 then 15 else 0)))))
  else
    (if x < 1208888962154179262939137 then
      (if x < 1207745227992813325517825 then
        (if x < 1171146887750606861107233 then
          (if x == 37778931862922801971168 then 23 else 0)
        else
          (if x < 1171146887785756873457665 then
            (if x == 1171146887750606861107233 then 1 else 0)
          else
            (if x == 1171146887785756873457665 then 9 else 0)))
      else
        (if x < 1207745229118712158617601 then
          (if x == 1207745227992813325517825 then 2 else 0)
        else
          (if x < 1208888926125382277562369 then
            (if x == 1207745229118712158617601 then 10 else 0)
          else
            (if x == 1208888926125382277562369 then 3 else 0))))
    else
      (if x < 1208925818487630829978625 then
        (if x < 1208924666692025058328577 then
          (if x == 1208888962154179262939137 then 11 else 0)
        else
          (if x < 1208925783584732677701633 then
            (if x == 1208924666692025058328577 then 4 else 0)
          else
            (if x == 1208925783584732677701633 then 5 else 0)))
      else
        (if x < 1208925819578379650727969 then
          (if x == 1208925818487630829978625 then 6 else 0)
        else
          (if x < 1208925819613529663078400 then
            (if x == 1208925819578379650727969 then 7 else 0)
          else
            (if x == 1208925819613529663078400 then 16 else 0))))))

theorem checked (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i < 24) :
    H i = h i ∧ indexOfH (H i) = i := by
  interval_cases i <;> decide +kernel

def rem (a b c : ℕ) : ℕ := (H a+(1+H 6)*(H c+M-H b))%M

def meet (a b : ℕ) : Bool :=
  decide (a ≤ b+6) && decide (b ≤ a+6) && decide (6 ≤ a+b) && decide (a+b ≤ 42)

def start (a b c : ℕ) : Bool :=
  decide (1 ≤ a) &&
  decide (a ≤ b) &&
  decide (a ≤ c) &&
  decide (a+b ≤ 24) &&
  decide (a+c ≤ 24) &&
  meet a b &&
  meet b c

def finish (a b c d e f g h : ℕ) : Bool :=
  decide (b ≤ h) && meet h a &&
  (!(a == b) || !(a == c) || !(a == d) || !(a == e) || !(a == f) || !(a == g) || !(a == h)) &&
  !((H a+H b+H c+H d+H e+H f+H g+H h)%M == 0)

def row (a b c : ℕ) : Option (List ℕ) :=
  if start a b c then
    let d := indexOfH (rem a b c)
    if decide (a ≤ d) && decide (a+d ≤ 24) && meet c d then
      let e := indexOfH (rem b c d)
      if decide (a ≤ e) && decide (a+e ≤ 24) && meet d e then
        let f := indexOfH (rem c d e)
        if decide (a ≤ f) && decide (a+f ≤ 24) && meet e f then
          let g := indexOfH (rem d e f)
          if decide (a ≤ g) && decide (a+g ≤ 24) && meet f g then
            let h := indexOfH (rem e f g)
            if decide (a ≤ h) && decide (a+h ≤ 24) && meet g h then
              if finish a b c d e f g h then some [a,b,c,d,e,f,g,h] else none
            else none
          else none
        else none
      else none
    else none
  else none

def rows (a : ℕ) : List (List ℕ) :=
  (List.range 24).flatMap fun b => (List.range 24).filterMap (row a b)

def table : List (List ℕ) :=
  []

theorem calculation : (List.range 13).flatMap rows = table := by
  decide +kernel

theorem classification (a b c d e f g h : ℕ)
    (ha : a ≤ 12) (hb : b < 24) (hc : c < 24)
    (hd : 1 ≤ d ∧ d < 24)
    (he : 1 ≤ e ∧ e < 24)
    (hf : 1 ≤ f ∧ f < 24)
    (hg : 1 ≤ g ∧ g < 24)
    (hh : 1 ≤ h ∧ h < 24)
    (hs : start a b c) (hfin : finish a b c d e f g h)
    (testd : (decide (a ≤ d) && decide (a+d ≤ 24) && meet c d) = true)
    (teste : (decide (a ≤ e) && decide (a+e ≤ 24) && meet d e) = true)
    (testf : (decide (a ≤ f) && decide (a+f ≤ 24) && meet e f) = true)
    (testg : (decide (a ≤ g) && decide (a+g ≤ 24) && meet f g) = true)
    (testh : (decide (a ≤ h) && decide (a+h ≤ 24) && meet g h) = true)
    (rd : H d = rem a b c)
    (re : H e = rem b c d)
    (rf : H f = rem c d e)
    (rg : H g = rem d e f)
    (rh : H h = rem e f g) :
    [a,b,c,d,e,f,g,h] ∈ table := by
  rw [← calculation]
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc, ?_⟩
  have invd := (checked d hd.1 hd.2).2
  have inve := (checked e he.1 he.2).2
  have invf := (checked f hf.1 hf.2).2
  have invg := (checked g hg.1 hg.2).2
  have invh := (checked h hh.1 hh.2).2
  simp only [row,hs,hfin,← rd,invd,testd,← re,inve,teste,← rf,invf,testf,← rg,invg,testg,← rh,invh,testh,if_true]

end GridEight
#print axioms GridEight.classification
