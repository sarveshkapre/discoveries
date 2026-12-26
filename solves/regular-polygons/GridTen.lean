import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! All normalized noncentral support tuples for 10 sides on
the 60th-root grid, checked via the residue recurrence in the paper.
A zero return from indexOfH indicates an impossible next angle. -/
namespace GridTen
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

def M : ℕ := 32^16+32^14+32^2+32^0-32^10-32^8-32^6
def h (i : ℕ) : ℕ := (32^i+32^(60-i))%M

def H (x : ℕ) : ℕ :=
  (if x < 15 then
    (if x < 8 then
      (if x < 4 then
        (if x < 2 then
          (if x == 1 then 1172290584792460278367233 else 0)
        else
          (if x < 3 then
            (if x == 2 then 1208924665567224662067200 else 0)
          else
            (if x == 3 then 37778895798975770722336 else 0)))
      else
        (if x < 6 then
          (if x < 5 then
            (if x == 4 then 1180590493717993882625 else 0)
          else
            (if x == 5 then 1172327478245388999197697 else 0))
        else
          (if x < 7 then
            (if x == 6 then 1208925818487629757285377 else 0)
          else
            (if x == 7 then 1210069516620233034466305 else 0))))
    else
      (if x < 11 then
        (if x < 9 then
          (if x == 8 then 1210105257187940998580225 else 0)
        else
          (if x < 10 then
            (if x == 9 then 1210106374114733446923297 else 0)
          else
            (if x == 10 then 1 else 0)))
      else
        (if x < 13 then
          (if x < 12 then
            (if x == 11 then 1172290620786072925242337 else 0)
          else
            (if x == 12 then 1208925818487629757285376 else 0))
        else
          (if x < 14 then
            (if x == 13 then 37815789287088830054432 else 0)
          else
            (if x == 14 then 2361182114434330395649 else 0)))))
  else
    (if x < 22 then
      (if x < 18 then
        (if x < 16 then
          (if x == 15 then 0 else 0)
        else
          (if x < 17 then
            (if x == 16 then 1207745227993911763402752 else 0)
          else
            (if x == 17 then 1172290620821257263743969 else 0)))
      else
        (if x < 20 then
          (if x < 19 then
            (if x == 18 then 1180591620716336513025 else 0)
          else
            (if x == 19 then 37815789322273168556064 else 0))
        else
          (if x < 21 then
            (if x == 20 then 1210106410108346093798400 else 0)
          else
            (if x == 21 then 35993612646875104 else 0))))
    else
      (if x < 26 then
        (if x < 24 then
          (if x < 23 then
            (if x == 22 then 1152920405095218176 else 0)
          else
            (if x == 23 then 36893488113059332096 else 0))
        else
          (if x < 25 then
            (if x == 24 then 1180591620716336513024 else 0)
          else
            (if x == 25 then 37778931862957094600704 else 0)))
      else
        (if x < 28 then
          (if x < 27 then
            (if x == 26 then 1208925819614628099915776 else 0)
          else
            (if x == 27 then 1172327514309370323076065 else 0))
        else
          (if x < 29 then
            (if x == 28 then 1181744541121431731201 else 0)
          else
            (if x == 29 then 37815825315885815431168 else 0))))))

def indexOfH (x : ℕ) : ℕ :=
  (if x < 37815825315885815431168 then
    (if x < 1180591620716336513025 then
      (if x < 1152920405095218176 then
        (if x < 1 then
          (if x == 0 then 15 else 0)
        else
          (if x < 35993612646875104 then
            (if x == 1 then 10 else 0)
          else
            (if x == 35993612646875104 then 21 else 0)))
      else
        (if x < 1180590493717993882625 then
          (if x < 36893488113059332096 then
            (if x == 1152920405095218176 then 22 else 0)
          else
            (if x == 36893488113059332096 then 23 else 0))
        else
          (if x < 1180591620716336513024 then
            (if x == 1180590493717993882625 then 4 else 0)
          else
            (if x == 1180591620716336513024 then 24 else 0))))
    else
      (if x < 37778895798975770722336 then
        (if x < 1181744541121431731201 then
          (if x == 1180591620716336513025 then 18 else 0)
        else
          (if x < 2361182114434330395649 then
            (if x == 1181744541121431731201 then 28 else 0)
          else
            (if x == 2361182114434330395649 then 14 else 0)))
      else
        (if x < 37815789287088830054432 then
          (if x < 37778931862957094600704 then
            (if x == 37778895798975770722336 then 3 else 0)
          else
            (if x == 37778931862957094600704 then 25 else 0))
        else
          (if x < 37815789322273168556064 then
            (if x == 37815789287088830054432 then 13 else 0)
          else
            (if x == 37815789322273168556064 then 19 else 0)))))
  else
    (if x < 1208924665567224662067200 then
      (if x < 1172290620821257263743969 then
        (if x < 1172290584792460278367233 then
          (if x == 37815825315885815431168 then 29 else 0)
        else
          (if x < 1172290620786072925242337 then
            (if x == 1172290584792460278367233 then 1 else 0)
          else
            (if x == 1172290620786072925242337 then 11 else 0)))
      else
        (if x < 1172327514309370323076065 then
          (if x < 1172327478245388999197697 then
            (if x == 1172290620821257263743969 then 17 else 0)
          else
            (if x == 1172327478245388999197697 then 5 else 0))
        else
          (if x < 1207745227993911763402752 then
            (if x == 1172327514309370323076065 then 27 else 0)
          else
            (if x == 1207745227993911763402752 then 16 else 0))))
    else
      (if x < 1210069516620233034466305 then
        (if x < 1208925818487629757285377 then
          (if x < 1208925818487629757285376 then
            (if x == 1208924665567224662067200 then 2 else 0)
          else
            (if x == 1208925818487629757285376 then 12 else 0))
        else
          (if x < 1208925819614628099915776 then
            (if x == 1208925818487629757285377 then 6 else 0)
          else
            (if x == 1208925819614628099915776 then 26 else 0)))
      else
        (if x < 1210106374114733446923297 then
          (if x < 1210105257187940998580225 then
            (if x == 1210069516620233034466305 then 7 else 0)
          else
            (if x == 1210105257187940998580225 then 8 else 0))
        else
          (if x < 1210106410108346093798400 then
            (if x == 1210106374114733446923297 then 9 else 0)
          else
            (if x == 1210106410108346093798400 then 20 else 0))))))

theorem checked (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i < 30) :
    H i = h i ∧ indexOfH (H i) = i := by
  interval_cases i <;> decide +kernel

def rem (a b c : ℕ) : ℕ := (H a+(1+H 6)*(H c+M-H b))%M

def meet (a b : ℕ) : Bool :=
  decide (a ≤ b+6) && decide (b ≤ a+6) && decide (6 ≤ a+b) && decide (a+b ≤ 54)

def start (a b c : ℕ) : Bool :=
  decide (1 ≤ a) &&
  decide (a ≤ b) &&
  decide (a ≤ c) &&
  decide (a+b ≤ 30) &&
  decide (a+c ≤ 30) &&
  meet a b &&
  meet b c

def finish (a b c d e f g h i j : ℕ) : Bool :=
  decide (b ≤ j) && meet j a &&
  (!(a == b) || !(a == c) || !(a == d) || !(a == e) || !(a == f) || !(a == g) || !(a == h) || !(a == i) || !(a == j)) &&
  !((H a+H b+H c+H d+H e+H f+H g+H h+H i+H j)%M == 0)

def row (a b c : ℕ) : Option (List ℕ) :=
  if start a b c then
    let d := indexOfH (rem a b c)
    if decide (a ≤ d) && decide (a+d ≤ 30) && meet c d then
      let e := indexOfH (rem b c d)
      if decide (a ≤ e) && decide (a+e ≤ 30) && meet d e then
        let f := indexOfH (rem c d e)
        if decide (a ≤ f) && decide (a+f ≤ 30) && meet e f then
          let g := indexOfH (rem d e f)
          if decide (a ≤ g) && decide (a+g ≤ 30) && meet f g then
            let h := indexOfH (rem e f g)
            if decide (a ≤ h) && decide (a+h ≤ 30) && meet g h then
              let i := indexOfH (rem f g h)
              if decide (a ≤ i) && decide (a+i ≤ 30) && meet h i then
                let j := indexOfH (rem g h i)
                if decide (a ≤ j) && decide (a+j ≤ 30) && meet i j then
                  if finish a b c d e f g h i j then some [a,b,c,d,e,f,g,h,i,j] else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

def rows (a : ℕ) : List (List ℕ) :=
  (List.range 30).flatMap fun b => (List.range 30).filterMap (row a b)

def table : List (List ℕ) :=
  []

theorem calculation : (List.range 16).flatMap rows = table := by
  decide +kernel

theorem classification (a b c d e f g h i j : ℕ)
    (ha : a ≤ 15) (hb : b < 30) (hc : c < 30)
    (hd : 1 ≤ d ∧ d < 30)
    (he : 1 ≤ e ∧ e < 30)
    (hf : 1 ≤ f ∧ f < 30)
    (hg : 1 ≤ g ∧ g < 30)
    (hh : 1 ≤ h ∧ h < 30)
    (hi : 1 ≤ i ∧ i < 30)
    (hj : 1 ≤ j ∧ j < 30)
    (hs : start a b c) (hfin : finish a b c d e f g h i j)
    (testd : (decide (a ≤ d) && decide (a+d ≤ 30) && meet c d) = true)
    (teste : (decide (a ≤ e) && decide (a+e ≤ 30) && meet d e) = true)
    (testf : (decide (a ≤ f) && decide (a+f ≤ 30) && meet e f) = true)
    (testg : (decide (a ≤ g) && decide (a+g ≤ 30) && meet f g) = true)
    (testh : (decide (a ≤ h) && decide (a+h ≤ 30) && meet g h) = true)
    (testi : (decide (a ≤ i) && decide (a+i ≤ 30) && meet h i) = true)
    (testj : (decide (a ≤ j) && decide (a+j ≤ 30) && meet i j) = true)
    (rd : H d = rem a b c)
    (re : H e = rem b c d)
    (rf : H f = rem c d e)
    (rg : H g = rem d e f)
    (rh : H h = rem e f g)
    (ri : H i = rem f g h)
    (rj : H j = rem g h i) :
    [a,b,c,d,e,f,g,h,i,j] ∈ table := by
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
  have invj := (checked j hj.1 hj.2).2
  simp only [row,hs,hfin,← rd,invd,testd,← re,inve,teste,← rf,invf,testf,← rg,invg,testg,← rh,invh,testh,← ri,invi,testi,← rj,invj,testj,if_true]

end GridTen
#print axioms GridTen.classification
