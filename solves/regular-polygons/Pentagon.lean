import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! Classification of the normalized 60th-root grid of pentagon supports.
One step corresponds to six degrees. H and J are exact residues in a
cyclotomic specialization. The geometric reduction is proved in the paper. -/
namespace Pentagon
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def M : ℕ := 16^16+16^14+16^2+1-16^10-16^8-16^6

def h (i : ℕ) : ℕ := (16^(i%60)+16^((60-i%60)%60))%M

def j (i : ℕ) : ℕ := (h i+h (i+12)+h (i+48))%M

def H (x : ℕ) : ℕ :=
  (if x < 15 then
    (if x < 8 then
      (if x < 4 then
        (if x < 2 then
          (if x == 1 then 17361375528678850817 else 0)
        else
          (if x < 3 then
            (if x == 2 then 18446461499221279232 else 0)
          else
            (if x == 3 then 1152903843701334032 else 0)))
      else
        (if x < 6 then
          (if x < 5 then
            (if x == 4 then 72056490231398657 else 0)
          else
            (if x == 5 then 17365879059319357697 else 0))
        else
          (if x < 7 then
            (if x == 6 then 18446742969903022337 else 0)
          else
            (if x == 7 then 18514296964565176577 else 0))))
    else
      (if x < 11 then
        (if x < 9 then
          (if x == 8 then 18518519093242364417 else 0)
        else
          (if x < 10 then
            (if x == 9 then 18518783040457539857 else 0)
          else
            (if x == 10 then 1 else 0)))
      else
        (if x < 13 then
          (if x < 12 then
            (if x == 11 then 17361393052145418481 else 0)
          else
            (if x == 12 then 18446742969903022336 else 0))
        else
          (if x < 14 then
            (if x == 13 then 1157407443060264976 else 0)
          else
            (if x == 14 then 144114084252483841 else 0)))))
  else
    (if x < 22 then
      (if x < 18 then
        (if x < 16 then
          (if x == 15 then 0 else 0)
        else
          (if x < 17 then
            (if x == 16 then 18374686479671623680 else 0)
          else
            (if x == 17 then 17361393120863842545 else 0)))
      else
        (if x < 20 then
          (if x < 19 then
            (if x == 18 then 72057594021085185 else 0)
          else
            (if x == 19 then 1157407511778689040 else 0))
        else
          (if x < 21 then
            (if x == 20 then 18518800563924107520 else 0)
          else
            (if x == 21 then 17523466567664 else 0))))
    else
      (if x < 26 then
        (if x < 24 then
          (if x < 23 then
            (if x == 22 then 281470681743104 else 0)
          else
            (if x == 23 then 4503599358930944 else 0))
        else
          (if x < 25 then
            (if x == 24 then 72057594021085184 else 0)
          else
            (if x == 25 then 1152921504604749824 else 0)))
      else
        (if x < 28 then
          (if x < 27 then
            (if x == 26 then 18446744073692708864 else 0)
          else
            (if x == 27 then 17365896720222773489 else 0))
        else
          (if x < 29 then
            (if x == 28 then 72339064702828289 else 0)
          else
            (if x == 29 then 1157425035245256704 else 0))))))

def J (x : ℕ) : ℕ :=
  (if x < 15 then
    (if x < 8 then
      (if x < 4 then
        (if x < 2 then
          (if x == 1 then 17361375459960426753 else 0)
        else
          (if x < 3 then
            (if x == 2 then 71775019549655553 else 0)
          else
            (if x == 3 then 1152886320234766368 else 0)))
      else
        (if x < 6 then
          (if x < 5 then
            (if x == 4 then 18446461499221279233 else 0)
          else
            (if x == 5 then 16203968016900161777 else 0))
        else
          (if x < 7 then
            (if x == 6 then 18446742969903022338 else 0)
          else
            (if x == 7 then 18518782971739115793 else 0))))
    else
      (if x < 11 then
        (if x < 9 then
          (if x == 8 then 71775019549655552 else 0)
        else
          (if x < 10 then
            (if x == 9 then 1152903843701334032 else 0)
          else
            (if x == 10 then 18446742969903022337 else 0)))
      else
        (if x < 13 then
          (if x < 12 then
            (if x == 11 then 16208471616259092721 else 0)
          else
            (if x == 12 then 1 else 0))
        else
          (if x < 14 then
            (if x == 13 then 1152903912419758096 else 0)
          else
            (if x == 14 then 18518519093242364416 else 0)))))
  else
    (if x < 22 then
      (if x < 18 then
        (if x < 16 then
          (if x == 15 then 0 else 0)
        else
          (if x < 17 then
            (if x == 16 then 281470681743105 else 0)
          else
            (if x == 17 then 17365896651504349425 else 0)))
      else
        (if x < 20 then
          (if x < 19 then
            (if x == 18 then 18518800563924107520 else 0)
          else
            (if x == 19 then 2310328947665014800 else 0))
        else
          (if x < 21 then
            (if x == 20 then 72057594021085184 else 0)
          else
            (if x == 21 then 17365896720222773489 else 0))))
    else
      (if x < 26 then
        (if x < 24 then
          (if x < 23 then
            (if x == 22 then 18447025544374451969 else 0)
          else
            (if x == 23 then 17592184991728 else 0))
        else
          (if x < 25 then
            (if x == 24 then 72057594021085183 else 0)
          else
            (if x == 25 then 2314832547023945744 else 0)))
      else
        (if x < 28 then
          (if x < 27 then
            (if x == 26 then 72339064702828288 else 0)
          else
            (if x == 27 then 17365914243689341153 else 0))
        else
          (if x < 29 then
            (if x == 28 then 18447025544374451968 else 0)
          else
            (if x == 29 then 1157425103963680768 else 0))))))

def indexOfH (x : ℕ) : ℕ :=
  (if x < 1157425035245256704 then
    (if x < 72057594021085185 then
      (if x < 281470681743104 then
        (if x < 1 then
          (if x == 0 then 15 else 0)
        else
          (if x < 17523466567664 then
            (if x == 1 then 10 else 0)
          else
            (if x == 17523466567664 then 21 else 0)))
      else
        (if x < 72056490231398657 then
          (if x < 4503599358930944 then
            (if x == 281470681743104 then 22 else 0)
          else
            (if x == 4503599358930944 then 23 else 0))
        else
          (if x < 72057594021085184 then
            (if x == 72056490231398657 then 4 else 0)
          else
            (if x == 72057594021085184 then 24 else 0))))
    else
      (if x < 1152903843701334032 then
        (if x < 72339064702828289 then
          (if x == 72057594021085185 then 18 else 0)
        else
          (if x < 144114084252483841 then
            (if x == 72339064702828289 then 28 else 0)
          else
            (if x == 144114084252483841 then 14 else 0)))
      else
        (if x < 1157407443060264976 then
          (if x < 1152921504604749824 then
            (if x == 1152903843701334032 then 3 else 0)
          else
            (if x == 1152921504604749824 then 25 else 0))
        else
          (if x < 1157407511778689040 then
            (if x == 1157407443060264976 then 13 else 0)
          else
            (if x == 1157407511778689040 then 19 else 0)))))
  else
    (if x < 18446461499221279232 then
      (if x < 17361393120863842545 then
        (if x < 17361375528678850817 then
          (if x == 1157425035245256704 then 29 else 0)
        else
          (if x < 17361393052145418481 then
            (if x == 17361375528678850817 then 1 else 0)
          else
            (if x == 17361393052145418481 then 11 else 0)))
      else
        (if x < 17365896720222773489 then
          (if x < 17365879059319357697 then
            (if x == 17361393120863842545 then 17 else 0)
          else
            (if x == 17365879059319357697 then 5 else 0))
        else
          (if x < 18374686479671623680 then
            (if x == 17365896720222773489 then 27 else 0)
          else
            (if x == 18374686479671623680 then 16 else 0))))
    else
      (if x < 18514296964565176577 then
        (if x < 18446742969903022337 then
          (if x < 18446742969903022336 then
            (if x == 18446461499221279232 then 2 else 0)
          else
            (if x == 18446742969903022336 then 12 else 0))
        else
          (if x < 18446744073692708864 then
            (if x == 18446742969903022337 then 6 else 0)
          else
            (if x == 18446744073692708864 then 26 else 0)))
      else
        (if x < 18518783040457539857 then
          (if x < 18518519093242364417 then
            (if x == 18514296964565176577 then 7 else 0)
          else
            (if x == 18518519093242364417 then 8 else 0))
        else
          (if x < 18518800563924107520 then
            (if x == 18518783040457539857 then 9 else 0)
          else
            (if x == 18518800563924107520 then 20 else 0))))))

theorem checked (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i < 30) :
    H i = h i ∧ J i = j i ∧ indexOfH (H i) = i := by
  interval_cases i <;> decide +kernel

def meet (a b : ℕ) : Bool :=
  decide (a ≤ b+12) && decide (b ≤ a+12) && decide (12 ≤ a+b) && decide (a+b ≤ 48)

def beginOK (a b c : ℕ) : Bool :=
  decide (1 ≤ a) && decide (a ≤ b) && decide (a ≤ c) &&
  decide (a+b ≤ 30) && decide (a+c ≤ 30) && meet a b && meet b c

def finishOK (a b c d e : ℕ) : Bool :=
  decide (a ≤ d) && decide (b ≤ e) && decide (a+d ≤ 30) && decide (a+e ≤ 30) &&
  meet c d && meet d e && meet e a

def rem (u v w : ℕ) : ℕ := (u+v+M-w)%M

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def table : List Row :=
  [(3,9,15,15,9),(4,8,14,15,10),(4,12,22,22,12),(5,7,13,15,11),
   (6,6,6,6,6),(6,6,10,12,10),(6,6,12,15,12),(6,6,15,20,15),
   (6,6,16,22,16),(6,10,15,15,10),(6,12,20,20,12),(7,7,7,7,7),
   (8,8,8,8,8),(9,9,9,9,9),(9,13,19,19,13),(10,10,10,10,10),
   (10,10,15,18,15),(10,12,15,15,12),(11,11,11,11,11),
   (12,12,12,12,12),(13,13,13,13,13),(14,14,14,14,14)]

def row (a b c : ℕ) : Option Row :=
  if beginOK a b c then
    let d := indexOfH (rem (H a) (J c) (J b))
    let e := indexOfH (rem (H c) (J a) (J b))
    if finishOK a b c d e && !((H a+H b+H c+H d+H e)%M == 0)
    then some (a,b,c,d,e)
    else none
  else none

def rows (a : ℕ) : List Row :=
  (List.range 30).flatMap fun b => (List.range 30).filterMap (row a b)

theorem calculation : (List.range 16).flatMap rows = table := by
  decide +kernel

theorem classification (a b c d e : ℕ)
    (ha : a ≤ 15) (hb : b < 30) (hc : c < 30)
    (hd : 1 ≤ d ∧ d < 30) (he : 1 ≤ e ∧ e < 30)
    (h₀ : beginOK a b c) (h₁ : finishOK a b c d e)
    (D : H d = rem (H a) (J c) (J b))
    (E : H e = rem (H c) (J a) (J b))
    (R : (H a+H b+H c+H d+H e)%M ≠ 0) :
    (a,b,c,d,e) ∈ table := by
  rw [← calculation]
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc, ?_⟩
  have idd := (checked d hd.1 hd.2).2.2
  have ide := (checked e he.1 he.2).2.2
  simp [row,h₀,← D,← E,idd,ide,h₁,R]

end Pentagon
#print axioms Pentagon.classification
