import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! Finite classification on the sixtieth-root grid. Entries are the
indices of cosine arguments, from 1 through 29. The equal-sine relation
and angle inequalities have already been expressed in these coordinates. -/
namespace SquareGrid
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def M : ℕ := 16^16+16^14+16^2+1-16^10-16^8-16^6

def h (i : ℕ) : ℕ := (16^(i%60)+16^((60-i%60)%60))%M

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
    H i = h i ∧ indexOfH (H i) = i ∧ H i < M := by
  interval_cases i <;> decide +kernel

abbrev Four := ℕ × ℕ × ℕ × ℕ

def iStart (a b c : ℕ) : Bool :=
  decide (1 ≤ a) && decide (a < c) && decide (c < b) &&
  decide (a+b < 30) && decide (15 ≤ a+c)

def iEnd (b c d : ℕ) : Bool :=
  decide (c ≤ d) && decide (d < b) && decide (c+d < 30)

def row (a b c : ℕ) : Option Four :=
  if iStart a b c then
    let d := indexOfH ((H a+H b+M-H c)%M)
    if iEnd b c d then some (a,b,c,d) else none
  else none

def rows (a : ℕ) : List Four :=
  (List.range 30).flatMap fun b => (List.range 30).filterMap (row a b)

def table : List Four :=
  [(3,23,13,15),(4,20,12,14),(4,24,14,15),(6,15,10,12),(6,18,10,15),(6,20,12,15)]

theorem calculation : (List.range 15).flatMap rows = table := by
  decide +kernel

def Realizable (a b c d : ℕ) : Prop :=
    1 ≤ a ∧ a < c ∧ c ≤ d ∧ d < b ∧ a+b < 30 ∧ c+d < 30 ∧ 15 ≤ a+c ∧
    h d = (h a+h b+M-h c)%M

theorem exact (a b c d : ℕ) :
    Realizable a b c d ↔ (a,b,c,d) ∈ table := by
  constructor
  · rintro ⟨ha,hac,hcd,hdb,hab,hs,hu,he⟩
    have ia := checked a ha (by omega)
    have ib := checked b (by omega) (by omega)
    have ic := checked c (by omega) (by omega)
    have idd := checked d (by omega) (by omega)
    have ini : iStart a b c := by
      simp [iStart,ha,hac,hab,hu]; omega
    have fin : iEnd b c d := by simp [iEnd,hcd,hdb,hs]
    rw [← calculation]
    refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr (by omega), ?_⟩
    simp only [row,ini,if_true,ia.1,ib.1,ic.1,← he,← idd.1,idd.2.1,fin]
  · intro Ht
    simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at Ht
    rcases Ht with h|h|h|h|h|h
    all_goals
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      unfold Realizable
      decide +kernel

end SquareGrid
#print axioms SquareGrid.exact
