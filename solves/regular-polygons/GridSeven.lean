import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-! All normalized noncentral support tuples for 7 sides on
the 84th-root grid, checked via the residue recurrence in the paper.
A zero return from indexOfH indicates an impossible next angle. -/
namespace GridSeven
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

def M : ℕ := 32^24+32^22+32^12+32^2+32^0-32^18-32^16-32^8-32^6
def h (i : ℕ) : ℕ := (32^i+32^(84-i))%M

def H (x : ℕ) : ℕ :=
  (if x < 21 then
    (if x < 11 then
      (if x < 6 then
        (if x < 3 then
          (if x < 2 then
            (if x == 1 then 1288947129111638096613275647300600833 else 0)
          else
            (if x == 2 then 1329226726896376787132440511278745600 else 0))
        else
          (if x < 4 then
            (if x == 3 then 41538335215511774597888765977493536 else 0)
          else
            (if x < 5 then
              (if x == 4 then 1298072975484742956184023937844225 else 0)
            else
              (if x == 5 then 1288987693892121994830656398082180097 else 0))))
      else
        (if x < 8 then
          (if x < 7 then
            (if x == 6 then 1329227994545766908951733660813362177 else 0)
          else
            (if x == 7 then 1330485503941193312518017358527202305 else 0))
        else
          (if x < 9 then
            (if x == 8 then 1330524801109800387629464788192461825 else 0)
          else
            (if x < 10 then
              (if x == 9 then 1330526029146319358726731571943965697 else 0)
            else
              (if x == 10 then 1330526067522460576574610809319064577 else 0)))))
    else
      (if x < 16 then
        (if x < 13 then
          (if x < 12 then
            (if x == 11 then 1330526068721714989667225847738696705 else 0)
          else
            (if x == 12 then 1330526068759191691192172059742439425 else 0))
        else
          (if x < 14 then
            (if x == 13 then 1330526068760362873820490374567691297 else 0)
          else
            (if x < 15 then
              (if x == 14 then 1 else 0)
            else
              (if x == 15 then 1288947129111675838651650457043207137 else 0))))
      else
        (if x < 18 then
          (if x < 17 then
            (if x == 16 then 1329226726897585711799133635846603776 else 0)
          else
            (if x == 17 then 41538335254197400789528102549094432 else 0))
        else
          (if x < 19 then
            (if x == 18 then 1298074213424782240438398929077249 else 0)
          else
            (if x < 20 then
              (if x == 19 then 1288987733506203251962790010448512001 else 0)
            else
              (if x == 20 then 1329229262196367137181134056931197953 else 0))))))
  else
    (if x < 31 then
      (if x < 26 then
        (if x < 23 then
          (if x < 22 then
            (if x == 21 then 0 else 0)
          else
            (if x == 22 then 1296806564033478677731127379099648 else 0))
        else
          (if x < 24 then
            (if x == 23 then 41538335254197363896075173861785600 else 0)
          else
            (if x < 25 then
              (if x == 24 then 1329227994546975833618426785381220352 else 0)
            else
              (if x == 25 then 1288987733506203215069337081761203169 else 0))))
      else
        (if x < 28 then
          (if x < 27 then
            (if x == 26 then 1299341862814904059731548463693825 else 0)
          else
            (if x == 27 then 41578939648724777207214727267090464 else 0))
        else
          (if x < 29 then
            (if x == 28 then 1330526068760400615858865184310297600 else 0)
          else
            (if x < 30 then
              (if x == 29 then 37742038374809742606304 else 0)
            else
              (if x == 30 then 1208924666693124567858176 else 0)))))
    else
      (if x < 36 then
        (if x < 33 then
          (if x < 32 then
            (if x == 31 then 38685626191639336571600896 else 0)
          else
            (if x == 32 then 1237940039284254374991233024 else 0))
        else
          (if x < 34 then
            (if x == 33 then 39614081257132133612366331904 else 0)
          else
            (if x < 35 then
              (if x == 34 then 1267650600228229400396117835776 else 0)
            else
              (if x == 35 then 40564819207303340847825783095296 else 0))))
      else
        (if x < 39 then
          (if x < 37 then
            (if x == 36 then 1298074214633706907131523496935424 else 0)
          else
            (if x < 38 then
              (if x == 37 then 41538374868278621028208786228117504 else 0)
            else
              (if x == 38 then 1329227995784915872902681160372453376 else 0)))
        else
          (if x < 40 then
            (if x == 39 then 1288987733544888841260976418332804065 else 0)
          else
            (if x < 41 then
              (if x == 40 then 1299341864023828726424673031552001 else 0)
            else
              (if x == 41 then 41578939648762519245589537009696768 else 0)))))))

def indexOfH (x : ℕ) : ℕ :=
  (if x < 41578939648762519245589537009696768 then
    (if x < 1298072975484742956184023937844225 then
      (if x < 1237940039284254374991233024 then
        (if x < 37742038374809742606304 then
          (if x < 1 then
            (if x == 0 then 21 else 0)
          else
            (if x == 1 then 14 else 0))
        else
          (if x < 1208924666693124567858176 then
            (if x == 37742038374809742606304 then 29 else 0)
          else
            (if x < 38685626191639336571600896 then
              (if x == 1208924666693124567858176 then 30 else 0)
            else
              (if x == 38685626191639336571600896 then 31 else 0))))
      else
        (if x < 1267650600228229400396117835776 then
          (if x < 39614081257132133612366331904 then
            (if x == 1237940039284254374991233024 then 32 else 0)
          else
            (if x == 39614081257132133612366331904 then 33 else 0))
        else
          (if x < 40564819207303340847825783095296 then
            (if x == 1267650600228229400396117835776 then 34 else 0)
          else
            (if x < 1296806564033478677731127379099648 then
              (if x == 40564819207303340847825783095296 then 35 else 0)
            else
              (if x == 1296806564033478677731127379099648 then 22 else 0)))))
    else
      (if x < 41538335215511774597888765977493536 then
        (if x < 1298074214633706907131523496935424 then
          (if x < 1298074213424782240438398929077249 then
            (if x == 1298072975484742956184023937844225 then 4 else 0)
          else
            (if x == 1298074213424782240438398929077249 then 18 else 0))
        else
          (if x < 1299341862814904059731548463693825 then
            (if x == 1298074214633706907131523496935424 then 36 else 0)
          else
            (if x < 1299341864023828726424673031552001 then
              (if x == 1299341862814904059731548463693825 then 26 else 0)
            else
              (if x == 1299341864023828726424673031552001 then 40 else 0))))
      else
        (if x < 41538335254197400789528102549094432 then
          (if x < 41538335254197363896075173861785600 then
            (if x == 41538335215511774597888765977493536 then 3 else 0)
          else
            (if x == 41538335254197363896075173861785600 then 23 else 0))
        else
          (if x < 41538374868278621028208786228117504 then
            (if x == 41538335254197400789528102549094432 then 17 else 0)
          else
            (if x < 41578939648724777207214727267090464 then
              (if x == 41538374868278621028208786228117504 then 37 else 0)
            else
              (if x == 41578939648724777207214727267090464 then 27 else 0))))))
  else
    (if x < 1329227994546975833618426785381220352 then
      (if x < 1288987733506203251962790010448512001 then
        (if x < 1288947129111675838651650457043207137 then
          (if x < 1288947129111638096613275647300600833 then
            (if x == 41578939648762519245589537009696768 then 41 else 0)
          else
            (if x == 1288947129111638096613275647300600833 then 1 else 0))
        else
          (if x < 1288987693892121994830656398082180097 then
            (if x == 1288947129111675838651650457043207137 then 15 else 0)
          else
            (if x < 1288987733506203215069337081761203169 then
              (if x == 1288987693892121994830656398082180097 then 5 else 0)
            else
              (if x == 1288987733506203215069337081761203169 then 25 else 0))))
      else
        (if x < 1329226726896376787132440511278745600 then
          (if x < 1288987733544888841260976418332804065 then
            (if x == 1288987733506203251962790010448512001 then 19 else 0)
          else
            (if x == 1288987733544888841260976418332804065 then 39 else 0))
        else
          (if x < 1329226726897585711799133635846603776 then
            (if x == 1329226726896376787132440511278745600 then 2 else 0)
          else
            (if x < 1329227994545766908951733660813362177 then
              (if x == 1329226726897585711799133635846603776 then 16 else 0)
            else
              (if x == 1329227994545766908951733660813362177 then 6 else 0)))))
    else
      (if x < 1330526029146319358726731571943965697 then
        (if x < 1329229262196367137181134056931197953 then
          (if x < 1329227995784915872902681160372453376 then
            (if x == 1329227994546975833618426785381220352 then 24 else 0)
          else
            (if x == 1329227995784915872902681160372453376 then 38 else 0))
        else
          (if x < 1330485503941193312518017358527202305 then
            (if x == 1329229262196367137181134056931197953 then 20 else 0)
          else
            (if x < 1330524801109800387629464788192461825 then
              (if x == 1330485503941193312518017358527202305 then 7 else 0)
            else
              (if x == 1330524801109800387629464788192461825 then 8 else 0))))
      else
        (if x < 1330526068759191691192172059742439425 then
          (if x < 1330526067522460576574610809319064577 then
            (if x == 1330526029146319358726731571943965697 then 9 else 0)
          else
            (if x < 1330526068721714989667225847738696705 then
              (if x == 1330526067522460576574610809319064577 then 10 else 0)
            else
              (if x == 1330526068721714989667225847738696705 then 11 else 0)))
        else
          (if x < 1330526068760362873820490374567691297 then
            (if x == 1330526068759191691192172059742439425 then 12 else 0)
          else
            (if x < 1330526068760400615858865184310297600 then
              (if x == 1330526068760362873820490374567691297 then 13 else 0)
            else
              (if x == 1330526068760400615858865184310297600 then 28 else 0)))))))

theorem checked (i : ℕ) (h₀ : 1 ≤ i) (h₁ : i < 42) :
    H i = h i ∧ indexOfH (H i) = i := by
  interval_cases i <;> decide +kernel

def rem (a b c : ℕ) : ℕ := (H a+(1+H 12)*(H c+M-H b))%M

def meet (a b : ℕ) : Bool :=
  decide (a ≤ b+12) && decide (b ≤ a+12) && decide (12 ≤ a+b) && decide (a+b ≤ 72)

def start (a b c : ℕ) : Bool :=
  decide (1 ≤ a) &&
  decide (a ≤ b) &&
  decide (a ≤ c) &&
  decide (a+b ≤ 42) &&
  decide (a+c ≤ 42) &&
  meet a b &&
  meet b c

def finish (a b c d e f g : ℕ) : Bool :=
  decide (b ≤ g) && meet g a &&
  (!(a == b) || !(a == c) || !(a == d) || !(a == e) || !(a == f) || !(a == g)) &&
  !((H a+H b+H c+H d+H e+H f+H g)%M == 0)

def row (a b c : ℕ) : Option (List ℕ) :=
  if start a b c then
    let d := indexOfH (rem a b c)
    if decide (a ≤ d) && decide (a+d ≤ 42) && meet c d then
      let e := indexOfH (rem b c d)
      if decide (a ≤ e) && decide (a+e ≤ 42) && meet d e then
        let f := indexOfH (rem c d e)
        if decide (a ≤ f) && decide (a+f ≤ 42) && meet e f then
          let g := indexOfH (rem d e f)
          if decide (a ≤ g) && decide (a+g ≤ 42) && meet f g then
            if finish a b c d e f g then some [a,b,c,d,e,f,g] else none
          else none
        else none
      else none
    else none
  else none

def rows (a : ℕ) : List (List ℕ) :=
  (List.range 42).flatMap fun b => (List.range 42).filterMap (row a b)

def table : List (List ℕ) :=
  [[6,6,14,21,24,21,14],[6,12,21,28,28,21,12],[12,14,18,21,21,18,14]]

theorem calculation : (List.range 22).flatMap rows = table := by
  decide +kernel

theorem classification (a b c d e f g : ℕ)
    (ha : a ≤ 21) (hb : b < 42) (hc : c < 42)
    (hd : 1 ≤ d ∧ d < 42)
    (he : 1 ≤ e ∧ e < 42)
    (hf : 1 ≤ f ∧ f < 42)
    (hg : 1 ≤ g ∧ g < 42)
    (hs : start a b c) (hfin : finish a b c d e f g)
    (testd : (decide (a ≤ d) && decide (a+d ≤ 42) && meet c d) = true)
    (teste : (decide (a ≤ e) && decide (a+e ≤ 42) && meet d e) = true)
    (testf : (decide (a ≤ f) && decide (a+f ≤ 42) && meet e f) = true)
    (testg : (decide (a ≤ g) && decide (a+g ≤ 42) && meet f g) = true)
    (rd : H d = rem a b c)
    (re : H e = rem b c d)
    (rf : H f = rem c d e)
    (rg : H g = rem d e f) :
    [a,b,c,d,e,f,g] ∈ table := by
  rw [← calculation]
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc, ?_⟩
  have invd := (checked d hd.1 hd.2).2
  have inve := (checked e he.1 he.2).2
  have invf := (checked f hf.1 hf.2).2
  have invg := (checked g hg.1 hg.2).2
  simp only [row,hs,hfin,← rd,invd,testd,← re,inve,teste,← rf,invf,testf,← rg,invg,testg,if_true]

end GridSeven
#print axioms GridSeven.classification
