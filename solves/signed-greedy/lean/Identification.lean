import Recognition

/-!
The same observations can recover the coefficients when the length is
specified. For the near match 16 choices suffice, for our example 37.
We give a second infinite greedy sequence in each case to witness sharpness.
-/
namespace SignedGreedy.Recovery

def vector (r : Rule) := (List.range r.h).map r.c ++ [r.u]

theorem recover_five {r : Rule} {a : ℕ → ℤ} (g : Greedy r a)
    (hs : r.total = 1) (len : r.h = 4) (agree : ∀ i < 16, a i = sample i) :
    vector r = [1,-8,18,-17,7] := by
  have fit := observed g hs (by omega) agree
  rw [len] at fit
  have e := identifies4 fit
  simp [target4,Form.val,coeffs] at e
  simp [Rule.total,len,Finset.sum_range_succ] at hs
  unfold vector
  rw [len]
  change [r.c 0,r.c 1,r.c 2,r.c 3,r.u] = _
  simp only [List.cons.injEq,and_true]
  omega

theorem recover_six {r : Rule} {a : ℕ → ℤ} (g : Greedy r a)
    (hs : r.total = 1) (len : r.h = 5) (agree : ∀ i < 37, a i = data i) :
    vector r = [-15,13,2,16,-12,-3] := by
  have fit := observed g hs (by omega) agree
  rw [len] at fit
  have e := identifies5 fit
  simp [target5,Form.val,coeffs] at e
  simp [Rule.total,len,Finset.sum_range_succ] at hs
  unfold vector
  rw [len]
  change [r.c 0,r.c 1,r.c 2,r.c 3,r.c 4,r.u] = _
  simp only [List.cons.injEq,and_true]
  omega

def alternateFive : Rule where
  h := 4
  c := fun i => match i with
    | 0 => -5
    | 1 => 10
    | 2 => 10
    | _ => -25
  u := 11
  width := by decide
  last := by decide

def alternateSix : Rule where
  h := 5
  c := fun i => match i with
    | 0 => 58
    | 1 => -60
    | 2 => 2
    | 3 => -57
    | _ => 61
  u := -3
  width := by decide
  last := by decide

def otherFive (i : ℕ) : ℤ := if i = 15 then 24 else sample i
def otherSix (i : ℕ) : ℤ := if i = 36 then 68 else data i

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem data_trace {a : ℕ → ℤ} (g : Greedy Six.rule a) :
    ∀ i < 37, a i = data i :=
  fun i hi => prefix_correct (f := data) (n := 36) g (by decide +kernel) i (by omega)

/-- The listed alternative generates the same first 15 choices, then chooses 24. -/
theorem five_sharp : ∃ a b, Greedy mimic a ∧ Greedy alternateFive b ∧
    mimic.total = 1 ∧ alternateFive.total = 1 ∧
    vector mimic = [1,-8,18,-17,7] ∧ vector alternateFive = [-5,10,10,-25,11] ∧
    (∀ i < 15, a i = b i) ∧ a 15 = 25 ∧ b 15 = 24 := by
  obtain ⟨a,ga⟩ := exists_greedy (r := mimic) (by decide)
  obtain ⟨b,gb⟩ := exists_greedy (r := alternateFive) (by decide)
  have x := (five_trace ga).1
  have y := prefix_correct (f := otherFive) (n := 15) gb (by decide +kernel)
  refine ⟨a,b,ga,gb,by decide,by decide,by decide,by decide,?_,x 15 (by decide),y 15 le_rfl⟩
  intro i hi
  rw [x _ (by omega),y _ (by omega),otherFive,if_neg (by omega)]

/-- A second six-term rule agrees through the 36th term, then chooses 68. -/
theorem six_sharp : ∃ a b, Greedy Six.rule a ∧ Greedy alternateSix b ∧
    Six.rule.total = 1 ∧ alternateSix.total = 1 ∧
    vector Six.rule = [-15,13,2,16,-12,-3] ∧ vector alternateSix = [58,-60,2,-57,61,-3] ∧
    (∀ i < 36, a i = b i) ∧ a 36 = 65 ∧ b 36 = 68 := by
  obtain ⟨a,ga⟩ := exists_greedy (r := Six.rule) (by decide)
  obtain ⟨b,gb⟩ := exists_greedy (r := alternateSix) (by decide)
  have x := data_trace ga
  have y := prefix_correct (f := otherSix) (n := 36) gb (by decide +kernel)
  refine ⟨a,b,ga,gb,by decide,by decide,by decide,by decide,?_,x 36 (by decide),y 36 le_rfl⟩
  intro i hi
  rw [x _ (by omega),y _ (by omega),otherSix,if_neg (by omega)]

end SignedGreedy.Recovery
