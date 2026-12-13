import SeventhDescent

namespace Seventh

/-- The two lists are indexed by the limiting leading coefficient. -/
def jump (h : ℕ) : ℕ :=
  if high h then
    if h % 30 = 21 then 10 else if h % 30 = 1 ∨ h % 30 = 11 then 4 else 6
  else if high (h+1) then 2 else 1

private theorem jump_bounds (h : ℕ) : 0 < jump h ∧ jump h ≤ 10 := by
  unfold jump
  split_ifs <;> omega

private theorem same_class {x y : ℕ} (he : x % 30 = y % 30) : high x = high y := by
  simp only [high, he]

private theorem same_jump {x y : ℕ} (he : x % 30 = y % 30) : jump x = jump y := by
  have u := same_class he
  have v : high (x+1) = high (y+1) := same_class (by omega)
  unfold jump
  rw [u, v, he]

private theorem jump_test : ∀ r : Fin 30,
    high (r.val + jump r.val) = high r.val ∧
    ∀ k : Fin 11, 0 < k.val → high (r.val+k.val) = high r.val → jump r.val ≤ k.val := by
  decide +kernel

private theorem jump_color (h : ℕ) : high (h+jump h) = high h := by
  let r : Fin 30 := ⟨h%30, by omega⟩
  have e : h%30 = r.val%30 := by dsimp [r]; omega
  rw [same_jump e, same_class e, ← (jump_test r).1]
  apply same_class
  omega

private theorem jump_first (h k : ℕ) (hp : 0 < k)
    (same : high (h+k) = high h) : jump h ≤ k := by
  by_cases a : 10 ≤ k
  · exact (jump_bounds h).2.trans a
  let r : Fin 30 := ⟨h%30, by omega⟩
  have e : h%30 = r.val%30 := by dsimp [r]; omega
  rw [same_jump e]
  apply (jump_test r).2 ⟨k, by omega⟩ hp
  change high (r.val+k) = high r.val
  rw [← same_class e, ← same]
  apply same_class
  omega

private theorem jump_period (h n : ℕ) : jump (h+300*n) = jump h :=
  same_jump (by omega)

def Row.atOffset (p : Row) (k : ℤ) : Row :=
  ⟨p.value k,
   p.b + k*(2*p.c + k*(3*p.d + k*(4*p.e + k*(5*p.f + k*6*p.g)))),
   p.c + k*(3*p.d + k*(6*p.e + k*(10*p.f + k*15*p.g))),
   p.d + k*(4*p.e + k*(10*p.f + k*20*p.g)),
   p.e + k*(5*p.f + k*15*p.g), p.f + k*6*p.g, p.g⟩

theorem Row.atOffset_value (p : Row) (k n : ℤ) :
    (p.atOffset k).value n = p.value (k+n) := by
  simp only [atOffset, value]
  ring

def ray (h : ℕ) := (row (h % 300)).atOffset ↑(h / 300)

theorem along (b n : ℕ) (hb : 92 ≤ b) :
    term (b + 300*n) = (ray b).value n := by
  have u : (b+300*n)%300 = b%300 := by omega
  have v : (b+300*n)/300 = b/300 + n := by omega
  simp only [term, if_neg (show ¬b+300*n < 92 by omega), raw, u, v, ray,
    Row.atOffset_value, Nat.cast_add]

def colorTest (r : ℕ) : Bool :=
  let h := 92+r
  decide (below (ray h) (ray (h + jump h)))

set_option maxRecDepth 5000
set_option maxHeartbeats 18000000 in
theorem colorTable : (List.range 300).all colorTest = true := by
  decide +kernel

theorem initialTable :
    (List.range 91).all (fun r =>
      decide (term (r+1) < term (r+1+jump (r+1)))) = true := by
  decide +kernel

private theorem next_larger (h : ℕ) (hpos : 1 ≤ h) :
    term h < term (h + jump h) := by
  by_cases he : h < 92
  · obtain ⟨r, rfl⟩ : ∃ r, h = r+1 := ⟨h-1, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp initialTable r (List.mem_range.mpr (by omega)))
  obtain ⟨r, n, hr, rfl⟩ : ∃ r n, r < 300 ∧ h = 92+r+300*n :=
    ⟨(h-92)%300, (h-92)/300, by omega, by omega⟩
  have m := List.all_eq_true.mp colorTable r (List.mem_range.mpr hr)
  simp only [colorTest, decide_eq_true_eq] at m
  rw [jump_period, add_right_comm (92+r) (300*n), along _ n (by omega), along _ n (by omega)]
  exact below_sound m n

/-- Within either of the two leading classes, all values increase strictly. -/
theorem increasing (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (he : high j = high i) :
    term i < term j := by
  have h₁ : high (i + (j-i)) = high i := by rwa [Nat.add_sub_of_le hij.le]
  have h₂ := jump_first i (j-i) (by omega) h₁
  have h₃ := (jump_bounds i).1
  have a := next_larger i hi
  by_cases b : i + jump i = j
  · rwa [← b]
  · exact a.trans (increasing (i + jump i) j (by omega) (by omega)
      (he.trans (jump_color i).symm))
termination_by j-i
decreasing_by omega

/-- Among three positions, two lie in the same increasing list. -/
theorem avoids_three (i j k : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) :
    ¬ (term k ≤ term j ∧ term j ≤ term i) := by
  rintro ⟨a, b⟩
  have c : high j ≠ high i := fun e => (not_lt_of_ge b) (increasing i j hi hij e)
  have d : high k ≠ high j := fun e => (not_lt_of_ge a) (increasing j k (by omega) hjk e)
  have e : high k = high i := by
    cases h : high i <;> cases l : high j <;> cases m : high k <;> simp_all
  exact (not_lt_of_ge (a.trans b)) (increasing i k hi (hij.trans hjk) e)

#print axioms Seventh.increasing
#print axioms Seventh.avoids_three

end Seventh
