import SeventhStreams

namespace Seventh

def record (h : ℕ) : Prop := ∀ i : ℕ, 1 ≤ i → i < h → term i < term h

private theorem isolated (n : ℕ) (e : high (n+1) = true) : high n = false := by
  have check : ∀ i : Fin 30, high (i.val+1) = true → high i.val = false := by
    decide +kernel
  let r : Fin 30 := ⟨n%30, by omega⟩
  have a : (r.val+1)%30 = (n+1)%30 := by dsimp [r]; omega
  have b : r.val%30 = n%30 := by dsimp [r]; omega
  have u := check r
  simp only [high, a, b] at e u ⊢
  exact u e

theorem upper_record (h : ℕ) (e : high h = true) : record h := by
  intro i hi lo
  by_cases b : high i = true
  · exact increasing i h hi lo (e.trans b.symm)
  · obtain ⟨n, rfl⟩ : ∃ n, h = n+1 := ⟨h-1, by omega⟩
    have isLow := isolated n e
    have c : descent n = false := by
      unfold descent
      split
      · by_contra! he
        simp only [Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at he
        rcases he with ((rfl | rfl) | rfl) | rfl <;> revert isLow <;> decide
      · exact isLow
    have up := every_step n (by omega)
    simp only [ordered, c, Bool.false_eq_true, if_false] at up
    by_cases eqn : i = n
    · rwa [eqn]
    · exact (increasing i n hi (by omega) (isLow.trans (Bool.eq_false_iff.mpr b).symm)).trans up

/-- Displacement from a low position back to the nearest high position. -/
def gap (h : ℕ) :=
  let r := h % 30
  if r = 0 then 9 else if r < 5 then r-1 else if r < 11 then r-5
    else if r < 15 then r-11 else if r < 21 then r-15 else r-21

def lateTest (r : ℕ) : Bool :=
  let h := 2101+r
  high h || decide (0 < gap h ∧ gap h ≤ 9 ∧ below (ray h) (ray (h - gap h)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 25000000 in
theorem lateTable : (List.range 300).all lateTest = true := by
  decide +kernel

theorem records_from (h : ℕ) (hh : 2101 ≤ h) : record h ↔ high h = true := by
  refine ⟨?_, upper_record h⟩
  intro a
  obtain ⟨r, n, hr, rfl⟩ : ∃ r n, r < 300 ∧ h = 2101+r+300*n :=
    ⟨(h-2101)%300, (h-2101)/300, by omega, by omega⟩
  have eq : high (2101+r+300*n) = high (2101+r) := by
    simp only [high, show (2101+r+300*n)%30 = (2101+r)%30 by omega]
  rw [eq]
  have u := List.all_eq_true.mp lateTable r (List.mem_range.mpr hr)
  simp only [lateTest, Bool.or_eq_true, decide_eq_true_eq] at u
  rcases u with ok | ⟨pos, b, lt⟩
  · exact ok
  · have v := a (2101+r-gap (2101+r)+300*n) (by omega) (by omega)
    rw [along _ n (by omega), along _ n (by omega)] at v
    exact False.elim (not_lt_of_ge (below_sound lt n).le v)

theorem last_low : record 2100 ∧ high 2100 = false := by
  refine ⟨?_, by decide⟩
  intro i hi hj
  by_cases e : high i = true
  · have win : term 2091 < term 2100 := by decide +kernel
    have p : i ≤ 2091 := by
      by_contra! hn
      interval_cases i <;> revert e <;> decide
    rcases p.eq_or_lt with he | he
    · rwa [he]
    · exact (increasing i 2091 hi he (by rw [e]; decide)).trans win
  · exact increasing i 2100 hi hj (by rw [Bool.eq_false_iff.mpr e]; decide)

theorem record_start_sharp (b : ℕ) (h : ∀ j, b ≤ j → (record j ↔ high j = true)) :
    2101 ≤ b := by
  by_contra! hb
  have bad := (h 2100 (by omega)).mp last_low.1
  rw [last_low.2] at bad
  contradiction

#print axioms Seventh.upper_record
#print axioms Seventh.records_from
#print axioms Seventh.last_low
#print axioms Seventh.record_start_sharp

end Seventh
