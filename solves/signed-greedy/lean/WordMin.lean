import WordBridge

namespace SignedGreedy

/-- The final occurrence of the special letter is the only one in
its copy not followed by that same letter exactly q steps later. -/
theorem word_min {w : List ℕ} {q copies : ℕ} {a : ℕ → ℤ}
    (hw : 0 < w.length)
    (letter : ∀ n, gap a n = (w[n%w.length]'(Nat.mod_lt n hw) : ℤ))
    (loc : ∀ i (hi : i < w.length), w[i] = q ↔ ∃ k < copies, i+1 = (k+1)*q)
    (hc : 0 < copies) (hq : 0 < q) (hl : copies*q < w.length) :
    IsLeast {p : ℕ | 0 < p ∧ ∀ n, gap a (n+p) = gap a n} w.length := by
  have criterion (i : ℕ) :
      gap a i = (q : ℤ) ↔ ∃ k < copies, i%w.length+1 = (k+1)*q := by
    rw [letter, Nat.cast_inj, loc]
  constructor
  · refine ⟨hw, ?_⟩
    intro n
    simp [letter]
  rintro p ⟨hp, per⟩
  by_contra! small
  let n := copies*q - 1
  have qle : q ≤ copies*q := by
    simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ copies from hc)
  have en : n+1 = copies*q := by unfold n; omega
  have last : gap a n = (q : ℤ) := by
    rw [criterion, Nat.mod_eq_of_lt (show n < w.length by omega)]
    refine ⟨copies-1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hc, en]
  have stop : gap a (n+q) ≠ (q : ℤ) := by
    intro h
    obtain ⟨k, hk, he⟩ := (criterion _).1 h
    rcases Nat.lt_or_ge (n+q) w.length with lt|ge
    · rw [Nat.mod_eq_of_lt lt] at he
      have := Nat.mul_le_mul_right q (show k+1 ≤ copies from hk)
      omega
    · rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at he
      rw [Nat.add_mul, one_mul] at he
      omega
  obtain ⟨k, hk, he⟩ := (criterion (n+p)).1 ((per n).trans last)
  have wrap : w.length ≤ n+p := by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at he
    have := Nat.mul_le_mul_right q (show k+1 ≤ copies from hk)
    omega
  rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt (by omega)] at he
  have earlier : k+1 < copies := by
    by_contra! ge
    have := Nat.mul_le_mul_right q ge
    omega
  have le := Nat.mul_le_mul_right q (show k+1+1 ≤ copies from earlier)
  rw [Nat.add_mul (k+1), one_mul] at le
  apply stop
  rw [← per (n+q), criterion]
  refine ⟨k+1, earlier, ?_⟩
  rw [Nat.mod_eq_sub_mod (show w.length ≤ n+q+p by omega), Nat.mod_eq_of_lt (by omega),
    Nat.add_mul (k+1), one_mul]
  omega

end SignedGreedy
