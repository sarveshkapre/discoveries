import Rule

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

/-- A nonzero last coefficient makes the map from trials to new values injective.
The self-hit set has size at most one since this is a surviving run. -/
theorem coarse (g : Greedy r a) (n : ℕ) : gap a n ≤ 2*(n : ℤ)+4 := by
  let w := Ioo (a n) (a (n+1))
  let f := r.mark a (n+1-r.h)
  let old := (range (n+1)).image (r.old a)
  let past := (range (n+1)).image a
  let bad := w.filter fun x => f x ∈ past
  let self := w.filter fun x => r.h ≤ n+1 ∧ f x = x
  have cnt : bad.card ≤ n+1 := by
    have le : bad.card ≤ past.card := by
      apply card_le_card_of_injOn f
      · exact fun x hx => (mem_filter.mp hx).2
      · intro x _ y _ eq
        simp only [f, Rule.mark, add_right_inj] at eq
        exact mul_left_cancel₀ r.last eq
    exact le.trans (card_image_le.trans (card_range _).le)
  have one : self.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hw, ex⟩ := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2.2
    simp only [f, Rule.mark] at ex ey
    by_cases u : r.u = 1
    · exfalso
      apply ((g.ok n).2 hw).1
      unfold Rule.mark; rw [u, one_mul]
      rw [u, one_mul] at ex
      omega
    · apply mul_left_cancel₀ (sub_ne_zero.mpr u)
      linarith
  have sub : w ⊆ (old ∪ bad) ∪ self := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_Ioo.mp hx
    by_contra notin
    simp only [mem_union, not_or] at notin
    apply (not_le_of_gt hr)
    apply g.least n x hl
    refine ⟨?_, fun hw => ⟨?_, ?_⟩⟩
    · intro i hi eq
      exact notin.1.1 (mem_image.mpr ⟨i, mem_range.mpr (by omega), eq⟩)
    · intro eq
      exact notin.2 (mem_filter.mpr ⟨hx, hw, eq⟩)
    · intro j hj eq
      exact notin.1.2 (mem_filter.mpr ⟨hx, mem_image.mpr ⟨j, mem_range.mpr (by omega), eq.symm⟩⟩)
  have co : old.card ≤ n+1 := card_image_le.trans (card_range _).le
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  have c2 := card_union_le old bad
  unfold w at c1
  rw [Int.card_Ioo] at c1
  unfold gap
  omega

/-- A long enough infinite run must have a locally quiet prefix.
Otherwise the last h gaps exceed a fixed fraction of the current value
at every step. The coarse linear bound on a single gap rules this out. -/
theorem quiet (g : Greedy r a) (N : ℕ) (d : ℤ) (hd : 1 ≤ d) :
    ∃ n ≥ N, r.h ≤ n ∧ d * (a n-a (n-r.h)) ≤ a n := by
  by_contra! bad
  let h := r.h
  have ph : 0 < (h : ℤ) := Int.ofNat_lt.mpr r.width
  let B : ℤ := d*h*6
  have bp : 0 < B := by unfold B; exact Int.mul_pos (Int.mul_pos hd ph) (by decide)
  have lin (n : ℕ) (hn : N ≤ n) (hh : h ≤ n) : a n ≤ B*(n+1 : ℤ) := by
    have up : ∀ i, i < n → gap a i ≤ 6*((n : ℤ)+1) := by
      intro i hi; have := coarse g i; omega
    have sp := upper_span up (n-h) h (by omega)
    rw [Nat.sub_add_cancel hh] at sp
    have strict := bad n hn hh
    have := Int.mul_le_mul_of_nonneg_left sp (by omega : 0 ≤ d)
    change a n < d * (a n-a (n-h)) at strict
    unfold B; linarith
  let L := 3*B
  let b := N+h+(d*L*h).toNat+1
  have grow (n : ℕ) (hn : b ≤ n) : L*((n : ℤ)-b) ≤ a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have lower := g.lower n
      have huge : d*L*h ≤ (n : ℤ) := by unfold b at hn; omega
      by_cases small : n < b+h
      · have pos : 0 < L := by unfold L; omega
        have lt := Int.mul_le_mul_of_nonneg_left (by omega : (n : ℤ)-b ≤ h) pos.le
        have := Int.mul_le_mul_of_nonneg_right hd (Int.mul_pos pos ph).le
        linarith
      · have hh : h ≤ n := by omega
        have prior := ih (n-h) (by omega) (by omega)
        rw [Int.natCast_sub hh] at prior
        have strict := bad n (by unfold b at hn; omega) hh
        change a n < d * (a n-a (n-h)) at strict
        have step : L*h ≤ a n-a (n-h) := by
          apply Int.le_of_mul_le_mul_left _ (by omega : 0 < d)
          rw [← mul_assoc]; omega
        linarith
  have top := lin (2*b+1) (by unfold b; omega) (by unfold b; omega)
  have bot := grow (2*b+1) (by omega)
  unfold L at bot
  push_cast at top bot
  linarith [Int.mul_nonneg bp.le (Int.natCast_nonneg b)]

end SignedGreedy
