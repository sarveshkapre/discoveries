import Linear

/-!
# Carry-free arithmetic for 53 coefficients

Each base-2^32 digit is one coefficient. A row has four secret digits followed by
49 pad digits. The kernel checks a single natural-number identity for each row.
The bounds below exclude carries on both sides before reduction modulo 67.
-/

open Finset

namespace Seven

def radix : ℕ := 2^32

def digit (x i : ℕ) : ℕ := (x / radix^i) % radix

def mask (b : ℕ) := ((radix^53-1)/(radix-1)) * b

def clean (x b : ℕ) := (x &&& mask b) == x

theorem clean_le (x b : ℕ) (h : clean x b = true) (i : ℕ)
    (hb : digit (mask b) i = b) : digit x i ≤ b := by
  have andeq (u v : ℕ) : digit (u &&& v) i = digit u i &&& digit v i := by
    simp only [digit, radix, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  have e := andeq x (mask b)
  rw [show x &&& mask b = x from eq_of_beq h, hb] at e
  exact e.symm ▸ Nat.and_le_right (n:=digit x i) (m:=b)

theorem bits7 : ∀ i : Fin 53, digit (mask 127) i = 127 := by decide +kernel

theorem bits16 : ∀ i : Fin 53, digit (mask 65535) i = 65535 := by decide +kernel

theorem small (x : ℕ) (h : clean x 127 = true) (i : ℕ) (hi : i < 53) :
    digit x i ≤ 127 := clean_le x 127 h i (bits7 ⟨i, hi⟩)

/-- If every column fits in a digit, extracting one column commutes with the weighted sum. -/
theorem packed {ι : Type} [Fintype ι] (w x : ι → ℕ)
    (bd : ∀ i, i < 53 → ∑ k, w k * digit (x k) i < radix) (j : ℕ) (hj : j < 53) :
    digit (∑ k, w k * x k) j = ∑ k, w k * digit (x k) j := by
  have split (i : ℕ) (a : ℕ) :
      a/radix^i = digit a i + radix*(a/radix^(i+1)) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div _ _).symm
  have step (i : ℕ) :
      (∑ k, w k * (x k / radix^i)) =
        (∑ k, w k * digit (x k) i) + radix * (∑ k, w k * (x k / radix^(i+1))) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [split i (x k), mul_add, mul_left_comm (w k) radix]
  have divs (i : ℕ) (hi : i ≤ 53) :
      (∑ k, w k * x k) / radix^i = ∑ k, w k * (x k / radix^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), step, Nat.add_mul_div_left _ _
        (show 0 < radix by decide), Nat.div_eq_of_lt (bd i hi), zero_add, pow_succ]
  rw [digit, divs j hj.le, step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bd j hj)]

/-- Check the packed equality with a bounded quotient and a bounded target. -/
def checkSum {ι : Type} [Fintype ι] (w x : ι → ℕ) (target q : ℕ) : Bool :=
  clean q 65535 && clean target 127 &&
    ((∑ k, w k * x k) == target + 67*q)

theorem checkSum_ok {ι : Type} [Fintype ι] (hn : Fintype.card ι ≤ 53) (w x : ι → ℕ) (target q : ℕ)
    (hw : ∀ k, w k ≤ 127) (hx : ∀ k, clean (x k) 127 = true)
    (h : checkSum w x target q = true) (j : ℕ) (hj : j < 53) :
    (∑ k, (w k : F) * (digit (x k) j : F)) = (digit target j : F) := by
  simp only [checkSum, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hq, ht⟩, e⟩ := h
  -- At most 53 products of two seven-bit entries contribute to any column.
  have bd (i : ℕ) (hi : i < 53) : ∑ k, w k * digit (x k) i < radix := by
    calc
      _ ≤ ∑ _ : ι, 127 * 127 := sum_le_sum fun k _ =>
        Nat.mul_le_mul (hw k) (small _ (hx k) i hi)
      _ < radix := by simp [radix]; omega
  -- The right side has just two terms, the target and 67 times the quotient.
  let W : Fin 2 → ℕ := ![1, 67]
  let X : Fin 2 → ℕ := ![target, q]
  have bd' (i : ℕ) (hi : i < 53) : ∑ k, W k * digit (X k) i < radix := by
    have b1 := small target ht i hi
    have b2 := clean_le q _ hq i (bits16 ⟨i, hi⟩)
    simp [Fin.sum_univ_two, W, X, radix]; omega
  have rhs := packed W X bd' j hj
  simp [Fin.sum_univ_two, W, X] at rhs
  have lhs := packed w x bd j hj
  rw [e, rhs] at lhs
  have m := congrArg (fun s : ℕ => (s : F)) lhs.symm
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    show (67:F) = 0 by decide, zero_mul, add_zero] at m
  exact m

end Seven
