import DigitCount

/-!
Block separation and growth for the extended arithmetic orbit. The physical
orbit follows this one only up to and including its first digit 2.
-/
namespace SignedGreedy.Ternary

theorem stage_formula (q : ℤ) (i : ℕ) :
    3*value q (i+1) = (9*q+4)*(value q i-2-digit q i)+17+3*digit q i := by
  rw [value]
  unfold digit
  have h := Int.emod_add_mul_ediv (value q i) 3
  linarith [congrArg (fun z => (9*q+4)*z) h]

theorem large (q : ℤ) (hq : 4 ≤ q) (i : ℕ) :
    2*(9*q+4) < value q i := by
  induction i with
  | zero => rw [value]; nlinarith
  | succ i ih =>
    have h := digit_bounds q i
    have f := stage_formula q i
    nlinarith [mul_le_mul_of_nonneg_left
      (show 76 ≤ value q i - 2 - digit q i by omega)
      (show 0 ≤ 9*q+4 by omega)]

theorem expand (q : ℤ) (hq : 4 ≤ q) (i : ℕ) :
    (9*q+4)*value q i < 4*value q (i+1) := by
  have h := digit_bounds q i
  have f := stage_formula q i
  have := large q hq i
  nlinarith [mul_le_mul_of_nonneg_left
    (show 0 ≤ value q i - 4*(2+digit q i) by omega)
    (show 0 ≤ 9*q+4 by omega)]

theorem growing (q : ℤ) (hq : 4 ≤ q) : StrictMono (value q) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := large q hq i
  nlinarith [expand q hq i]

private theorem cancel_three (q : ℤ) (n : ℕ) (a : ℤ)
    (h : (3:ℤ)^n ∣ (9*q+4)*a) : (3:ℤ)^n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨z,hz⟩ := h
    have ha : a = 3*((3^n)*z-(3*q+1)*a) := by linarith only [hz]
    obtain ⟨b,hb⟩ : ∃ b, a = 3*b := ⟨_, ha⟩
    rw [hb,pow_succ]
    have hd : 3^n ∣ (9*q+4)*b := by
      rw [hb] at hz
      exact ⟨z, mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide) (by linarith only [hz])⟩
    obtain ⟨w,hw⟩ := ih b hd
    exact ⟨w,by rw [hw]; ring⟩

/-- Repeating a block forces divisibility of the difference of the two gaps. -/
theorem block_separation (q : ℤ) (i j n : ℕ)
    (h : ∀ k < n, digit q (i+k) = digit q (j+k)) :
    (3:ℤ)^n ∣ value q j - value q i := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have h0 : digit q i = digit q j := by simpa using h 0 (by omega)
    obtain ⟨z,hz⟩ := ih (i+1) (j+1) (fun k hk => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k+1) (by omega))
    apply cancel_three q
    refine ⟨z, ?_⟩
    have fi := stage_formula q i
    have fj := stage_formula q j
    rw [h0] at fi
    rw [pow_succ]
    linarith only [hz,fi,fj]

theorem no_period (q : ℤ) (hq : 4 ≤ q) (i j : ℕ) (hij : i < j) :
    ∃ k : ℕ, digit q (i+k) ≠ digit q (j+k) := by
  by_contra! h
  let d := (value q j - value q i).natAbs
  have hd : value q j - value q i ≠ 0 := ne_of_gt (sub_pos.mpr (growing q hq hij))
  have hb := Int.natAbs_le_of_dvd_ne_zero
    (block_separation q i j d (fun k _ => h k)) hd
  have hl : d < 3^d := Nat.lt_pow_self (by decide)
  change ((3:ℤ)^d).natAbs ≤ d at hb
  simpa using hl.not_ge (by simpa using hb)

end SignedGreedy.Ternary
