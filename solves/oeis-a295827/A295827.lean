import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Odd multiples preserving binary digit sum

Two assertions from Rémy Sigrist's OEIS A295827. Shift all set bits except the
lowest to construct a multiplier. For a two-bit input the product must itself
have two bits, so two short divisibility arguments suffice for minimality.
-/

namespace OddMultiples

/-- Hamming weight of the binary expansion. -/
def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The multipliers minimized in A295827. -/
def Works (n k : ℕ) : Prop := Odd k ∧ 1 < k ∧ weight (n * k) = weight n

@[simp] lemma shift (m e : ℕ) : weight (2 ^ e * m) = weight m := by
  by_cases hm : m = 0
  · simp [hm]
  simp [weight, Nat.digits_base_pow_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hm)]

lemma low_bit (m : ℕ) : weight (2 * m + 1) = 1 + weight m := by
  unfold weight
  rw [Nat.digits_def' (by decide) (by omega : 0 < 2 * m + 1), List.sum_cons,
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

lemma weight_pos {n : ℕ} (hn : n ≠ 0) : 0 < weight n := by
  obtain ⟨e, _, ⟨m, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [shift, low_bit]
  omega

lemma odd_one {n : ℕ} (hn : Odd n) (hw : weight n = 1) : n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [low_bit] at hw
  by_cases h : m = 0
  · simp [h]
  have := weight_pos h
  omega

lemma single {n : ℕ} (hw : weight n = 1) : ∃ e : ℕ, n = 2 ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [weight] at hw
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [shift] at hw
  exact ⟨e, by rw [odd_one hm hw, mul_one]⟩

/-- Moving the high bits by φ(d) preserves both the weight and divisibility by d. -/
lemma odd_exists {d : ℕ} (hd : Odd d) (hd' : 1 < d) : ∃ k, Works d k := by
  have h : 2 ^ d.totient ≡ 1 [MOD d] :=
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hd)
  obtain ⟨m, rfl⟩ := hd
  let a := 2 ^ (2 * m + 1).totient
  have ha : 1 < a := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr (by omega)).ne'
  have hv : 2 * m + 1 ∣ 2 * (a * m) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      _ = 2 * m * a + 1 := by ring
      _ ≡ 2 * m * 1 + 1 [MOD 2 * m + 1] := (h.mul_left _).add_right 1
      _ ≡ 0 [MOD 2 * m + 1] := by simp
  obtain ⟨k, hk⟩ := hv
  have hkodd : Odd ((2 * m + 1) * k) := hk ▸ (show Odd (2 * (a * m) + 1) from ⟨_, rfl⟩)
  refine ⟨k, (Nat.odd_mul.mp hkodd).2, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 2 * m + 1)
    rw [mul_one, ← hk]
    nlinarith
  · rw [← hk, low_bit, low_bit, shift]

/-- The −1 case in A295827 occurs exactly at powers of two. -/
theorem no_multiplier {n : ℕ} (hn : 0 < n) :
    (¬ ∃ k, Works n k) ↔ ∃ e : ℕ, n = 2 ^ e := by
  constructor
  · intro h
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    by_cases he : m = 1
    · exact ⟨e, by simp [he]⟩
    have hm' := Nat.odd_iff.mp hm
    obtain ⟨k, hk, hlt, hw⟩ := odd_exists hm (by omega)
    exact (h ⟨k, hk, hlt, by rw [mul_assoc, shift, shift, hw]⟩).elim
  · rintro ⟨e, rfl⟩ ⟨k, hk, hl, hw⟩
    rw [shift, ← mul_one (2 ^ e), shift] at hw
    exact hl.ne' (odd_one hk (hw.trans (by decide)))

lemma double_weight {n : ℕ} (hn : 0 < n) : weight (2 ^ n + 1) = 2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ', low_bit, ← mul_one (2 ^ e), shift]
  decide

lemma double_shape {y : ℕ} (hy : Odd y) (hw : weight y = 2) :
    ∃ j : ℕ, y = 2 ^ j + 1 := by
  obtain ⟨m, rfl⟩ := hy
  rw [low_bit] at hw
  obtain ⟨i, rfl⟩ := single (show weight m = 1 by omega)
  exact ⟨i + 1, by rw [pow_succ']⟩

/-- There is no second exponent strictly between n and 3n.
In the lower interval the small multiple would be 2^r − 1, in the upper
interval it would be 2^r + 1. -/
lemma next_exponent {n j : ℕ} (hj : n < j) (hd : 2 ^ n + 1 ∣ 2 ^ j + 1) :
    3 * n ≤ j := by
  by_contra! hlt
  by_cases h : j ≤ 2 * n
  · let r := j - n
    have hr : 1 < 2 ^ r := one_lt_pow₀ (by decide) (by unfold r; omega)
    have hu : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
    have he : (2 ^ j + 1) + (2 ^ r - 1) = (2 ^ n + 1) * 2 ^ r := by
      rw [show j = n + r by unfold r; omega, pow_add, add_mul, one_mul]
      omega
    have hv : 2 ^ n + 1 ∣ 2 ^ r - 1 := by
      apply (Nat.dvd_add_right hd).mp
      rw [he]
      exact dvd_mul_right _ _
    have := Nat.le_of_dvd (by omega) hv
    omega
  · let r := j - 2 * n
    have hu : 2 ^ r < 2 ^ n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      (by unfold r; omega)
    have he : 2 ^ j + 1 = (2 ^ n + 1) * ((2 ^ n - 1) * 2 ^ r) + (2 ^ r + 1) := by
      have hp : 0 < 2 ^ n := pow_pos (by decide) _
      rw [show j = n + n + r by unfold r; omega, pow_add, pow_add]
      generalize 2 ^ n = x at hp ⊢
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
    rw [he] at hd
    have hv : 2 ^ n + 1 ∣ 2 ^ r + 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
    have := Nat.le_of_dvd (Nat.succ_pos _) hv
    omega

lemma odd_input {n : ℕ} (hn : 0 < n) : Odd (2 ^ n + 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ']
  exact ⟨_, rfl⟩

lemma factor (n : ℕ) :
    (2 ^ n + 1) * (4 ^ n - 2 ^ n + 1) = 2 ^ (3 * n) + 1 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 n, pow_mul,
    mul_comm 3 n, pow_mul]
  have h : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by decide) _
  zify [h]
  ring

/-- A020515 gives the least multiplier even for n = 1. -/
theorem least {n : ℕ} (hn : 0 < n) :
    IsLeast {k : ℕ | Works (2 ^ n + 1) k} (4 ^ n - 2 ^ n + 1) := by
  have h3 : n < 3 * n := by omega
  have hp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h3
  constructor
  · refine ⟨(Nat.odd_mul.mp ((factor n).symm ▸ odd_input (by omega : 0 < 3 * n))).2,
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ n + 1) ?_, ?_⟩
    · rw [mul_one, factor]
      omega
    · rw [factor, double_weight (by omega), double_weight hn]
  · rintro k ⟨hk, hlt, hw⟩
    rw [double_weight hn] at hw
    obtain ⟨j, hj⟩ := double_shape ((odd_input hn).mul hk) hw
    have hs : 2 ^ n + 1 < (2 ^ n + 1) * k := lt_mul_of_one_lt_right (Nat.succ_pos _) hlt
    have hnj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2 ^ n < 2 ^ j by omega)
    have hbound := next_exponent hnj ⟨k, hj.symm⟩
    apply le_of_mul_le_mul_left _ (Nat.succ_pos (2 ^ n))
    rw [factor, hj]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hbound) _

end OddMultiples
