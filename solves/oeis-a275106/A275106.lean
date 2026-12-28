import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary limiting digits of products of strings of nines

A275106 and A275107, Kerry Mitchell. We work in any radix at least two.
Place `i` is numbered from zero, so it corresponds to OEIS index `i + 1`.
-/

namespace ComplementaryTails

def product (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => product b n * (b^(n + 1) - 1)

def digit (b i x : ℕ) := x / b^i % b

/-- A sample far enough along the even (`e = 0`) or odd (`e = 1`) subsequence.
`stable` proves independence of the sample once the index reaches `i`. -/
def tail (b e i : ℕ) := digit b i (product b (e + 2 * i))

variable {b i m n x y w : ℕ}

private theorem neighbors (hb : 2 ≤ b) (n : ℕ) :
    product b n + product b (n + 1) = b^(n + 1) * product b n := by
  have h : 1 ≤ b^(n + 1) := Nat.one_le_pow _ _ (by omega)
  rw [product, mul_comm (b^(n + 1)), ← Nat.sub_add_cancel h, mul_add]
  simp [Nat.sub_add_cancel h, add_comm]

private theorem opposite (hb : 2 ≤ b) (h : i ≤ n + 1) :
    product b n + product b (n + 1) ≡ 0 [MOD b^i] := by
  rw [Nat.modEq_zero_iff_dvd, neighbors hb]
  exact dvd_mul_of_dvd_left (pow_dvd_pow b h) _

private theorem nonzero (hb : 2 ≤ b) (n : ℕ) : ¬ b ∣ product b n := by
  induction n with
  | zero => simp [product]; omega
  | succ n ih =>
    intro h
    apply ih
    rw [← Nat.dvd_add_left h]
    simpa [Nat.modEq_zero_iff_dvd] using opposite hb (Nat.succ_pos n)

/-- Passing two factors preserves precisely the last `n+1` positions. -/
private theorem step (hb : 2 ≤ b) (n : ℕ) :
    product b n ≡ product b (n + 2) [MOD b^(n + 1)] := by
  have h := opposite hb (show n + 1 ≤ n + 1 from le_rfl)
  rw [add_comm (product b n)] at h
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (product b (n + 1)))
    (h.trans (opposite (n := n + 1) hb (by omega)).symm)

private theorem digit_eq (h : x ≡ y [MOD b^(i + 1)]) : digit b i x = digit b i y := by
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, h]

theorem sharp (hb : 2 ≤ b) (n : ℕ) :
    digit b (n + 1) (product b n) ≠ digit b (n + 1) (product b (n + 2)) := by
  intro he
  have h : product b n ≡ product b (n + 2) [MOD b^(n + 2)] := by
    have hs := step hb n
    unfold Nat.ModEq at hs ⊢
    unfold digit at he
    rw [pow_succ b (n + 1), ← Nat.mod_add_div (product b n % _) (b^(n + 1)),
      ← Nat.mod_add_div (product b (n + 2) % _) (b^(n + 1)),
      Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_div_self, he, hs]
  have h' := opposite (n := n + 1) hb le_rfl
  rw [add_comm (product b (n + 1))] at h'
  have e := (h.add_right (product b (n + 1))).trans h'
  rw [Nat.modEq_zero_iff_dvd, neighbors hb, pow_succ b (n + 1)] at e
  exact nonzero hb n (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) _) e)

private theorem later (hb : 2 ≤ b) (h : i ≤ n) (m : ℕ) :
    digit b i (product b n) = digit b i (product b (n + 2 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact ih.trans (digit_eq ((step hb _).of_dvd (pow_dvd_pow _ (by omega))))

/-- Once the product index reaches `i` there is no further change at
place `i` along either parity subsequence. -/
theorem stable (hb : 2 ≤ b) (e m : ℕ) (h : i ≤ e + 2 * m) :
    digit b i (product b (e + 2 * m)) = tail b e i := by
  unfold tail
  rw [later hb h i, later hb (show i ≤ e + 2 * i by omega) m,
    show e + 2 * m + 2 * i = e + 2 * i + 2 * m by omega]

/-- Complementary nonzero residues have exactly one carry out of each block. -/
private theorem block (hb : 2 ≤ b) (hi : 0 < i) (h : i ≤ n + 1) :
    product b n % b^i + product b (n + 1) % b^i = b^i := by
  have hp := pow_pos (by omega : 0 < b) i
  have ha := Nat.mod_lt (product b n) hp
  have hc := Nat.mod_lt (product b (n + 1)) hp
  have hn : product b n % b^i ≠ 0 := by
    intro he
    exact nonzero hb n (dvd_trans (dvd_pow_self b hi.ne') (Nat.dvd_of_mod_eq_zero he))
  have e := opposite hb h
  unfold Nat.ModEq at e
  rw [Nat.add_mod, Nat.zero_mod] at e
  have hl : b^i ≤ product b n % b^i + product b (n + 1) % b^i := by
    by_contra! he
    rw [Nat.mod_eq_of_lt he] at e
    exact hn (Nat.add_eq_zero_iff.mp e).1
  rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e
  omega

private theorem split (b i x : ℕ) :
    x % b^(i + 1) = x % b^i + b^i * digit b i x := by
  rw [pow_succ]
  simpa [digit, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using
    (Nat.mod_add_div (x % (b^i * b)) (b^i)).symm

/-- At every place above the units, the two limiting digits sum to `b-1`. -/
theorem complement (hb : 2 ≤ b) (hi : 0 < i) :
    tail b 0 i + tail b 1 i = b - 1 := by
  have small := block hb hi (show i ≤ 2 * i + 1 by omega)
  have large := block hb (Nat.succ_pos i) (show i + 1 ≤ 2 * i + 1 by omega)
  rw [split, split, pow_succ] at large
  unfold tail
  rw [zero_add, add_comm 1]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < b) i)
  rw [Nat.mul_sub, mul_one, mul_add]
  omega

/-- The units sum to `b`. -/
theorem units (hb : 2 ≤ b) :
    tail b 0 0 = 1 ∧ tail b 1 0 = b - 1 := by
  simp [tail, product, digit, Nat.mod_eq_of_lt (show 1 < b by omega),
    Nat.mod_eq_of_lt (show b - 1 < b by omega)]

/-- Mitchell's two entries at their original one-based index `n > 1`.
The even and odd products can be sampled independently. -/
theorem decimal {n k l : ℕ} (hn : 1 < n) (hk : n ≤ 2 * k + 1) (hl : n ≤ 2 * l + 2) :
    digit 10 (n - 1) (product 10 (2 * k)) + digit 10 (n - 1) (product 10 (2 * l + 1)) = 9 := by
  have even := stable (by decide : 2 ≤ 10) 0 k (show n - 1 ≤ 0 + 2 * k by omega)
  have odd := stable (by decide : 2 ≤ 10) 1 l (show n - 1 ≤ 1 + 2 * l by omega)
  rw [zero_add] at even
  rw [add_comm 1] at odd
  rw [even, odd]
  exact complement (by decide : 2 ≤ 10) (by omega)

end ComplementaryTails
