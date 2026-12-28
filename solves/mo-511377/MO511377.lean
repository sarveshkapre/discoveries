import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modes of (2 + X + X²)ⁿ

MO 511377, posed by moshnzinc. Sandipan Dey's response motivates the
coefficient identities. We track the relative drop immediately left of
the proposed mode, with separate intervals for n modulo four.
-/

open Polynomial

namespace TrinomialPeak

variable {n : ℕ} {m k l u : ℤ}

def a : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => 2 * a n k + a n (k - 1) + a n (k - 2)

private theorem outside (n : ℕ) (k : ℤ) (h : k < 0 ∨ 2 * (n : ℤ) < k) : a n k = 0 := by
  induction n generalizing k with
  | zero => simp [a, show k ≠ 0 by omega]
  | succ n ih => rw [a, ih _ (by omega), ih _ (by omega), ih _ (by omega)]; norm_num

private theorem nonneg (n : ℕ) (k : ℤ) : 0 ≤ a n k := by
  induction n generalizing k with
  | zero => unfold a; split <;> omega
  | succ n ih =>
    rw [a]
    have := ih k
    have := ih (k - 1)
    have := ih (k - 2)
    omega

/-- The coefficient form of P'ₙ₊₁ = (n+1)(1+2X)Pₙ. -/
private theorem diff (n : ℕ) (k : ℤ) :
    k * a (n + 1) k = (n + 1 : ℤ) * (a n (k - 1) + 2 * a n (k - 2)) := by
  induction n generalizing k with
  | zero =>
    rw [a]
    simp only [a, Nat.cast_zero]
    split_ifs <;> omega
  | succ n ih =>
    have h₁ := ih (k - 1)
    have h₂ := ih (k - 2)
    rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at h₁
    rw [show k - 2 - 1 = k - 3 by omega, show k - 2 - 2 = k - 4 by omega] at h₂
    rw [a, Nat.cast_succ]
    have ht := congrArg (fun x => (n + 1 : ℤ) * x) (a.eq_2 (k - 1) n)
    have hv := congrArg (fun x => (n + 1 : ℤ) * x) (a.eq_2 (k - 2) n)
    rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at ht
    rw [show k - 2 - 1 = k - 3 by omega, show k - 2 - 2 = k - 4 by omega] at hv
    linear_combination 2 * ih k + h₁ + h₂ - ht - 2 * hv

private theorem revdiff (n : ℕ) (k : ℤ) :
    (2 * (n + 1 : ℤ) - k) * a (n + 1) k = (n + 1 : ℤ) * (4 * a n k + a n (k - 1)) := by
  linear_combination 2 * (n + 1 : ℤ) * (a.eq_2 k n) - diff n k

private theorem central (n : ℕ) (m : ℤ) :
    2 * (m + 1) * (a n m - a n (m + 1)) =
      (1 - (3 * (n : ℤ) - 4 * m)) * a n m +
        (2 * n - m + 1 : ℤ) * (a n m - a n (m - 1)) := by
  have h := diff n (m + 1)
  rw [a, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at h
  linear_combination -h

/-- The padded recurrence computes the actual polynomial coefficients. -/
theorem coeff_eq (n i : ℕ) : (((2 : ℤ[X]) + X + X^2)^n).coeff i = a n i := by
  induction n generalizing i with
  | zero => simp [a, coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_add, coeff_add, coeff_add, coeff_mul_X_pow',
      show (2 : ℤ[X]) = C 2 by simp, coeff_mul_C, a]
    rw [show C (2 : ℤ) = 2 by simp, ih]
    match i with
    | 0 => rw [coeff_mul_X_zero, if_neg (by decide), Nat.cast_zero, outside n (0 - 1) (by omega),
        outside n (0 - 2) (by omega)]; ring
    | 1 =>
      rw [coeff_mul_X, ih, if_neg (by decide), Nat.cast_one, outside n (1 - 2) (by omega)]
      norm_num
      ring
    | j + 2 =>
      rw [coeff_mul_X, ih, if_pos (by omega), ih]
      push_cast
      rw [show (j : ℤ) + 2 - 1 = j + 1 by omega,
        show (j : ℤ) + 2 - 2 = j by omega]
      ring

/-! ### Global shape from two central comparisons -/

private structure Shape (n : ℕ) (m : ℤ) : Prop where
  up : ∀ k : ℤ, 0 ≤ k → k ≤ m → a n (k - 1) < a n k
  down : ∀ k : ℤ, m < k → k ≤ 2 * (n : ℤ) + 1 → a n k < a n (k - 1)

private theorem Shape.rise (h : Shape n m) (hk : k ≤ m) : a n (k - 1) ≤ a n k := by
  by_cases hu : 0 ≤ k
  · exact (h.up k hu hk).le
  · rw [outside n (k - 1) (by omega)]; exact nonneg _ _

private theorem Shape.fall (h : Shape n m) (hk : m < k) : a n k ≤ a n (k - 1) := by
  by_cases hi : k ≤ 2 * (n : ℤ) + 1
  · exact (h.down k hk hi).le
  · rw [outside n k (by omega)]; exact nonneg _ _

/-- Away from the center, every term of the difference convolution has
    the right sign. One extra comparison is needed when the center stays put. -/
private theorem shape_step {j : ℤ} (h : Shape n m) (hm : m + 1 ≤ 2 * (n : ℤ))
    (hj : m ≤ j) (hs : j ≤ m + 1) (left : a (n + 1) (j - 1) < a (n + 1) j)
    (right : a (n + 1) (j + 1) < a (n + 1) j)
    (stay : j = m → a n (m + 1) ≤ a n (m - 1)) : Shape (n + 1) j := by
  constructor
  · intro k hk hkj
    by_cases e : k = j
    · exact e ▸ left
    have u := h.up k hk (by omega)
    have v := h.rise (k := k - 1) (by omega)
    have w := h.rise (k := k - 2) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at v
    rw [a, a, show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 2 - 1 by omega]
    omega
  · intro k hk hkn
    by_cases e : k = j + 1
    · subst k; rw [show j + 1 - 1 = j by omega]; exact right
    by_cases b : k = m + 2
    · have v := stay (by omega)
      have w := h.down k (by omega) (by omega)
      subst k
      rw [show m + 2 - 1 = m + 1 by omega] at w
      rw [a, a, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
      omega
    have u := h.fall (k := k) (by omega)
    have v := h.fall (k := k - 1) (by omega)
    have w := h.down (k - 2) (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at v
    rw [a, a, show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 2 - 1 by omega]
    omega

/-! ### Transporting a bound on the relative drop to the next row -/

private def H (n : ℕ) (m : ℤ) := 2 * (n : ℤ) - m + 1

/-- Signed error for a proposed endpoint in hundredths. No division is needed. -/
private def err (n : ℕ) (m t : ℤ) :=
  100 * H n m * (a n m - a n (m - 1)) - t * a n m

private structure Band (n : ℕ) (m l u : ℤ) : Prop where
  pos : 0 < a n m
  low : 0 < err n m l
  high : err n m u < 0

private structure Peak (n : ℕ) (m l u : ℤ) : Prop extends Band n m l u, Shape n m

private def slope (n : ℕ) (m t : ℤ) := 2 * (100 * (H n m + 1) - t) - 100 * (m + 1)

private def margin (n : ℕ) (m t v : ℤ) :=
  100 * H n m * (3 * (100 * (H n m + 1) - t) - 500 * (m + 1)) - v * slope n m t

/-- Moving the center one step right reverses the interval endpoints. -/
private theorem moving (n : ℕ) (m t v : ℤ) :
    100 * H n m * (m + 1) * err (n + 1) (m + 1) t =
      (n + 1 : ℤ) * (margin n m t v * a n m - slope n m t * err n m v) := by
  have h := diff n (m + 1)
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at h
  unfold margin slope err H
  rw [show m + 1 - 1 = m by omega, Nat.cast_succ]
  linear_combination 100 * (2 * (n : ℤ) - m + 1) *
    ((100 * (2 * (n : ℤ) - m + 2) - t) * h - 100 * (m + 1) * revdiff n m)

private def stationarySlope (n : ℕ) (m t : ℤ) :=
  350 * (H n m + 1) - (100 * (H n m + 2) - 50 * m - t)

private def stationaryMargin (n : ℕ) (m t v : ℤ) :=
  100 * H n m * (5 * (100 * (H n m + 2) - 50 * m - t) - 350 * (H n m + 1)) +
    v * stationarySlope n m t

/-- Retaining the same center preserves the order of the endpoints. -/
private theorem stationary (n : ℕ) (m t v : ℤ) :
    100 * H n m * (H n m + 1) * err (n + 1) m t =
      (n + 1 : ℤ) * (stationaryMargin n m t v * a n m + stationarySlope n m t * err n m v) := by
  have h := revdiff n (m - 1)
  rw [show m - 1 - 1 = m - 2 by omega] at h
  unfold stationaryMargin stationarySlope err H
  rw [Nat.cast_succ]
  linear_combination 100 * (2 * (n : ℤ) - m + 1) *
    ((100 * (2 * (n : ℤ) - m + 3) - 50 * m - t) * revdiff n m - (2 * (n : ℤ) - m + 2) *
      (100 * h - 50 * diff n m))

private theorem Band.adjacent (b : Band n m l u) (hm : 0 ≤ m) (hm' : m ≤ 2 * (n : ℤ))
    (hl : 0 ≤ l) (hd : 100 * (3 * (n : ℤ) - 4 * m - 1) ≤ l) :
    a n (m - 1) < a n m ∧ a n (m + 1) < a n m := by
  have hh : 0 < H n m := by unfold H; omega
  have h := b.low
  unfold err at h
  have pos := b.pos
  have lt : 0 < 100 * H n m * (a n m - a n (m - 1)) := by
    have := mul_nonneg hl pos.le
    omega
  constructor
  · exact sub_pos.mp (pos_of_mul_pos_right lt (by omega))
  · have hd' := mul_le_mul_of_nonneg_right hd pos.le
    have gt : 0 < 2 * (m + 1) * (a n m - a n (m + 1)) := by
      rw [central]
      unfold H at h
      linarith only [h, hd']
    exact sub_pos.mp (pos_of_mul_pos_right gt (by omega))

private theorem advance {L U : ℤ} (h : Peak n m l u)
    (hm : 0 ≤ m) (hm' : m + 1 ≤ 2 * (n : ℤ))
    (hL : 0 ≤ L) (hd : 100 * (3 * ((n : ℤ) + 1) - 4 * (m + 1) - 1) ≤ L)
    (sl : 0 < slope n m L) (su : 0 < slope n m U)
    (ml : 0 < margin n m L u) (mu : margin n m U l < 0) :
    Peak (n + 1) (m + 1) L U := by
  have hp := h.pos
  have hh : 0 < 100 * H n m * (m + 1) := by
    have : 0 < H n m := by unfold H; omega
    exact mul_pos (by omega) (by omega)
  have hn : 0 < (n + 1 : ℤ) := by omega
  have b : Band (n + 1) (m + 1) L U := by
    constructor
    · rw [a, show m + 1 - 1 = m by omega]
      have := nonneg n (m + 1)
      have := nonneg n (m + 1 - 2)
      omega
    · apply pos_of_mul_pos_right _ hh.le
      rw [moving n m L u]
      exact mul_pos hn (sub_pos.mpr ((mul_neg_of_pos_of_neg sl h.high).trans (mul_pos ml hp)))
    · apply neg_of_mul_neg_right _ hh.le
      rw [moving n m U l]
      exact mul_neg_of_pos_of_neg hn
        (sub_neg.mpr ((mul_neg_of_neg_of_pos mu hp).trans (mul_pos su h.low)))
  obtain ⟨left, right⟩ := b.adjacent (by omega) (by omega) hL (by push_cast; exact hd)
  exact ⟨b, shape_step h.toShape hm' (by omega) le_rfl left right (by intro; omega)⟩

private theorem stay {L U : ℤ} (h : Peak n m l u)
    (hm : 0 ≤ m) (hm' : m + 1 ≤ 2 * (n : ℤ)) (hmn : m ≤ n)
    (hd : 3 * (n : ℤ) - 4 * m = -1) (hu : u ≤ 100) (hL : 100 ≤ L)
    (sl : 0 < stationarySlope n m L) (su : 0 < stationarySlope n m U)
    (ml : 0 < stationaryMargin n m L l) (mu : stationaryMargin n m U u < 0) :
    Peak (n + 1) m L U := by
  have hp := h.pos
  have hh : 0 < 100 * H n m * (H n m + 1) := by
    have : 0 < H n m := by unfold H; omega
    exact mul_pos (by omega) (by omega)
  have hn : 0 < (n + 1 : ℤ) := by omega
  have b : Band (n + 1) m L U := by
    constructor
    · rw [a]
      have := nonneg n (m - 1)
      have := nonneg n (m - 2)
      omega
    · apply pos_of_mul_pos_right _ hh.le
      rw [stationary n m L l]
      exact mul_pos hn (add_pos (mul_pos ml hp) (mul_pos sl h.low))
    · apply neg_of_mul_neg_right _ hh.le
      rw [stationary n m U u]
      exact mul_neg_of_pos_of_neg hn
        (add_neg (mul_neg_of_neg_of_pos mu hp) (mul_neg_of_pos_of_neg su h.high))
  obtain ⟨left, right⟩ := b.adjacent (by omega) (by omega) (by omega) (by omega)
  refine ⟨b, shape_step h.toShape hm' le_rfl (by omega) left right ?_⟩
  intro _
  have e := central n m
  rw [hd] at e
  have d := sub_pos.mpr (h.up m hm le_rfl)
  have cmp := mul_le_mul_of_nonneg_right (show m + 1 ≤ H n m by unfold H; omega) d.le
  have hi := h.high
  unfold err H at hi
  unfold H at cmp
  have gt := mul_le_mul_of_nonneg_right hu hp.le
  have : 0 < 2 * (m + 1) * (a n (m - 1) - a n (m + 1)) := by
    linarith only [cmp, e, hi, gt, hp]
  exact (sub_pos.mp (pos_of_mul_pos_right this (by omega))).le

/-! ### Four rational intervals, starting at row eight -/

private theorem step0 (j : ℕ) (h : Peak (4 * j + 8) (3 * j + 6) 47 60) :
    Peak (4 * j + 9) (3 * j + 7) 1 13 := by
  rw [show (3 * (j : ℤ) + 7) = (3 * j + 6) + 1 by omega]
  apply advance h
  all_goals try omega
  all_goals
    simp only [margin, slope, H]
    push_cast
    ring_nf
    omega

private theorem step1 (j : ℕ) (h : Peak (4 * j + 9) (3 * j + 7) 1 13) :
    Peak (4 * j + 10) (3 * j + 7) 139 150 := by
  apply stay h
  all_goals try omega
  all_goals
    simp only [stationaryMargin, stationarySlope, H]
    push_cast
    ring_nf
    omega

private theorem step2 (j : ℕ) (h : Peak (4 * j + 10) (3 * j + 7) 139 150) :
    Peak (4 * j + 11) (3 * j + 8) 93 105 := by
  rw [show (3 * (j : ℤ) + 8) = (3 * j + 7) + 1 by omega]
  apply advance h
  all_goals try omega
  all_goals
    simp only [margin, slope, H]
    push_cast
    ring_nf
    omega

private theorem step3 (j : ℕ) (h : Peak (4 * j + 11) (3 * j + 8) 93 105) :
    Peak (4 * j + 12) (3 * j + 9) 47 60 := by
  rw [show (3 * (j : ℤ) + 9) = (3 * j + 8) + 1 by omega]
  apply advance h
  all_goals try omega
  all_goals
    simp only [margin, slope, H]
    push_cast
    ring_nf
    omega

private theorem initial : Peak 8 6 47 60 := by
  constructor
  · constructor <;> decide +kernel
  · constructor
    · intro k h e
      interval_cases k <;> decide +kernel
    · intro k h e
      norm_num at e
      interval_cases k <;> decide +kernel

private theorem step_four (j : ℕ) : Peak (4 * j + 8) (3 * j + 6) 47 60 := by
  induction j with
  | zero => simpa using initial
  | succ j ih =>
    have next := step3 j (step2 j (step1 j (step0 j ih)))
    convert next using 1 <;> omega

private theorem shape_large (hn : 8 ≤ n) : Shape n ((↑((3 * n + 1)/4 : ℕ)) : ℤ) := by
  let j := (n - 8) / 4
  have cases : n = 4 * j + 8 ∨ n = 4 * j + 9 ∨ n = 4 * j + 10 ∨ n = 4 * j + 11 := by
    unfold j
    omega
  have h₀ := step_four j
  have h₁ := step0 j h₀
  have h₂ := step1 j h₁
  have h₃ := step2 j h₂
  rcases cases with e|e|e|e
  · convert h₀.toShape using 1; omega
  · convert h₁.toShape using 1; omega
  · convert h₂.toShape using 1; omega
  · convert h₃.toShape using 1; omega

private theorem Shape.only (h : Shape n m) (hm : 0 ≤ m) (hm' : m ≤ 2 * (n : ℤ))
    (i : Fin (2 * n + 1)) (hi : ∀ j : Fin (2 * n + 1), a n j.val ≤ a n i.val) :
    (i.val : ℤ) = m := by
  rcases lt_trichotomy (i.val : ℤ) m with lt|eq|gt
  · have cmp := hi ⟨i.val + 1, by omega⟩
    have inc := h.up (i.val + 1) (by omega) (by omega)
    rw [add_sub_cancel_right] at inc
    push_cast at cmp
    omega
  · exact eq
  · have cmp := hi ⟨i.val - 1, by omega⟩
    have dec := h.down i.val gt (by omega)
    simp only [Int.natCast_sub (show 1 ≤ i.val by omega), Int.natCast_one] at cmp
    omega

/-- The complete set of maximizing indices, including the tie in row four. -/
def modes (n : ℕ) : Finset ℕ :=
  if n = 1 then {0} else if n = 2 then {2} else if n = 4 then {2, 3} else {(3 * n + 1)/4}

private theorem small : ∀ n : Fin 8, 0 < n.val → ∀ i : Fin (2 * n.val + 1),
    (∀ j : Fin (2 * n.val + 1), a n.val j.val ≤ a n.val i.val) ↔ i.val ∈ modes n.val := by
  decide +kernel

theorem maxima (n : ℕ) (hn : 0 < n) (i : Fin (2 * n + 1)) :
    (∀ j : Fin (2 * n + 1), (((2 : ℤ[X]) + X + X^2)^n).coeff j.val ≤
      (((2 : ℤ[X]) + X + X^2)^n).coeff i.val) ↔ i.val ∈ modes n := by
  simp only [coeff_eq]
  by_cases small_n : n < 8
  · exact small ⟨n, small_n⟩ hn i
  have shape := shape_large (by omega : 8 ≤ n)
  simp only [modes, if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
    if_neg (show n ≠ 4 by omega), Finset.mem_singleton]
  have uniq (j : Fin (2 * n + 1)) (h : ∀ k : Fin (2 * n + 1), a n k.val ≤ a n j.val) :
      j.val = (3 * n + 1)/4 := by
    have := shape.only (by omega) (by omega) j h
    omega
  refine ⟨uniq i, fun he => ?_⟩
  have ne : (Finset.univ : Finset (Fin (2 * n + 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ (fun z => a n (z.val : ℤ)) ne
  have e := uniq j (fun k => hj k (Finset.mem_univ k))
  rw [Fin.ext (he.trans e.symm)]
  exact fun k => hj k (Finset.mem_univ k)

end TrinomialPeak
