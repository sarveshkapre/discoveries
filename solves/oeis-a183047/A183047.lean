import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Knight distances on concentric squares (A183047, A183048)

We certify the pointwise formula against walks on the infinite board, then
translate a side of one square into the interior of a side two sizes larger.
-/

namespace KnightSquare

open Finset

/-- A single move of a chess knight. -/
def Move (x y u v : ℤ) : Prop :=
  ((x - u).natAbs = 2 ∧ (y - v).natAbs = 1) ∨
  ((x - u).natAbs = 1 ∧ (y - v).natAbs = 2)

/-- Walks live on the full integer lattice. -/
inductive Walk : ℕ → ℤ → ℤ → Prop
  | start : Walk 0 0 0
  | step {k x y u v} : Walk k x y → Move x y u v → Walk (k + 1) u v

/-- The standard pointwise distance formula on nonnegative coordinates. -/
def cost (x y : ℕ) : ℕ :=
  if x + y = 1 then 3 else if x = 2 ∧ y = 2 then 4 else
    let m := max ((max x y + 1) / 2) ((x + y + 2) / 3)
    m + (x + y + m) % 2

def dist (x y : ℤ) : ℕ := cost x.natAbs y.natAbs

private lemma cost_swap (x y : ℕ) : cost x y = cost y x := by
  unfold cost
  simp only [add_comm x y, max_comm x y, and_comm]

private lemma move_bounds {x y u v : ℤ} (h : Move x y u v) :
    u.natAbs ≤ x.natAbs + 2 ∧ v.natAbs ≤ y.natAbs + 2 ∧
    u.natAbs + v.natAbs ≤ x.natAbs + y.natAbs + 3 ∧
    (u + v - (x + y)) % 2 = 1 := by
  unfold Move at h
  omega

private lemma walk_bounds {k : ℕ} {x y : ℤ} (h : Walk k x y) :
    x.natAbs ≤ 2 * k ∧ y.natAbs ≤ 2 * k ∧ x.natAbs + y.natAbs ≤ 3 * k ∧
      (x + y - k) % 2 = 0 ∧ (k = 1 → Move 0 0 x y) ∧
      (k = 2 → ¬(x.natAbs = 2 ∧ y.natAbs = 2)) := by
  induction h with
  | start => simp
  | @step k x y u v w m ih =>
    obtain ⟨ha, hb, hc, hd⟩ := move_bounds m
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rwa [hx, hy] at m
    · intro h
      have h' := ih.2.2.2.2.1 (by omega)
      unfold Move at m h'
      omega

theorem lower {k : ℕ} {x y : ℤ} (h : Walk k x y) : dist x y ≤ k := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := walk_bounds h
  have hp : (x.natAbs + y.natAbs) % 2 = k % 2 := by omega
  unfold dist cost
  split
  · unfold Move at he
    omega
  · split
    · omega
    · dsimp
      omega

private lemma towards {x y : ℕ} (h : y ≤ x) (hx : 0 < x) :
    ∃ u v : ℤ, Move u v x y ∧ dist u v + 1 = cost x y := by
  by_cases h₁ : x = 1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := h₁
    exact ⟨-1, 2, by unfold Move; omega, rfl⟩
  by_cases h₂ : x = 2 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨1, 2, by unfold Move; omega, rfl⟩
  by_cases h₃ : x = 3 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := h₃
    exact ⟨1, 2, by unfold Move; omega, rfl⟩
  by_cases h₄ : x = 4 ∧ y = 3
  · obtain ⟨rfl, rfl⟩ := h₄
    exact ⟨3, 1, by unfold Move; omega, rfl⟩
  refine ⟨x - 2, y - 1, by unfold Move; omega, ?_⟩
  unfold dist cost
  dsimp
  split_ifs <;> omega

private lemma Walk.swap {k : ℕ} {x y : ℤ} (w : Walk k x y) : Walk k y x := by
  induction w with
  | start => exact .start
  | step _ h ih => exact .step ih (by unfold Move at *; omega)

private lemma Walk.neg_left {k : ℕ} {x y : ℤ} (w : Walk k x y) : Walk k (-x) y := by
  induction w with
  | start => simpa using Walk.start
  | step _ h ih => exact .step ih (by unfold Move at *; omega)

private lemma Walk.signs {k : ℕ} {x y : ℤ} (w : Walk k x.natAbs y.natAbs) : Walk k x y := by
  have change_sign {u v : ℤ} (h : Walk k u.natAbs v) : Walk k u v := by
    rcases le_total 0 u with hu | hu
    · rwa [show (u.natAbs : ℤ) = u by omega] at h
    · have h' := h.neg_left
      rwa [show -(u.natAbs : ℤ) = u by omega] at h'
  exact (change_sign (change_sign w).swap).swap

/-- Every value of the formula is attained on the unbounded board. -/
theorem attain (x y : ℤ) : Walk (dist x y) x y := by
  generalize hd : dist x y = k
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    have ordered (i j : ℕ) (h : j ≤ i) (he : cost i j = k) : Walk k i j := by
      by_cases hi : i = 0
      · have hj : j = 0 := by omega
        rw [← he, hi, hj]
        exact .start
      obtain ⟨u, v, hm, hs⟩ := towards h (by omega)
      rw [← he, ← hs]
      exact .step (ih (dist u v) (by omega) u v rfl) hm
    apply Walk.signs
    rcases le_total y.natAbs x.natAbs with h | h
    · exact ordered _ _ h hd
    · exact (ordered _ _ h ((cost_swap _ _).trans hd)).swap

theorem shortest (x y : ℤ) : IsLeast {k | Walk k x y} (dist x y) :=
  ⟨attain x y, fun _ => lower⟩

/-- Translating a nonexceptional octant by a knight move adds one to every cost. -/
theorem translate {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) :
    cost (n + 2) (j + 1) = cost n j + 1 := by
  unfold cost
  dsimp
  split_ifs <;> omega

/-- All file or rank coordinates of the square of radius n. -/
def band (n : ℕ) := Icc (-(n : ℤ)) (n : ℤ)

private def line (x : ℤ) (n : ℕ) : ℤ := ∑ y ∈ band n, (dist x y : ℤ)

/-- Total least moves to the square, including the origin and every boundary. -/
def square (n : ℕ) : ℤ := ∑ x ∈ band n, ∑ y ∈ band n, (dist x y : ℤ)

/-- First differences isolate the boundary of each square. -/
def boundary (n : ℕ) : ℤ := square n - square (n - 1)

private lemma expand (n : ℕ) (f : ℤ → ℤ) :
    (∑ i ∈ band (n + 1), f i) =
      (∑ i ∈ band n, f i) + f (n + 1) + f (-(n + 1)) := by
  have h : band (n + 1) = insert (-(n + 1 : ℤ)) (insert ((n : ℤ) + 1) (band n)) := by
    ext x
    simp only [band, mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
    omega
  rw [h, sum_insert (by simp [band]; omega), sum_insert (by simp [band])]
  ring

private lemma line_neg (x : ℤ) (n : ℕ) : line (-x) n = line x n := by
  simp [line, dist]

private lemma line_step (x : ℤ) (n : ℕ) :
    line x (n + 1) = line x n + 2 * dist x (n + 1) := by
  unfold line
  rw [expand]
  simp only [dist, Int.natAbs_neg]
  ring

private def side (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (cost n j : ℤ)

private def ends (n : ℕ) : ℤ := cost n 0 + (cost n n : ℤ)

private lemma half_line (x n : ℕ) :
    line x n = 2 * (∑ j ∈ range (n + 1), (cost x j : ℤ)) - cost x 0 := by
  induction n with
  | zero =>
    simp [line, band, dist]
    ring
  | succ n ih =>
    rw [line_step, ih, sum_range_succ _ (n + 1)]
    rw [← Nat.cast_succ]
    simp only [dist, Int.natAbs_natCast]
    ring

private lemma perimeter (n : ℕ) :
    boundary (n + 1) = 4 * (2 * side (n + 1) - ends (n + 1)) := by
  have inner : (∑ x ∈ band n, line x (n + 1)) =
      square n + 2 * line (n + 1) n := by
    simp only [line_step, sum_add_distrib, ← mul_sum]
    have hs (x y : ℤ) : dist x y = dist y x := cost_swap _ _
    simp only [square, line, hs _ (n + 1)]
  have outer : square (n + 1) =
      square n + 2 * line (n + 1) n + 2 * line (n + 1) (n + 1) := by
    change (∑ x ∈ band (n + 1), line x (n + 1)) = _
    rw [expand, inner, line_neg]
    ring
  have hd : line (n + 1) (n + 1) = 2 * side (n + 1) - cost (n + 1) 0 := by
    simpa [side] using half_line (n + 1) (n + 1)
  have he := line_step (n + 1) n
  rw [show dist ((n : ℤ) + 1) (n + 1) = cost (n + 1) (n + 1) by
    simp only [dist, ← Nat.cast_succ, Int.natAbs_natCast]] at he
  unfold boundary ends
  rw [Nat.add_sub_cancel, outer]
  linear_combination 4 * hd - 2 * he

private lemma perimeter_all (n : ℕ) :
    boundary n = 4 * (2 * side n - ends n) := by
  cases n with
  | zero => simp [boundary, side, ends, cost]
  | succ n => exact perimeter n

private lemma side_step {n : ℕ} (hn : 3 ≤ n) :
    side (n + 2) = side n + (n + 1) + ends (n + 2) := by
  unfold side ends
  rw [sum_range_succ _ (n + 2), sum_range_succ' _ (n + 1)]
  have h : (∑ i ∈ range (n + 1), (cost (n + 2) (i + 1) : ℤ)) =
      ∑ i ∈ range (n + 1), ((cost n i : ℤ) + 1) := by
    apply sum_congr rfl
    intro i hi
    rw [translate hn (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.cast_add, Nat.cast_one]
  rw [h, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  ring

private lemma step_two {n : ℕ} (hn : 3 ≤ n) :
    boundary (n + 2) - boundary n =
      4 * (2 * (n + 1) + ends n + ends (n + 2)) := by
  rw [perimeter_all, perimeter_all, side_step hn]
  ring

private lemma second {n : ℕ} (hn : 3 ≤ n) :
    boundary (n + 4) - 2 * boundary (n + 2) + boundary n =
      4 * (4 + ends (n + 4) - ends n) := by
  have h := step_two (n := n + 2) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at h
  linear_combination h - step_two hn

private lemma axis {n : ℕ} (hn : 3 ≤ n) : cost (n + 4) 0 = cost n 0 + 2 := by
  unfold cost
  dsimp
  split_ifs <;> omega

private lemma diagonal {n : ℕ} (hn : 3 ≤ n) :
    cost (n + 3) (n + 3) = cost n n + 2 := by
  unfold cost
  dsimp
  split_ifs <;> omega

/-- The second difference at spacing two has period three. -/
theorem recurrence {n : ℕ} (hn : 3 ≤ n) :
    boundary (n + 7) - 2 * boundary (n + 5) + boundary (n + 3) =
      boundary (n + 4) - 2 * boundary (n + 2) + boundary n := by
  rw [second (n := n + 3) (by omega), second hn]
  unfold ends
  have ha := axis (n := n + 3) (by omega)
  have hd := diagonal (n := n + 4) (by omega)
  rw [show n + 4 + 3 = n + 3 + 4 by omega] at hd
  have := axis hn
  have := diagonal hn
  omega

open PowerSeries

private def gap (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - if k ≤ n then f (n - k) else 0

private lemma gap_series (k : ℕ) (f : ℕ → ℤ) :
    PowerSeries.mk f * (1 - X ^ k) = PowerSeries.mk (gap k f) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk]
  simp [gap]

private def initial (n : ℕ) : ℤ :=
  (if n = 1 then 20 else 0) + (if n = 2 then 32 else 0) +
  (if n = 3 then 20 else 0) + (if n = 4 then 4 else 0) +
  (if n = 5 then 8 else 0) + (if n = 6 then 20 else 0) +
  (if n = 7 then 16 else 0) - (if n = 8 then 8 else 0) - (if n = 9 then 8 else 0)

/-- Only the first ten coefficients survive clearing the denominator. -/
private lemma clear_denominator : gap 3 (gap 2 (gap 2 boundary)) = initial := by
  funext n
  by_cases h : n < 10
  · have hfun : boundary = fun m => 4 * (2 * side m - ends m) := funext perimeter_all
    rw [hfun]
    exact (show ∀ i : Fin 10,
      gap 3 (gap 2 (gap 2 (fun m => 4 * (2 * side m - ends m)))) i = initial i
        by decide +kernel) ⟨n, h⟩
  · have hz : initial n = 0 := by
      unfold initial
      split_ifs <;> omega
    rw [hz]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ n by omega)
    rw [Nat.add_comm]
    have hg (d i : ℕ) (f : ℕ → ℤ) : gap d f (i + d) = f (i + d) - f i := by
      simp [gap]
    rw [hg 3 (k + 7), hg 2 (k + 8), hg 2 (k + 5),
      hg 2 (k + 8), hg 2 (k + 6), hg 2 (k + 5), hg 2 (k + 3)]
    have he := recurrence (n := k + 3) (by omega)
    norm_num [Nat.add_assoc] at he ⊢
    omega

/-- Coefficients of Barker's numerator after normalizing the denominator at zero. -/
noncomputable def numerator : PowerSeries ℤ :=
  C 20 * X ^ 1 + C 32 * X ^ 2 + C 20 * X ^ 3 + C 4 * X ^ 4 +
  C 8 * X ^ 5 + C 20 * X ^ 6 + C 16 * X ^ 7 - C 8 * X ^ 8 - C 8 * X ^ 9

private lemma initial_series : PowerSeries.mk initial = numerator := by
  ext n
  simp only [numerator, map_add, map_sub, coeff_C_mul_X_pow, coeff_mk, initial]

/-- Barker's generating function for the boundary sums, in cleared form. -/
theorem boundary_gf :
    PowerSeries.mk boundary * ((1 - X ^ 2) ^ 2 * (1 - X ^ 3)) = numerator := by
  rw [sq, ← mul_assoc, ← mul_assoc, gap_series, gap_series, gap_series, clear_denominator,
    initial_series]

/-- Barker's generating function for sums over all points of the square. -/
theorem square_gf :
    PowerSeries.mk square * ((1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3)) = numerator := by
  have hb : gap 1 square = boundary := by
    funext n
    cases n with
    | zero => simp [gap, boundary, square, band, dist, cost]
    | succ n => simp [gap, boundary]
  have he : PowerSeries.mk square * (1 - X) = PowerSeries.mk boundary := by
    simpa [hb] using gap_series 1 square
  rw [← mul_assoc, ← mul_assoc, he, mul_assoc, boundary_gf]

end KnightSquare
