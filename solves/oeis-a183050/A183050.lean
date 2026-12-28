import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Knight distances along diagonals (A183050)

The legal walk model and pointwise distance proof through 'translate' are
shared with the A183047 package, copied here to keep replay independent.
The summation below moves two parts of a diagonal in different directions.
-/

namespace KnightDiagonal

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

private def entry (n j : ℕ) : ℤ := cost (n - j) j

/-- Kimberling's diagonal x+y=n, with x>0 and y≥0. -/
def diagonal (n : ℕ) : ℤ := ∑ j ∈ range n, entry n j

private def axisCost (n : ℕ) : ℤ := cost n 0
private def centre (n : ℕ) : ℤ := cost (n / 2) (n - n / 2)

/-- Insert a new initial point and one gap between two translated pieces. -/
private lemma splice (f g : ℕ → ℤ) (p r : ℕ)
    (hl : ∀ i < p, g (i + 1) = f i + 1)
    (hr : ∀ i < r, g (p + i + 2) = f (p + i) + 1) :
    (∑ i ∈ range (p + r + 2), g i) =
      g 0 + (∑ i ∈ range (p + r), f i) + (p + r : ℕ) + g (p + 1) := by
  have sl : (∑ i ∈ range p, g (i + 1)) = ∑ i ∈ range p, (f i + 1) :=
    sum_congr rfl fun i hi => hl i (mem_range.mp hi)
  have sr : (∑ i ∈ range r, g (p + (i + 1) + 1)) = ∑ i ∈ range r, (f (p + i) + 1) :=
    sum_congr rfl fun i hi => by rw [← Nat.add_assoc]; exact hr i (mem_range.mp hi)
  rw [sum_range_succ' g (p + r + 1), Nat.add_assoc,
    sum_range_add (fun i => g (i + 1)) p (r + 1), sum_range_succ' _ r, sl, sr,
    sum_range_add f, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.add_zero]
  ring

private lemma translated {n : ℕ} (hn : 5 ≤ n) :
    diagonal (n + 3) = diagonal n + axisCost n + axisCost (n + 3) +
      (n + 1 : ℕ) + centre (n + 3) := by
  let p := n / 2 + 1
  let r := n - n / 2
  have hl (i : ℕ) (hi : i < p) : entry (n + 3) (i + 1) = entry n i + 1 := by
    unfold p at hi
    unfold entry
    rw [show n + 3 - (i + 1) = n - i + 2 by omega,
      translate (by omega : 3 ≤ n - i) (by omega : i ≤ n - i)]
    simp
  have hr (i : ℕ) (hi : i < r) :
      entry (n + 3) (p + i + 2) = entry n (p + i) + 1 := by
    unfold p r at *
    unfold entry
    rw [show n + 3 - (n / 2 + 1 + i + 2) = n - (n / 2 + 1 + i) + 1 by omega,
      cost_swap, translate (by omega) (by omega), cost_swap]
    simp
  have he := splice _ _ p r hl hr
  have hm : entry (n + 3) (p + 1) = centre (n + 3) := by
    unfold entry centre p
    rw [show n + 3 - (n / 2 + 1 + 1) = (n + 3) / 2 by omega,
      show n / 2 + 1 + 1 = n + 3 - (n + 3) / 2 by omega]
  rw [show p + r = n + 1 by unfold p r; omega, hm, sum_range_succ (entry n) n,
    show entry n n = axisCost n by simp [entry, axisCost, cost_swap 0 n],
    show entry (n + 3) 0 = axisCost (n + 3) by simp [entry, axisCost]] at he
  unfold diagonal
  rw [he]
  ring

private lemma axis {n : ℕ} (hn : 3 ≤ n) : cost (n + 4) 0 = cost n 0 + 2 := by
  unfold cost
  dsimp
  split_ifs <;> omega

private lemma middle {n : ℕ} (hn : 5 ≤ n) : centre (n + 3) = centre n + 1 := by
  unfold centre cost
  dsimp
  split_ifs <;> omega

/-- The middle term increases by one. The axis terms account for the oscillation. -/
private lemma second {n : ℕ} (hn : 5 ≤ n) :
    diagonal (n + 6) - 2 * diagonal (n + 3) + diagonal n =
      4 + axisCost (n + 6) - axisCost n := by
  have h := translated (n := n + 3) (by omega)
  rw [middle (n := n + 3) (by omega)] at h
  have h' := translated hn
  norm_num [Nat.add_assoc] at h h' ⊢
  omega

/-- A second difference at spacing three, added to its translate, is constant. -/
theorem recurrence {n : ℕ} (hn : 5 ≤ n) :
    diagonal (n + 8) - 2 * diagonal (n + 5) + diagonal (n + 2) +
      (diagonal (n + 6) - 2 * diagonal (n + 3) + diagonal n) = 14 := by
  rw [second (n := n + 2) (by omega), second hn]
  unfold axisCost
  have ha := axis (n := n + 4) (by omega)
  have hb := axis (n := n + 2) (by omega)
  have hc := axis (n := n) (by omega)
  norm_num [Nat.add_assoc] at ha hb hc ⊢
  omega

open PowerSeries

private def gap (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - if k ≤ n then f (n - k) else 0

private lemma gap_series (k : ℕ) (f : ℕ → ℤ) :
    PowerSeries.mk f * (1 - X ^ k) = PowerSeries.mk (gap k f) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk]
  simp [gap]

private def paired (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n + if 2 ≤ n then f (n - 2) else 0

private lemma paired_series (f : ℕ → ℤ) :
    PowerSeries.mk f * (1 + X ^ 2) = PowerSeries.mk (paired f) := by
  ext n
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow', coeff_mk, coeff_mk]
  simp [paired]

private lemma tail {n : ℕ} (hn : 13 ≤ n) : paired (gap 3 (gap 3 diagonal)) n = 14 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ n by omega)
  rw [Nat.add_comm]
  have hg (f : ℕ → ℤ) (i : ℕ) : gap 3 f (i + 3) = f (i + 3) - f i := by
    simp [gap]
  unfold paired
  rw [if_pos (by omega : 2 ≤ k + 8), show k + 8 - 2 = k + 6 by omega,
    hg _ (k + 5), hg _ (k + 3), hg _ (k + 5), hg _ (k + 2), hg _ (k + 3), hg _ k]
  have he := recurrence (n := k) (by omega)
  norm_num [Nat.add_assoc] at he ⊢
  omega

private def initial (n : ℕ) : ℤ :=
  (if n = 1 then 3 else 0) + (if n = 2 then 1 else 0) + (if n = 3 then 4 else 0) +
  (if n = 5 then 4 else 0) + (if n = 7 then 1 else 0) + (if n = 8 then 1 else 0) -
  (if n = 9 then 2 else 0) + (if n = 10 then 4 else 0) - (if n = 11 then 2 else 0) +
  (if n = 12 then 2 else 0) - (if n = 13 then 2 else 0)

private lemma cleared : gap 1 (paired (gap 3 (gap 3 diagonal))) = initial := by
  funext n
  by_cases h : n < 14
  · exact (show ∀ i : Fin 14, gap 1 (paired (gap 3 (gap 3 diagonal))) i = initial i
      by decide +kernel) ⟨n, h⟩
  · have hz : initial n = 0 := by
      simp (disch := omega) [initial, if_neg]
    rw [hz, gap, if_pos (by omega : 1 ≤ n), tail (by omega), tail (by omega)]
    rfl

/-- The numerator with denominator constant term one. -/
noncomputable def numerator : PowerSeries ℤ :=
  C 3 * X ^ 1 + C 1 * X ^ 2 + C 4 * X ^ 3 + C 4 * X ^ 5 + C 1 * X ^ 7 +
  C 1 * X ^ 8 - C 2 * X ^ 9 + C 4 * X ^ 10 - C 2 * X ^ 11 +
  C 2 * X ^ 12 - C 2 * X ^ 13

private lemma initial_series : PowerSeries.mk initial = numerator := by
  ext n
  simp only [numerator, map_add, map_sub, coeff_C_mul_X_pow, coeff_mk, initial]

/-- Barker's diagonal generating function as an identity of formal power series. -/
theorem diagonal_gf :
    PowerSeries.mk diagonal * ((1 - X ^ 3) ^ 2 * (1 + X ^ 2) * (1 - X)) = numerator := by
  have h (f : ℕ → ℤ) : PowerSeries.mk f * (1 - X) = PowerSeries.mk (gap 1 f) := by
    simpa using gap_series 1 f
  rw [sq, ← mul_assoc, ← mul_assoc, ← mul_assoc, gap_series, gap_series, paired_series,
    h, cleared, initial_series]

/-- The lattice points on the diamond of taxicab radius n. -/
def shell (n : ℕ) : Finset (ℤ × ℤ) :=
  let s := Icc (-(n : ℤ)) (n : ℤ)
  (s ×ˢ s).filter fun z => z.1.natAbs + z.2.natAbs = n

def perimeter (n : ℕ) : ℤ := ∑ z ∈ shell n, (dist z.1 z.2 : ℤ)

def diamond (n : ℕ) : ℤ := ∑ i ∈ range (n + 1), perimeter i

private lemma mem_shell {z : ℤ × ℤ} {n : ℕ} :
    z ∈ shell n ↔ z.1.natAbs + z.2.natAbs = n := by
  simp only [shell, mem_filter, mem_product, mem_Icc]
  omega

/-- Rotate a half-open diagonal by a multiple of a quarter turn. -/
private def rotate (n q i : ℕ) : ℤ × ℤ :=
  let x : ℤ := ↑(n - i)
  let y : ℤ := i
  if q = 0 then (x, y) else if q = 1 then (-y, x) else
    if q = 2 then (-x, -y) else (y, -x)

private lemma rotation_injective {n : ℕ} :
    Set.InjOn (fun a : ℕ × ℕ => rotate n a.1 a.2) ↑(range 4 ×ˢ range n) := by
  rintro ⟨q, i⟩ hi ⟨r, j⟩ hj he
  simp only [mem_coe, mem_product, mem_range] at hi hj
  simp only [rotate] at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega

private lemma rotation_surjective {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) (hz : z ∈ shell n) :
    ∃ a, ∃ _ : a ∈ range 4 ×ˢ range n, rotate n a.1 a.2 = z := by
  obtain ⟨x, y⟩ := z
  rw [mem_shell] at hz
  dsimp at hz
  by_cases h₀ : 0 < x ∧ 0 ≤ y
  · refine ⟨(0, y.natAbs), ?_, ?_⟩ <;> simp [rotate] <;> omega
  by_cases h₁ : x ≤ 0 ∧ 0 < y
  · refine ⟨(1, x.natAbs), ?_, ?_⟩ <;> simp [rotate, abs_of_nonpos h₁.1] <;> omega
  by_cases h₂ : x < 0 ∧ y ≤ 0
  · refine ⟨(2, y.natAbs), ?_, ?_⟩ <;> simp [rotate, abs_of_nonpos h₂.2] <;> omega
  · refine ⟨(3, x.natAbs), ?_, ?_⟩ <;> simp [rotate] <;> omega

theorem four_sides (n : ℕ) : perimeter n = 4 * diagonal n := by
  by_cases hn : n = 0
  · subst n
    have hs : shell 0 = {(0, 0)} := by
      ext z
      simp [mem_shell, Prod.ext_iff]
    simp [perimeter, hs, diagonal, dist, cost]
  have h : (∑ a ∈ range 4 ×ˢ range n, entry n a.2) = perimeter n := by
    apply sum_bij (fun a _ => rotate n a.1 a.2)
    · rintro ⟨q, i⟩ hi
      simp only [mem_product, mem_range] at hi
      rw [mem_shell]
      simp only [rotate]
      split_ifs <;> simp <;> omega
    · exact fun _ h₁ _ h₂ he => rotation_injective h₁ h₂ he
    · exact rotation_surjective (n := n) (by omega)
    · rintro ⟨q, i⟩ _
      simp only [rotate, dist, entry]
      split_ifs <;> simp [cost_swap]
  rw [← h, sum_product]
  simp [diagonal]

noncomputable def denominator : PowerSeries ℤ :=
  (1 - X ^ 3) ^ 2 * (1 + X ^ 2) * (1 - X)

/-- The whole boundary consists of four disjoint rotated diagonals for n > 0. -/
theorem perimeter_gf : PowerSeries.mk perimeter * denominator = C 4 * numerator := by
  have h : PowerSeries.mk perimeter = C 4 * PowerSeries.mk diagonal := by
    ext n
    rw [coeff_C_mul, coeff_mk, coeff_mk, four_sides]
  rw [h, mul_assoc, denominator, diagonal_gf]

/-- Summing the disjoint shells supplies one further factor of 1−X. -/
theorem diamond_gf :
    PowerSeries.mk diamond * ((1 - X) * denominator) = C 4 * numerator := by
  have h : gap 1 diamond = perimeter := by
    funext n
    cases n with
    | zero => simp [gap, diamond]
    | succ n => simp [gap, diamond, sum_range_succ]
  have hs : PowerSeries.mk diamond * (1 - X) = PowerSeries.mk perimeter := by
    simpa [h] using gap_series 1 diamond
  rw [← mul_assoc, hs, perimeter_gf]

end KnightDiagonal
