import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A binary Stirling transform (MathOverflow 486535)

A division - free array C records a row before the last unrestricted
Stirling step. The dyadic sum of any test function on its columns can be
expressed by an ordinary Stirling transform on matchings.
-/

namespace DyadicStirling

open Finset

/-- Number of ones in the binary expansion. -/
def wt (i : ℕ) : ℕ :=
  if i = 0 then 0 else wt (i / 2) + i % 2
termination_by i
decreasing_by omega

@[simp] theorem wt_zero : wt 0 = 0 := by rw [wt, if_pos rfl]

@[simp] theorem wt_even (i : ℕ) : wt (2 * i) = wt i := by
  by_cases e : i = 0
  · simp [e]
  conv => lhs; rw [wt, if_neg (by omega)]
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, Nat.add_zero]

@[simp] theorem wt_odd (i : ℕ) : wt (2 * i + 1) = wt i + 1 := by
  conv => lhs; rw [wt, if_neg (by omega)]
  rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

def C (i k : ℕ) : ℕ :=
  if i = 0 then if k = 1 then 1 else 0
  else k * C (i / 2) k + if i % 2 = 1 then C (i / 2) (k - 1) else 0
termination_by i
decreasing_by all_goals omega

theorem C_zero (k : ℕ) : C 0 k = if k = 1 then 1 else 0 := by rw [C, if_pos rfl]

theorem C_even (i k : ℕ) : C (2 * i) k = k * C i k := by
  by_cases e : i = 0
  · subst i; rw [Nat.mul_zero, C_zero]; split <;> simp_all
  conv => lhs; rw [C, if_neg (by omega)]
  rw [show 2 * i / 2 = i by omega, if_neg (by omega : ¬2 * i % 2 = 1), Nat.add_zero]

theorem C_odd (i k : ℕ) : C (2 * i + 1) k = k * C i k + C i (k - 1) := by
  conv => lhs; rw [C, if_neg (by omega)]
  rw [show (2 * i + 1) / 2 = i by omega, if_pos (by omega : (2 * i + 1) % 2 = 1)]

private theorem binary (P : ℕ → Prop) (z : P 0)
    (l : ∀ i, P i → P (2 * i)) (r : ∀ i, P i → P (2 * i + 1)) : ∀ i, P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 0
    · exact e ▸ z
    have t := ih (i / 2) (by omega)
    rcases show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega with a | a
    · exact a.symm ▸ l _ t
    · exact a.symm ▸ r _ t

@[simp] theorem C_nil : ∀ i, C i 0 = 0 := by
  apply binary
  · simp [C_zero]
  · intro i _; simp [C_even]
  · intro i h; simp [C_odd, h]

@[simp] theorem C_first : ∀ i, C i 1 = 1 := by
  apply binary
  · simp [C_zero]
  · intro i h; simp [C_even, h]
  · intro i h; simp [C_odd, h]

theorem support : ∀ i k, wt i + 1 < k → C i k = 0 := by
  apply binary
  · intro k h; simp only [wt_zero] at h; rw [C_zero, if_neg (by omega)]
  · intro i ih k h
    rw [wt_even] at h
    rw [C_even, ih _ h, mul_zero]
  · intro i ih k h
    rw [wt_odd] at h
    rw [C_odd, ih k (by omega), ih (k - 1) (by omega), mul_zero, add_zero]

def T (i k : ℕ) := k * C i k + C i (k - 1)

/-- Natural - number form of the array in the question, including its
right boundary. The last equation clears the nonzero divisor k. -/
structure Rules (t : ℕ → ℕ → ℕ) : Prop where
  outside : ∀ i k, wt i + 2 < k → t i k = 0
  seed : t 0 2 = 1
  first : ∀ i, t i 1 = 1
  odd : ∀ i k, 1 ≤ k → k + 1 ≤ wt (2 * i + 1) + 2 →
    t (2 * i + 1) (k + 1) = (k + 1) * t i (k + 1) + t i k
  even : ∀ i k, 0 < i → 1 ≤ k → k + 1 ≤ wt (2 * i) + 2 →
    k * t (2 * i) (k + 1) + t (2 * i) k + t i k = k * ((k + 1) * t i (k + 1) + t i k)

theorem rules : Rules T where
  outside i k h := by simp [T, support i k (by omega), support i (k - 1) (by omega)]
  seed := by simp [T, C_zero]
  first i := by simp [T]
  odd i k _ _ := by simp only [T, C_odd, Nat.add_sub_cancel]
  even i k _ hk _ := by
    simp only [T, C_even, Nat.add_sub_cancel]
    have e : k - 1 + 1 = k := by omega
    nlinarith only [congrArg (· * C i (k - 1)) e]

/-- No condition on column zero is needed for uniqueness on the stated domain. -/
theorem Rules.unique {t : ℕ → ℕ → ℕ} (h : Rules t) (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    t i k = T i k := by
  induction k, hk using Nat.le_induction generalizing i with
  | base => rw [h.first, rules.first]
  | succ k hk ih =>
    induction i using Nat.strong_induction_on with
    | h i small =>
      by_cases out : wt i + 2 < k + 1
      · rw [h.outside i _ out, rules.outside i _ out]
      have inside := not_lt.mp out
      by_cases z : i = 0
      · subst i
        rw [wt_zero] at inside
        rw [show k + 1 = 2 by omega, h.seed, rules.seed]
      obtain ⟨j, e⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
      rcases e with rfl | rfl
      · have a := h.even j k (by omega) hk inside
        have b := rules.even j k (by omega) hk inside
        rw [small j (by omega), ih j, ih (2 * j)] at a
        apply Nat.eq_of_mul_eq_mul_left hk
        omega
      · rw [h.odd j k hk inside, rules.odd j k hk inside, small j (by omega), ih j]

/-- In particular, the division in the even branch of the original program
is exact, and the natural - number subtraction does not truncate. -/
theorem Rules.even_div {t : ℕ → ℕ → ℕ} (h : Rules t) (i k : ℕ)
    (hi : 0 < i) (hk : 1 ≤ k) (hw : k + 1 ≤ wt (2 * i) + 2) :
    k ∣ t (2 * i) k + t i k ∧
    t (2 * i) (k + 1) + (t (2 * i) k + t i k) / k = (k + 1) * t i (k + 1) + t i k := by
  have e := h.even i k hi hk hw
  rw [add_assoc] at e
  have div : k ∣ t (2 * i) k + t i k := by
    apply (Nat.dvd_add_right (dvd_mul_right k (t (2 * i) (k + 1)))).mp
    rw [e]
    exact dvd_mul_right _ _
  refine ⟨div, Nat.eq_of_mul_eq_mul_left hk ?_⟩
  rw [mul_add, Nat.mul_div_cancel' div, e]

abbrev Test := ℕ → ℕ

def dot (r : Test) (m : ℕ) (f : Test) := ∑ k ∈ range (m + 1), r k * f k

def ordinary (f : Test) (k : ℕ) := k * f k + f (k + 1)

def doubled (f : Test) (k : ℕ) := 2 * k * f k + f (k + 1)

private theorem transfer {r s : Test} {m : ℕ} (stop : r (m + 1) = 0) (z : s 0 = 0)
    (step : ∀ k, s (k + 1) = (k + 1) * r (k + 1) + r k) (f : Test) :
    dot s (m + 1) f = dot r m (ordinary f) := by
  have move : (∑ k ∈ range (m + 1), (k + 1) * r (k + 1) * f (k + 1)) =
      ∑ k ∈ range (m + 1), k * r k * f k := by
    have a := sum_range_succ' (fun k => k * r k * f k) (m + 1)
    rw [sum_range_succ, stop] at a
    simpa using a.symm
  unfold dot
  rw [sum_range_succ', z, zero_mul, add_zero]
  simp only [step, add_mul (_ * _) _ _, sum_add_distrib, move, ordinary, mul_add]
  congr 1
  exact sum_congr rfl fun k _ => by ring

def score (i : ℕ) (f : Test) := dot (C i) (wt i + 1) f

theorem odd_score (i : ℕ) (f : Test) : score (2 * i + 1) f = score i (ordinary f) := by
  unfold score
  rw [wt_odd]
  exact transfer (support i _ (by omega)) (C_nil _) (fun k => by simp [C_odd]) f

theorem fork (i : ℕ) (f : Test) :
    score (2 * i) f + score (2 * i + 1) f = score i (doubled f) := by
  rw [odd_score]
  simp only [score, wt_even, dot, C_even, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold ordinary doubled; ring

def rowSum (t : ℕ → ℕ → ℕ) (i : ℕ) := ∑ k ∈ range (wt i + 2), t i (k + 1)

theorem row_score {t : ℕ → ℕ → ℕ} (h : Rules t) (i : ℕ) :
    rowSum t i = score i (fun k => k + 1) := by
  have e := odd_score i (fun _ => 1)
  have he : ordinary (fun _ => 1) = fun k => k + 1 := by funext; simp [ordinary]
  rw [he] at e
  rw [← e]
  unfold score dot rowSum
  rw [wt_odd, sum_range_succ' _ (wt i + 1 + 1), C_nil, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [h.unique (k + 1) (by omega), mul_one, C_odd]
  rfl

def block (n : ℕ) (f : Test) := ∑ i ∈ range (2 ^ n), score i f

private theorem twice (g : Test) (m : ℕ) :
    ∑ i ∈ range (m * 2), g i = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ _ m, mul_comm m 2, add_assoc]

theorem block_succ (n : ℕ) (f : Test) : block (n + 1) f = block n (doubled f) := by
  unfold block
  rw [pow_succ, twice]
  exact sum_congr rfl fun _ _ => fork _ _

def stir (n : ℕ) (f : Test) := dot (Nat.stirlingSecond n) n f

theorem stir_succ (n : ℕ) (f : Test) : stir (n + 1) f = stir n (ordinary f) :=
  transfer (Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n))
    (Nat.stirlingSecond_succ_zero n) (Nat.stirlingSecond_succ_succ n) f

def shift (f : Test) (k : ℕ) := f (k + 1)

/-- Sum f(number of blocks) over partitions into singletons and pairs.
Distinguish whether the largest point is alone or paired. -/
def pairs (f : Test) : ℕ → ℕ
  | 0 => f 0
  | 1 => f 1
  | n + 2 => pairs (shift f) (n + 1) + (n + 1) * pairs (shift f) n

private theorem pair_step (f : Test) (n : ℕ) :
    pairs f (n + 2) = pairs (shift f) (n + 1) + (n + 1) * pairs (shift f) n := by rw [pairs]

private theorem linear (n a : ℕ) (f g : Test) :
    pairs (fun k => f k + a * g k) n = pairs f n + a * pairs g n := by
  induction n using Nat.twoStepInduction generalizing f g with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    have e : shift (fun k => f k + a * g k) = fun k => shift f k + a * shift g k := rfl
    rw [pair_step, pair_step f, pair_step g, e, jh, ih]
    ring

/-- The matching transform intertwines the two Stirling steps. -/
theorem intertwine (f : Test) : ordinary (pairs f) = pairs (doubled f) := by
  funext n
  unfold ordinary
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp [pairs, doubled]
  | one => simp [pairs, doubled, shift]; ring
  | more n ih jh =>
    have e : shift (doubled f) = fun k => doubled (shift f) k + 2 * shift f k := by
      funext k
      unfold shift doubled
      ring
    rw [pair_step f n, pair_step f (n + 1), pair_step (doubled f) n, e,
      linear, linear, ← jh, ← ih]
    ring

/-- Every test on the binary rows reduces to an ordinary Stirling transform. -/
theorem dyadic (n : ℕ) (f : Test) : block n f = stir (n + 1) (pairs f) := by
  induction n generalizing f with
  | zero => simp [block, score, stir, dot, C_zero, Nat.stirlingSecond, sum_range_succ, pairs]
  | succ n ih => rw [block_succ, ih, stir_succ (n + 1), intertwine]

/-- A001475 at positive indices. Index zero is unused. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => a (n + 2) + (n + 3) * a (n + 1)

def involutions (n : ℕ) := pairs (fun _ => 1) n

theorem inv_step (n : ℕ) :
    involutions (n + 2) = involutions (n + 1) + (n + 1) * involutions n := by
  unfold involutions
  rw [pair_step]
  rfl

theorem twice_a (n : ℕ) : 2 * a (n + 1) = involutions (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih jh =>
    rw [a, inv_step (n + 2), mul_add, mul_left_comm 2 (n + 1 + 1 + 1), ih, jh]

theorem pair_weight (n : ℕ) : pairs (fun k => k + 1) n = a (n + 1) := by
  have e : (fun k => k + 1) = fun k => (1 : ℕ) + 1 * id k := by funext; simp [add_comm]
  have d : doubled (fun _ => 1) = fun k => (1 : ℕ) + 2 * id k := by
    funext k
    simp [doubled, add_comm]
  have u := congrFun (intertwine (fun _ => 1)) n
  rw [ordinary, d, linear] at u
  rw [e, linear]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_a, inv_step]
  unfold involutions
  nlinarith only [u]

/-- The dyadic sum in the question, with precisely the listed row lengths. -/
def s (t : ℕ → ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (2 ^ n), rowSum t i

/-- The summation runs from column one through n + 1. -/
def b (n : ℕ) :=
  ∑ k ∈ range (n + 1), Nat.stirlingSecond (n + 1) (k + 1) * a (k + 2)

theorem conjecture {t : ℕ → ℕ → ℕ} (h : Rules t) (n : ℕ) : s t n = b n := by
  have e : s t n = block n (fun k => k + 1) := sum_congr rfl fun _ _ => row_score h _
  rw [e, dyadic, stir, dot, sum_range_succ', Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
  exact sum_congr rfl fun k _ => congrArg (_ * ·) (pair_weight (k + 1))

theorem solution (n : ℕ) : s T n = b n := conjecture rules n

end DyadicStirling
