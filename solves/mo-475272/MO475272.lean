import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A strict weighted binomial inequality (MathOverflow 475272)

Separate the left prefix sum and the shifted right convolution. They
move in opposite directions as the first tail parameter is introduced.
All indices below start at zero. Prefix sums and products use ℚ.
-/

namespace BinomialOrder

open Finset

abbrev Seq := ℕ → ℚ

def dot (N : ℕ) (f g : Seq) := ∑ i ∈ range (N + 1), f i * g i

def minor (f g : Seq) (i j : ℕ) := f i * g j - f j * g i

def Ordered (N : ℕ) (f g : Seq) := ∀ i j, i ≤ j → j ≤ N → 0 ≤ minor f g i j

variable {N : ℕ} {f g u v : Seq}

private theorem expansion (N : ℕ) (f g u v : Seq) :
    (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), minor f g i j * minor u v i j) =
    2 * (dot N f u * dot N g v - dot N f v * dot N g u) := by
  have e (i j : ℕ) :
      minor f g i j * minor u v i j =
        (f i * u i) * (g j * v j) - (f i * v i) * (g j * u j) -
        (g i * u i) * (f j * v j) + (g i * v i) * (f j * u j) := by unfold minor; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum, dot]
  ring

private theorem paired (h : Ordered N f g) (t : Ordered N u v)
    (i : ℕ) (hi : i ∈ range (N + 1)) (j : ℕ) (hj : j ∈ range (N + 1)) :
    0 ≤ minor f g i j * minor u v i j := by
  rw [mem_range] at hi hj
  rcases le_total i j with le | le
  · exact mul_nonneg (h i j le (by omega)) (t i j le (by omega))
  · have e := mul_nonneg (h j i le (by omega)) (t j i le (by omega))
    unfold minor at *
    nlinarith only [e]

theorem Ordered.compare (h : Ordered N f g) (t : Ordered N u v) :
    dot N f v * dot N g u ≤ dot N f u * dot N g v := by
  have e := sum_nonneg fun i hi => sum_nonneg (paired h t i hi)
  rw [expansion] at e
  linarith

theorem Ordered.strict (h : Ordered N f g) (t : Ordered N u v)
    (hn : 1 ≤ N) (hf : 0 < minor f g 0 1) (hu : 0 < minor u v 0 1) :
    dot N f v * dot N g u < dot N f u * dot N g v := by
  have e := sum_pos' (fun i hi => sum_nonneg (paired h t i hi))
    ⟨0, by simp, sum_pos' (paired h t 0 (by simp))
      ⟨1, mem_range.mpr (by omega), mul_pos hf hu⟩⟩
  rw [expansion] at e
  linarith

theorem Ordered.weight (h : Ordered N f g) (w : Seq) (hw : ∀ i, 0 ≤ w i) :
    Ordered N (fun i => f i * w i) (fun i => g i * w i) := by
  intro i j le b
  have e := mul_nonneg (h _ _ le b) (mul_nonneg (hw i) (hw j))
  unfold minor at *
  nlinarith only [e]

/-- Partial summation preserves the order of a pair of sequences. -/
def pre (f : Seq) (i : ℕ) := ∑ j ∈ range (i + 1), f j

theorem Ordered.prefix (h : Ordered N f g) : Ordered N (pre f) (pre g) := by
  intro i j le b
  induction j, le using Nat.le_induction with
  | base => simp [minor]
  | succ j le ih =>
    have e : pre f i * g (j + 1) - f (j + 1) * pre g i ≥ 0 := by
      rw [pre, pre, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_nonneg fun k hk => h k (j + 1) ((mem_range.mp hk).trans_le (by omega)).le b
    have a := ih (by omega)
    unfold minor at *
    rw [show pre f (j + 1) = pre f j + f (j + 1) from sum_range_succ _ _,
      show pre g (j + 1) = pre g j + g (j + 1) from sum_range_succ _ _]
    linarith

def P (p i : ℕ) : ℚ := (i + p).choose p

def Z (q i : ℕ) : ℚ := (i + q).choose (q + 1)

theorem pos (p i : ℕ) : 0 < P p i := by
  unfold P
  exact_mod_cast Nat.choose_pos (by omega : p ≤ i + p)

@[simp] theorem P_zero (p : ℕ) : P p 0 = 1 := by simp [P]

theorem mono (p : ℕ) : Monotone (P p) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold P
  rw [show i.succ + p = (i + p).succ by omega]
  exact_mod_cast Nat.choose_le_succ _ _

private theorem advance (p i : ℕ) :
    ((i : ℚ) + 1) * P p (i + 1) = (i + p + 1 : ℚ) * P p i := by
  have e := Nat.choose_mul_succ_eq (i + p) p
  rw [show i + p + 1 - p = i + 1 by omega] at e
  unfold P
  rw [show i + 1 + p = i + p + 1 by omega, mul_comm, mul_comm (_ + _ + _ : ℚ)]
  exact_mod_cast e.symm

theorem concave (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    P p (j + 1) * P p i ≤ P p (i + 1) * P p j := by
  apply le_of_mul_le_mul_left _ (show 0 < ((i : ℚ) + 1) * (j + 1) by positivity)
  have e : (0 : ℚ) ≤ (j : ℚ) - i := sub_nonneg.mpr (by exact_mod_cast h)
  calc
    _ = ((i : ℚ) + 1) * (j + p + 1) * P p i * P p j := by
      linear_combination ((i : ℚ) + 1) * P p i * advance p j
    _ ≤ ((j : ℚ) + 1) * (i + p + 1) * P p i * P p j := by
      have u := mul_nonneg (mul_nonneg (mul_nonneg e (Nat.cast_nonneg (α := ℚ) p))
        (pos p i).le) (pos p j).le
      linarith
    _ = _ := by linear_combination -((j : ℚ) + 1) * P p j * advance p i

@[simp] theorem Z_zero (q : ℕ) : Z q 0 = 0 := by
  simp [Z]

@[simp] theorem Z_succ (q i : ℕ) : Z q (i + 1) = P (q + 1) i := by
  unfold Z P
  rw [show i + 1 + q = i + (q + 1) by omega]

private theorem scale_Z (q i : ℕ) :
    ((q : ℚ) + 1) * Z q i = i * P q i := by
  have e := Nat.choose_succ_right_eq (i + q) q
  rw [Nat.add_sub_cancel] at e
  unfold Z P
  rw [mul_comm, mul_comm (i : ℚ)]
  exact_mod_cast e

private theorem hockey (p i : ℕ) : pre (P p) i = P (p + 1) i := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    rw [show pre (P p) (i + 1) = pre (P p) i + P p (i + 1) from sum_range_succ _ _, ih]
    unfold P
    rw [show i + 1 + (p + 1) = (i + (p + 1)).succ by omega, show i + 1 + p = i + (p + 1) by omega]
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

private theorem scale_pre (p i : ℕ) :
    ((p : ℚ) + 1) * pre (P p) i = (i + p + 1 : ℚ) * P p i := by
  rw [hockey, ← Z_succ, scale_Z, Nat.cast_add, Nat.cast_one, advance]

def K (p q i : ℕ) := P p i * Z q i
def U (p q i : ℕ) := pre (P p) i * P q i

theorem K_nonneg (p q i : ℕ) : 0 ≤ K p q i := by
  obtain _ | i := i
  · simp [K]
  · rw [K, Z_succ]
    exact mul_nonneg (pos _ _).le (pos _ _).le

private theorem K_concave (p q : ℕ) {i j : ℕ} (h : i ≤ j) :
    K p q (j + 1) * K p q i ≤ K p q (i + 1) * K p q j := by
  obtain _ | i := i
  · have e := mul_nonneg (K_nonneg p q 1) (K_nonneg p q j)
    simpa [K] using e
  obtain _ | j := j
  · omega
  simp only [K, Z_succ]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (P p (i.succ + 1))]
  exact mul_le_mul (concave p h) (concave (q + 1) (Nat.le_of_succ_le_succ h))
    (mul_nonneg (pos _ _).le (pos _ _).le) (mul_nonneg (pos _ _).le (pos _ _).le)

def tail (p N i : ℕ) := P p (N - i)
def raised (p N i : ℕ) := P p (N - i + 1)

private theorem tails (b N : ℕ) : Ordered N (tail b N) (raised b N) := by
  intro i j h _
  exact sub_nonneg.mpr (by
    unfold tail raised
    rw [mul_comm, mul_comm (P b (N - i))]
    exact concave b (by omega : N - j ≤ N - i))

private theorem tails_strict (b N : ℕ) (hb : 0 < b) (hn : 1 ≤ N) :
    0 < minor (tail b N) (raised b N) 0 1 := by
  obtain _ | n := N
  · omega
  have e : 0 < (b : ℚ) * P b n * P b (n + 1) :=
    mul_pos (mul_pos (by exact_mod_cast hb) (pos _ _)) (pos _ _)
  unfold minor tail raised
  rw [Nat.sub_zero, Nat.add_sub_cancel]
  apply pos_of_mul_pos_right _ (show (0 : ℚ) ≤ (n + 1) * (n + 2) by positivity)
  have h1 := advance b n
  have h2 := advance b (n + 1)
  push_cast at h2
  have h : ((n : ℚ) + 1) * (n + 2) *
      (P b (n + 1) * P b (n + 1) - P b n * P b (n + 1 + 1)) = b * P b n * P b (n + 1) := by
    linear_combination ((n : ℚ) + 2) * P b (n + 1) * h1 - ((n : ℚ) + 1) * P b n * h2
  exact h.trans_gt e

/-- At the baseline a = 0 the successive weight ratio is proportional
to i / (i + p + 1). Clearing denominators also handles i = 0. -/
private theorem base_order (p q N : ℕ) : Ordered N (U p q) (K p q) := by
  intro i j h _
  let R := fun i => P p i * P q i
  have hu (i : ℕ) : ((p : ℚ) + 1) * U p q i = (i + p + 1 : ℚ) * R i := by
    rw [U, ← mul_assoc, scale_pre, mul_assoc]
  have hk (i : ℕ) : ((q : ℚ) + 1) * K p q i = i * R i := by
    rw [K, mul_left_comm, scale_Z]
    unfold R
    ring
  have e : ((p : ℚ) + 1) * ((q : ℚ) + 1) * minor (U p q) (K p q) i j =
      ((j : ℚ) - i) * (p + 1) * R i * R j := by
    unfold minor
    rw [mul_sub, mul_mul_mul_comm, hu, hk, mul_mul_mul_comm _ _ (U p q j), hu, hk]
    ring
  have hr (i : ℕ) : 0 < R i := mul_pos (pos _ _) (pos _ _)
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℚ) < (p + 1) * (q + 1) by positivity)
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
    (by positivity)) (hr _).le) (hr _).le

def W (p q a N i : ℕ) := pre (fun k => P p k * tail a N k) i * P q i

theorem left_order (p q a N : ℕ) : Ordered N (W p q a N) (U p q) := by
  have h : Ordered N (fun k => P p k * tail a N k) (P p) := by
    intro i j le _
    have v := mul_nonneg (mul_nonneg (pos p i).le (pos p j).le)
      (sub_nonneg.mpr (mono a (by omega : N - j ≤ N - i)))
    unfold minor tail
    nlinarith only [v]
  exact h.prefix.weight _ (fun i => (pos q i).le)

def shifted (p q N i : ℕ) : ℚ := if i < N then K p q (i + 1) else 0

theorem right_order (p q N : ℕ) : Ordered N (shifted p q N) (K p q) := by
  intro i j le _
  unfold minor shifted
  by_cases e : j < N
  · rw [if_pos (le.trans_lt e), if_pos e]
    exact sub_nonneg.mpr (K_concave _ _ le)
  rw [if_neg e, zero_mul, sub_zero]
  split
  · exact mul_nonneg (K_nonneg _ _ _) (K_nonneg _ _ _)
  · simp

/-- After subtracting one from k and s, the upper endpoint is N = t - 1.
The shape parameters are p = i - 1, q = j - 2, a = l₁ - i and b = l₂ - j + 1. -/
def nested (N p q a : ℕ) (B : Seq) :=
  ∑ k ∈ range (N + 1), P p k * tail a N k *
    ∑ s ∈ range (N + 1) with k ≤ s, P q s * B s

def first (N p q a b : ℕ) := nested N p q a (tail b N)
def third (N p q a b : ℕ) := nested N p q a (raised b N)

def second (N p q a b : ℕ) :=
  ∑ k ∈ range (N + 1), K p q k * raised a N k * raised b N k

def fourth (N p q a b : ℕ) :=
  ∑ k ∈ range (N + 1), K p q k * tail a N k * tail b N k

private theorem exchange (N p q a : ℕ) (B : Seq) :
    nested N p q a B = dot N (W p q a N) B := by
  unfold nested dot
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  unfold W pre
  rw [sum_mul, sum_mul, ← sum_filter]
  have e : {k ∈ range (N + 1) | k ≤ i} = range (i + 1) := by
    ext k
    simp only [mem_filter, mem_range] at *
    omega
  rw [e]
  exact sum_congr rfl fun _ _ => by ring

private theorem shift_sum (N p q a b : ℕ) :
    second N p q a b =
      dot N (fun i => shifted p q N i * tail b N i) (tail a N) := by
  unfold second dot
  rw [sum_range_succ', sum_range_succ (fun i => shifted p q N i * tail b N i * tail a N i),
    show K p q 0 = 0 by simp [K], show shifted p q N N = 0 by simp [shifted]]
  simp only [zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  unfold shifted raised tail
  rw [if_pos h, show N - (i + 1) + 1 = N - i by omega]
  ring

private theorem right_compare (N p q a b : ℕ) :
    second N p q 0 b * fourth N p q a b ≤
      second N p q a b * fourth N p q 0 b := by
  have ord : Ordered N (tail a N) (tail 0 N) := by
    intro i j le _
    have u := mono a (by omega : N - j ≤ N - i)
    simpa [minor, tail, P] using (sub_nonneg.mpr u)
  have ord' := (right_order p q N).weight (tail b N) (fun i => (pos _ _).le)
  have e := ord'.compare ord
  rw [shift_sum, shift_sum]
  have eq (m : ℕ) : fourth N p q m b =
      dot N (fun i => K p q i * tail b N i) (tail m N) :=
    sum_congr rfl fun i _ => by ring
  rwa [eq, eq]

private theorem W_zero (p q N : ℕ) : W p q 0 N = U p q := by
  funext i
  simp [W, U, tail, P, pre]

private theorem left_compare (N p q a b : ℕ) :
    third N p q a b * first N p q 0 b ≤ first N p q a b * third N p q 0 b := by
  simp only [third, first, exchange, W_zero]
  exact (left_order p q a N).compare (tails b N)

private theorem strict_base (p q b : ℕ) (hn : 1 ≤ N) (hb : 1 ≤ b) :
    third N p q 0 b * fourth N p q 0 b < first N p q 0 b * second N p q 0 b := by
  have u : 0 < minor (U p q) (K p q) 0 1 := by
    simp [minor, U, hockey, K, show 0 < P p 1 from pos p 1]
  have e := (base_order p q N).strict (tails b N) hn u (tails_strict b N hb hn)
  simp only [third, first, exchange, W_zero, second, fourth]
  simpa only [dot, tail, raised, show P 0 = (fun _ => 1) by funext; simp [P], mul_one]
    using e

theorem first_pos (N p q a b : ℕ) : 0 < first N p q a b := by
  rw [first, exchange]
  apply sum_pos _ (nonempty_range_iff.mpr (by omega))
  intro i _
  unfold W pre tail
  refine mul_pos (mul_pos ?_ (pos _ _)) (pos _ _)
  exact sum_pos (fun _ _ => mul_pos (pos _ _) (pos _ _)) (nonempty_range_iff.mpr (by omega))

theorem fourth_pos (p q a b : ℕ) (hn : 1 ≤ N) : 0 < fourth N p q a b := by
  apply sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (K_nonneg _ _ _) (pos _ _).le) (pos _ _).le
  refine ⟨1, mem_range.mpr (by omega), mul_pos (mul_pos ?_ (pos _ _)) (pos _ _)⟩
  simp [K, pos]

/-- The strict form on the nondegenerate parameter range. -/
theorem strict (N p q a b : ℕ) (hn : 1 ≤ N) (hb : 1 ≤ b) :
    0 < first N p q a b * second N p q a b - third N p q a b * fourth N p q a b := by
  have f := first_pos N p q a b
  have h := fourth_pos p q a b hn
  have f0 := first_pos N p q 0 b
  have h0 := fourth_pos p q 0 b hn
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ (mul_pos f0 h0).le
  calc
    _ = (third N p q a b * first N p q 0 b) * (fourth N p q 0 b * fourth N p q a b) := by ring
    _ ≤ (first N p q a b * third N p q 0 b) * (fourth N p q 0 b * fourth N p q a b) :=
      mul_le_mul_of_nonneg_right (left_compare _ _ _ _ _) (mul_pos h0 h).le
    _ = (third N p q 0 b * fourth N p q 0 b) * (first N p q a b * fourth N p q a b) := by ring
    _ < (first N p q 0 b * second N p q 0 b) * (first N p q a b * fourth N p q a b) :=
      mul_lt_mul_of_pos_right (strict_base p q b hn hb) (mul_pos f h)
    _ = (second N p q 0 b * fourth N p q a b) * (first N p q 0 b * first N p q a b) := by ring
    _ ≤ (second N p q a b * fourth N p q 0 b) * (first N p q 0 b * first N p q a b) :=
      mul_le_mul_of_nonneg_right (right_compare _ _ _ _ _) (mul_pos f0 f).le
    _ = _ := by ring

def diff (N p q a b : ℕ) :=
  first N p q a b * second N p q a b - third N p q a b * fourth N p q a b

@[simp] theorem short (p q a b : ℕ) : diff 0 p q a b = 0 := by
  simp [diff, fourth, second, K]

/-- For t = 0 all four sums are empty. When j = 1 the lower index j - 2
in both nested sums is negative, giving zero by the binomial convention. -/
def difference (t i j l₁ l₂ : ℕ) : ℚ :=
  if t = 0 ∨ j = 1 then 0
  else diff (t - 1) (i - 1) (j - 2) (l₁ - i) (l₂ - j + 1)

theorem wang (t i j l₁ l₂ : ℕ) (_hi : 1 ≤ i) (_hi' : i ≤ l₁) (hj : 1 ≤ j) (_hj' : j ≤ l₂) :
    0 ≤ difference t i j l₁ l₂ ∧
    (difference t i j l₁ l₂ = 0 ↔ t ≤ 1 ∨ j = 1) := by
  by_cases h : t ≤ 1 ∨ j = 1
  · have e : difference t i j l₁ l₂ = 0 := by
      unfold difference
      split
      · rfl
      · rw [show t - 1 = 0 by omega, short]
    simp [e, h]
  have e : 0 < difference t i j l₁ l₂ := by
    rw [difference, if_neg (by omega)]
    exact strict _ _ _ _ _ (by omega) (by omega)
  exact ⟨e.le, iff_of_false e.ne' h⟩

/-- Source sums (1) and (3), with k + 1 and s + 1 as the one-based indices.
In the j=1 case the lower binomial index j - 2 is negative. -/
def doubleSum (t i j l₁ l₂ δ : ℕ) : ℚ :=
  ∑ k ∈ range t,
    ((k + 1 + i - 2).choose (i - 1) : ℚ) * (t - (k + 1) + (l₁ - i)).choose (l₁ - i) *
    ∑ s ∈ range t with k ≤ s,
      (if j = 1 then 0 else ((s + 1 + j - 3).choose (j - 2) : ℚ)) *
        (t - (s + 1) + (l₂ - j + 1) + δ).choose (l₂ - j + 1)

/-- Source sums (4) and (2). Both upper tail indices increase by δ. -/
def singleSum (t i j l₁ l₂ δ : ℕ) : ℚ :=
  ∑ k ∈ range t,
    ((k + 1 + i - 2).choose (i - 1) : ℚ) * (k + 1 + j - 3).choose (j - 1) *
      (t - (k + 1) + (l₁ - i) + δ).choose (l₁ - i) * (t - (k + 1) + (l₂ - j + 1) + δ).choose (l₂ - j + 1)

def expression (t i j l₁ l₂ : ℕ) : ℚ :=
  doubleSum t i j l₁ l₂ 0 * singleSum t i j l₁ l₂ 1 -
  doubleSum t i j l₁ l₂ 1 * singleSum t i j l₁ l₂ 0

theorem reindex (t i j l₁ l₂ : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    expression t i j l₁ l₂ = difference t i j l₁ l₂ := by
  cases t with
  | zero => simp [expression, doubleSum, singleSum, difference]
  | succ N =>
    by_cases e : j = 1
    · simp [difference, expression, doubleSum, e]
    have a (k : ℕ) : k + 1 + i - 2 = k + (i - 1) := by omega
    have b (k : ℕ) : k + 1 + j - 3 = k + (j - 2) := by omega
    have c : j - 1 = j - 2 + 1 := by omega
    have d (k m : ℕ) : N - k + m + 1 = N - k + 1 + m := by omega
    simp only [expression, doubleSum, singleSum, a, b, c, if_neg e,
      Nat.succ_sub_succ_eq_sub, Nat.add_zero, d]
    rw [difference, if_neg (by omega), Nat.succ_sub_one]
    rfl

theorem solution (t i j l₁ l₂ : ℕ) (hi : 1 ≤ i) (hi' : i ≤ l₁) (hj : 1 ≤ j) (hj' : j ≤ l₂) :
    0 ≤ expression t i j l₁ l₂ ∧
    (expression t i j l₁ l₂ = 0 ↔ t ≤ 1 ∨ j = 1) := by
  rw [reindex t i j l₁ l₂ hi hj]
  exact wang _ _ _ _ _ hi hi' hj hj'

end BinomialOrder
