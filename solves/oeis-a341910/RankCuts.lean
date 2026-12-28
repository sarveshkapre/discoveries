import RankBallot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Ranks of binary words

Read from the low bit upwards. A run ends precisely when adjacent bits differ,
counting the change to a leading zero. The empty word has no runs or ones.
-/

namespace BinaryRanks
open Finset

def weight (x : ℕ) := (Nat.digits 2 x).sum

def runs : ℕ → ℕ
  | 0 => 0
  | x + 1 => runs ((x + 1) / 2) + if (x + 1) % 2 = (x + 1) / 2 % 2 then 0 else 1
termination_by x => x
decreasing_by omega

variable {d m n x y i j t : ℕ}

@[simp] lemma weight_zero : weight 0 = 0 := by simp [weight]

@[simp] lemma runs_zero : runs 0 = 0 := by rw [runs]

lemma weight_bit (x : ℕ) : weight x = x % 2 + weight (x / 2) := by
  by_cases hx : x = 0
  · simp [hx]
  unfold weight
  rw [Nat.digits_def' (by decide) (by omega : 0 < x), List.sum_cons]

lemma runs_bit (x : ℕ) : runs x = runs (x / 2) + if x % 2 = x / 2 % 2 then 0 else 1 := by
  cases x <;> rw [runs]
  simp

lemma weight_pos (hx : 0 < x) : 0 < weight x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [weight_bit]
    by_cases h : 0 < x / 2
    · have := ih _ (by omega) h
      omega
    omega

lemma runs_pos (hx : 0 < x) : 0 < runs x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [runs_bit]
    by_cases h : 0 < x / 2
    · have := ih _ (by omega) h
      omega
    split <;> omega

/-- Flip all the bits up to and including the leading one. The complement
loses its first run, whereas its weight is complementary to the old one. -/
theorem flip (hx : 2 ^ d ≤ x) (h : x + y + 1 = 2 ^ (d + 1)) :
    runs x = runs y + 1 ∧ weight x + weight y = d + 1 := by
  induction d generalizing x y with
  | zero =>
    norm_num at h hx
    have h₁ : x = 1 := by omega
    have h₂ : y = 0 := by omega
    subst x y
    rw [runs_bit 1, weight_bit 1]
    norm_num
  | succ d ih =>
    rw [pow_succ] at h
    have lo : 2 ^ d ≤ x / 2 := by rw [pow_succ] at hx; omega
    have key : x / 2 + y / 2 + 1 = 2 ^ (d + 1) := by omega
    obtain ⟨r, w⟩ := ih lo key
    rw [pow_succ] at key
    rw [runs_bit x, runs_bit y, weight_bit x, weight_bit y]
    split <;> split <;> omega

lemma weight_high (h : x < 2 ^ d) : weight (2 ^ d + x) = weight x + 1 := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero] at *
    have : x = 0 := by omega
    subst x
    decide
  | succ d ih =>
    rw [pow_succ] at h ⊢
    rw [weight_bit, weight_bit x, show (2 ^ d * 2 + x) / 2 = 2 ^ d + x / 2 by omega,
      ih (by omega)]
    omega

theorem size (h : x < 2 ^ d) : runs x ≤ d ∧ weight x ≤ d := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [show x = 0 by omega]
  | succ d ih =>
    rw [pow_succ] at h
    obtain ⟨r, w⟩ := ih (show x / 2 < 2 ^ d by omega)
    rw [runs_bit, weight_bit]
    split <;> omega
/-- A cut at t excludes t itself. -/
def rank (f : ℕ → ℕ) (t i : ℕ) : ℤ := ∑ x ∈ range t, if f x = i then 1 else 0

abbrev G := rank runs
abbrev H := rank weight

def D (t i j : ℕ) := G t i - H t j

@[simp] lemma rank_zero (f : ℕ → ℕ) (i : ℕ) : rank f 0 i = 0 := by simp [rank]

@[simp] lemma D_zero (i j : ℕ) : D 0 i j = 0 := by simp [D, G, H]

lemma rank_succ (f : ℕ → ℕ) (t i : ℕ) :
    rank f (t + 1) i = rank f t i + if f t = i then 1 else 0 :=
  sum_range_succ _ _

lemma rank_mono (f : ℕ → ℕ) (i : ℕ) (h : m ≤ n) : rank f m i ≤ rank f n i := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    rw [rank_succ]
    split <;> omega

lemma rank_nonneg (f : ℕ → ℕ) (t i : ℕ) : 0 ≤ rank f t i := by
  simpa using rank_mono f i (Nat.zero_le t)

private lemma rank_empty (f : ℕ → ℕ) (hz : f 0 = 0) (hp : ∀ x > 0, 0 < f x)
    (ht : 0 < t) : rank f t 0 = 1 := by
  unfold rank
  rw [sum_eq_single_of_mem 0 (mem_range.mpr ht)]
  · simp [hz]
  · intro x _ hn
    rw [if_neg (hp x (by omega)).ne']

theorem G_empty (ht : 0 < t) : G t 0 = 1 := rank_empty runs runs_zero (fun _ => runs_pos) ht
theorem H_empty (ht : 0 < t) : H t 0 = 1 :=
  rank_empty weight weight_zero (fun _ => weight_pos) ht

@[simp] lemma diagonal_zero (t : ℕ) : D t 0 0 = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · exact D_zero _ _
  rw [D, G_empty h, H_empty h, sub_self]

private theorem reverse_tail (f : ℕ → ℕ) (h : t + y = n) (i : ℕ) :
    rank f n i = rank f t i + ∑ z ∈ range y, if f (n - 1 - z) = i then 1 else 0 := by
  subst n
  unfold rank
  rw [sum_range_add, ← sum_range_reflect (fun z => if f (t + z) = i then (1 : ℤ) else 0)]
  congr 1
  apply sum_congr rfl
  intro z hz
  replace hz := mem_range.mp hz
  rw [show t + (y - 1 - z) = t + y - 1 - z by omega]

lemma G_tail (lo : 2 ^ d ≤ t) (h : t + y = 2 ^ (d + 1)) (hi : 0 < i) :
    G (2 ^ (d + 1)) i = G t i + G y (i - 1) := by
  rw [G, reverse_tail runs h]
  congr 1
  apply sum_congr rfl
  intro z hz
  replace hz := mem_range.mp hz
  have aux := flip (show 2 ^ d ≤ 2 ^ (d + 1) - 1 - z by omega)
    (show 2 ^ (d + 1) - 1 - z + z + 1 = 2 ^ (d + 1) by omega)
  split <;> split <;> omega

lemma H_tail (lo : 2 ^ d ≤ t) (h : t + y = 2 ^ (d + 1)) (hj : j ≤ d + 1) :
    H (2 ^ (d + 1)) j = H t j + H y (d + 1 - j) := by
  rw [H, reverse_tail weight h]
  congr 1
  apply sum_congr rfl
  intro z hz
  replace hz := mem_range.mp hz
  have aux := flip (show 2 ^ d ≤ 2 ^ (d + 1) - 1 - z by omega)
    (show 2 ^ (d + 1) - 1 - z + z + 1 = 2 ^ (d + 1) by omega)
  split <;> split <;> omega
lemma H_half (ht : t ≤ 2 ^ d) (hi : 0 < i) :
    H (2 ^ d + t) i = H (2 ^ d) i + H t (i - 1) := by
  unfold H rank
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [weight_high ((mem_range.mp hz).trans_le ht)]
  split <;> split <;> omega

theorem G_cube (d i : ℕ) : G (2 ^ d) i = C d i := by
  induction d generalizing i with
  | zero =>
    cases i <;> simp [G, rank, C, Nat.choose]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [G_empty (by positivity), C_zero]
    rw [G_tail (le_refl (2 ^ d)) (show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring) hi, ih, ih]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [C_add, Nat.succ_sub_one, add_comm]

theorem H_cube (d i : ℕ) : H (2 ^ d) i = C d i := by
  induction d generalizing i with
  | zero =>
    cases i <;> simp [H, rank, C, Nat.choose]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [H_empty (by positivity), C_zero]
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, H_half le_rfl hi, ih, ih]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [C_add, Nat.succ_sub_one, add_comm]

theorem G_le (h : t ≤ 2 ^ d) (i : ℕ) : G t i ≤ C d i :=
  (rank_mono runs i h).trans_eq (G_cube d i)

theorem H_le (h : t ≤ 2 ^ d) (j : ℕ) : H t j ≤ C d j :=
  (rank_mono weight j h).trans_eq (H_cube d j)

theorem H_out (h : t ≤ 2 ^ d) (hj : d < j) : H t j = 0 :=
  le_antisymm ((H_le h j).trans_eq (C_vanish hj)) (rank_nonneg _ _ _)

theorem G_out (h : t ≤ 2 ^ d) (hi : d < i) : G t i = 0 :=
  le_antisymm ((G_le h i).trans_eq (C_vanish hi)) (rank_nonneg _ _ _)

/-- Inclusive endpoints allow cutting exactly at a power of two. -/
structure Cut (d t : ℕ) : Prop where
  pos : 0 < d
  lo : 2 ^ (d - 1) ≤ t
  hi : t ≤ 2 ^ d

theorem Cut.positive (h : Cut d t) : 0 < t := lt_of_lt_of_le (by positivity) h.lo

theorem Cut.left (h : Cut d t) : 2 ^ d - t ≤ 2 ^ (d - 1) := by
  have := h.lo
  have e : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel h.pos]
  omega

theorem depth (h : t ≤ 2 ^ d) (ht : 1 < t) : ∃ e ≤ d, Cut e t := by
  induction d with
  | zero => simp at h; omega
  | succ d ih =>
    rcases le_total (2 ^ d) t with l | r
    · exact ⟨d + 1, le_rfl, ⟨Nat.succ_pos _, l, h⟩⟩
    obtain ⟨e, he, ce⟩ := ih r
    exact ⟨e, by omega, ce⟩

theorem reflect (h : Cut d t) (hi : 0 < i) (hj : j ≤ d) :
    D t i j = F d i j - D (2 ^ d - t) (i - 1) (d - j) := by
  have hd := h.pos
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have e := Nat.add_sub_of_le h.hi
  have g := G_tail (d := d) h.lo e hi
  have w := H_tail (d := d) h.lo e hj
  rw [G_cube] at g
  rw [H_cube] at w
  unfold D F
  rw [g, w]
  ring
/-- Earlier binary words favor the smaller of two complementary weights.
The same comparison holds when the weights add to more than the width. -/
theorem weight_order (hu : t ≤ 2 ^ d) (h : i ≤ j) (hs : d ≤ i + j) : H t j ≤ H t i := by
  induction d generalizing i j t with
  | zero =>
    by_cases hj : j = 0
    · rw [show i = j by omega]
    rw [H_out hu (by omega)]
    exact rank_nonneg _ _ _
  | succ d ih =>
    by_cases ht : t ≤ 2 ^ d
    · exact ih ht h (by omega)
    by_cases hj : d + 1 < j
    · rw [H_out hu hj]
      exact rank_nonneg _ _ _
    rcases hs.eq_or_lt with e | less
    · have eq := Nat.add_sub_of_le hu
      have hi' := H_tail (d := d) (le_of_not_ge ht) eq (show i ≤ d + 1 by omega)
      have hj' := H_tail (d := d) (le_of_not_ge ht) eq (show j ≤ d + 1 by omega)
      rw [H_cube, C_symm e.symm, show d + 1 - i = j by omega] at hi'
      rw [H_cube, show d + 1 - j = i by omega] at hj'
      have hz : 2 ^ (d + 1) - t ≤ 2 ^ d := by rw [pow_succ]; omega
      have := ih hz h (by omega)
      omega
    · have hz : t - 2 ^ d ≤ 2 ^ d := by rw [pow_succ] at hu; omega
      have he : t = 2 ^ d + (t - 2 ^ d) := by omega
      rw [he, H_half hz (show 0 < j by omega), H_half hz (show 0 < i by omega),
        H_cube, H_cube]
      exact add_le_add (C_outer h (by omega)) (ih hz (by omega) (by omega))

lemma small_cut (hu : t ≤ 1) (hi : 0 < i) (hj : 0 < j) : D t i j = 0 := by
  rw [D, G_out (show t ≤ 2 ^ 0 by simpa) hi, H_out (show t ≤ 2 ^ 0 by simpa) hj, sub_self]

lemma below {i j t : ℕ} (h : t ≤ 2 ^ j) (hl : j < i) : D t i j ≤ 0 := by
  rw [D, G_out h hl]
  exact sub_nonpos.mpr (rank_nonneg _ _ _)

end BinaryRanks
