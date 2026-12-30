module

public import A094589
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A block transfer identity for Quet's sequence

The only input from the first paper calculation is the original file A094589.
A block starts at a p and ends just before a (p+1). Its offset is j.
The operator transfer takes a partial sum and subtracts half the endpoint
rectangle. The subtraction is forced by changing the block variable to √(2n).
-/

namespace Quet
open Finset Real

noncomputable section

/-- Sum from 1 through p. Index zero in Quet.a is only a sentinel. -/
def partialSum (f : ℕ → ℝ) (p : ℕ) : ℝ := ∑ i ∈ range p, f (i + 1)

/-- The discrepancy between a partial sum and the area of a triangle. -/
def transfer (f : ℕ → ℝ) (p : ℕ) : ℝ := partialSum f p - p * f p / 2

/-- Half the doubled deficit in A094589. -/
def gap (n : ℕ) : ℝ := (n : ℝ) ^ 2 / 2 - a n

lemma twice_gap (n : ℕ) : 2 * gap n = deficit n := by
  unfold deficit gap
  ring

lemma inc_le_self {n : ℕ} (hn : 1 ≤ n) : inc n ≤ n := by
  obtain ⟨_, _, _, h⟩ := (greatest hn).1
  exact h

/-- The block index is chosen from actual sequence values, including the first. -/
theorem exists_block {n : ℕ} (hn : 1 ≤ n) :
    ∃ p j : ℕ, 1 ≤ p ∧ a p + j = n ∧ j < inc p ∧ inc n = a p := by
  obtain ⟨p, hp, he, hl⟩ := (greatest hn).1
  have hlt : n < a (p + 1) := by
    by_contra! h
    have hx := (greatest hn).2 ⟨p + 1, by omega, rfl, h⟩
    exact (not_le_of_gt (increasing (Nat.lt_succ_self p))) (he ▸ hx)
  rw [step hp] at hlt
  exact ⟨p, n - a p, hp, by omega, by omega, he⟩

private lemma lower_growth {n : ℕ} (hn : 1 ≤ n) : n ^ 2 ≤ 8 * a n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨p, j, hp, he, hj, hi⟩ := exists_block hn
    have h : n < 2 * inc n := by
      have hpa : p ≤ a p := increasing.id_le p
      have hip := inc_le_self hp
      omega
    rw [step hn]
    nlinarith

/-- The lag on a block is smaller than its index, which is O(√n). -/
lemma lag_sq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - inc n) ^ 2 ≤ 8 * n := by
  obtain ⟨p, j, hp, he, hj, hi⟩ := exists_block hn
  have hb : p ^ 2 ≤ 8 * n := (lower_growth hp).trans (by omega)
  have h : (n : ℝ) - inc n = j := by
    have he' : (a p : ℝ) + j = n := by exact_mod_cast he
    rw [hi]
    linarith
  rw [h]
  exact_mod_cast (Nat.pow_le_pow_left (hj.le.trans (inc_le_self hp)) 2).trans hb

/-- Sum of the squared lags before p. The term at p is excluded. -/
def lagEnergy (p : ℕ) : ℝ := partialSum (fun i => ((i : ℝ) - inc i) ^ 2) (p - 1)

private lemma lagEnergy_step {p : ℕ} (hp : 1 ≤ p) :
    lagEnergy (p + 1) = lagEnergy p + ((p : ℝ) - inc p) ^ 2 := by
  unfold lagEnergy partialSum
  rw [Nat.add_sub_cancel, show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp],
    sum_range_succ, Nat.sub_add_cancel hp]

lemma lagEnergy_bound {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ lagEnergy p ∧ lagEnergy p ≤ 4 * (p : ℝ) ^ 2 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num [lagEnergy, partialSum]
  | succ p hp ih =>
    rw [lagEnergy_step hp]
    push_cast
    constructor
    · exact add_nonneg ih.1 (sq_nonneg _)
    · nlinarith [ih.2, lag_sq hp]

lemma partialSum_succ (f : ℕ → ℝ) (p : ℕ) :
    partialSum f (p + 1) = partialSum f p + f (p + 1) := by
  exact sum_range_succ _ _

/-- Summation by parts at an exact left endpoint, including the initial −1. -/
theorem endpoint_identity {p : ℕ} (hp : 1 ≤ p) :
    deficit (a p) = -1 + ((p : ℝ) ^ 3 - p) / 3 - p * deficit p +
      partialSum deficit p + lagEnergy p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num [deficit, partialSum, lagEnergy]
  | succ p hp ih =>
    have change : deficit (p + 1) = deficit p + 1 + 2 * ((p : ℝ) - inc p) := by
      unfold deficit
      rw [step hp]
      push_cast
      ring
    rw [step hp, within hp _ le_rfl, ih, partialSum_succ, lagEnergy_step hp, change]
    push_cast
    ring

/-- Membership in the half-open block beginning at a p. -/
structure Block (n p j : ℕ) : Prop where
  positive : 1 ≤ p
  position : a p + j = n
  offset : j < inc p

theorem block_cover {n : ℕ} (hn : 1 ≤ n) : ∃ p j, Block n p j := by
  obtain ⟨p, j, hp, he, hj, _⟩ := exists_block hn
  exact ⟨p, j, hp, he, hj⟩

/-- The continuous approximation to a block index. -/
def root (n : ℕ) : ℝ := √(2 * (n : ℝ))

theorem root_sq (n : ℕ) : root n ^ 2 = 2 * n := Real.sq_sqrt (by positivity)

lemma root_nonneg (n : ℕ) : 0 ≤ root n := Real.sqrt_nonneg _

lemma deficit_bound {p : ℕ} (hp : 1 ≤ p) : -1 ≤ deficit p ∧ deficit p ≤ 7 * p * √p := by
  rcases hp.eq_or_lt with h | h
  · subst p
    norm_num [deficit]
  have g := growth h
  unfold deficit
  constructor <;> linarith

namespace Block

variable {n p j : ℕ} (h : Block n p j)
include h

lemma one_le : (1 : ℝ) ≤ p := by exact_mod_cast h.positive

lemma offset_le : (j : ℝ) ≤ p := by exact_mod_cast h.offset.le.trans (inc_le_self h.positive)

lemma index_sq : (p : ℝ) ^ 2 ≤ 8 * n := by
  have hle := Nat.le.intro h.position
  exact_mod_cast (lower_growth h.positive).trans (Nat.mul_le_mul_left _ hle)

/-- Keep the offset. Dropping it here would lose control inside the block. -/
lemma change_of_variable : (p : ℝ) ^ 2 - root n ^ 2 = deficit p - 2 * j := by
  have he : (a p : ℝ) + j = n := by exact_mod_cast h.position
  rw [root_sq, deficit]
  linarith

lemma root_le : root n ≤ 2 * p := by
  have hs : root n ^ 2 ≤ ((p : ℝ) + 1) ^ 2 := by
    linarith [h.change_of_variable, (deficit_bound h.positive).1, h.offset_le]
  nlinarith [h.one_le]

lemma index_error : |(p : ℝ) - root n| ≤ 7 * √p := by
  have hp := h.one_le
  have hs : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr hp
  have hm := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ p) hs
  have hb : |(p : ℝ) ^ 2 - root n ^ 2| ≤ 7 * p * √p := by
    rw [h.change_of_variable, abs_le]
    obtain ⟨hl, hu⟩ := deficit_bound h.positive
    constructor <;> linarith [h.offset_le, Nat.cast_nonneg (α := ℝ) j]
  have hr := root_nonneg n
  apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) + root n by linarith)
  calc
    _ = |(p : ℝ) ^ 2 - root n ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ (p : ℝ) + root n by positivity), mul_comm]
    _ ≤ _ := hb.trans (by nlinarith [mul_nonneg hr (Real.sqrt_nonneg (p : ℝ))])

/-- Exact error after extracting the cubic and the transfer of the old deficit. -/
theorem transfer_identity :
    gap n - root n ^ 3 / 6 - transfer gap p =
      (-1 - (p : ℝ) / 3 - p * (j : ℝ) + lagEnergy p + (j : ℝ) ^ 2) / 2 -
        ((p : ℝ) - root n) ^ 2 * (p + 2 * root n) / 12 := by
  have e := within h.positive j h.offset.le
  rw [h.position, endpoint_identity h.positive] at e
  have es : partialSum deficit p = 2 * partialSum gap p := by
    unfold partialSum
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => (twice_gap (i + 1)).symm)
  have ec := congrArg (fun x : ℝ => (p : ℝ) * x) h.change_of_variable
  rw [es, ← twice_gap, ← twice_gap] at e
  rw [← twice_gap] at ec
  unfold transfer
  linarith only [e, ec]

/-- The endpoint change and the fluctuations within the block cost O(n) uniformly. -/
theorem transfer_bound :
    |gap n - root n ^ 3 / 6 - transfer gap p| ≤ 192 * (n : ℝ) := by
  have hp := h.one_le
  have hj := h.offset_le
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have e := lagEnergy_bound h.positive
  have hd : ((p : ℝ) - root n) ^ 2 ≤ 49 * p := by
    have hh := sq_le_sq.mpr (show |(p : ℝ) - root n| ≤ |7 * √p| from
      h.index_error.trans (le_abs_self _))
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  have hu := root_nonneg n
  have hr := mul_le_mul hd (show (p : ℝ) + 2 * root n ≤ 5 * p by linarith [h.root_le])
    (by positivity) (by positivity)
  have hr0 := mul_nonneg (sq_nonneg ((p : ℝ) - root n))
    (by positivity : 0 ≤ (p : ℝ) + 2 * root n)
  have hj2 := pow_le_pow_left₀ hj0 hj 2
  have hpj := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) p)
  rw [h.transfer_identity, abs_le]
  constructor <;> nlinarith [h.index_sq, e.1, e.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hj0]

end Block

end
end Quet
