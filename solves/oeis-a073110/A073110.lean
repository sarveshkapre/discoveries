import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first exceptional multiplier in the comment to A073110

A single dual certificate bounds every assignment on each of the leading
square submatrices through size 95. At size 96 two reflected blocks with
two fixed points give exactly three times the square.
-/

namespace DivisorAssignment

open Finset

variable {n : ℕ}

/-- Sum of all positive divisors. -/
def sigma (m : ℕ) : ℤ := ∑ d ∈ m.divisors, (d : ℤ)

/-- Fin n is zero-based, so both arguments are shifted up by one. -/
def score (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, sigma (i.val + (π i).val + 2)

/-- Reverse 1–23 and 24–96 separately, fixing 3 and 21 instead of
interchanging them. The input and output here are zero-based. -/
def reflect (i : ℕ) :=
  if i = 2 ∨ i = 20 then i
  else if i < 23 then 22 - i else 118 - i

private lemma bounded : ∀ i : Fin 96, reflect i < 96 := by decide +kernel

private lemma involution : ∀ i : Fin 96, reflect (reflect i) = i := by decide +kernel

def witness : Equiv.Perm (Fin 96) where
  toFun i := ⟨reflect i, bounded i⟩
  invFun i := ⟨reflect i, bounded i⟩
  left_inv := fun i => Fin.ext (involution i)
  right_inv := fun i => Fin.ext (involution i)

private def partialSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => partialSum f m + f m

private lemma to_sum (f : ℕ → ℤ) (m : ℕ) :
    ∑ i : Fin m, f i = partialSum f m := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp [partialSum]
  | succ m ih => rw [sum_range_succ, partialSum, ih]

theorem witness_score : score witness = 3 * (96 : ℤ) ^ 2 := by
  unfold score
  change (∑ i : Fin 96, sigma (i.val + reflect i + 2)) = _
  rw [to_sum (fun i => sigma (i + reflect i + 2))]
  decide +kernel

/-- A symmetrized pair of row and column potentials. Entries are indexed
from zero. The default value is never used in the certificate. -/
private def potential (i : ℕ) : ℤ :=
  [0, 2, 2, 3, 3, 5, 6, 6, 7, 7, 9, 9, 9, 11, 11, 12, 12, 13, 15,
   15, 16, 16, 18, 17, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, -11, -12, -10,
   -10, -9, -9, -7, -7, -7, -7, -7, -7, -6, -7, -5, -5, -4, -4, -3, -3, -3, -3,
   -3, -3, -3, -3, -3, -3, -3, -3, -3, -2, -2, -1, -1, 1, 0, 1, 1, 1, 1,
   1, 1, 3, 3, 4, 4, 6, 5, -10, -9, -9, -9, -9, -9, -9, -9, -9, -9, -8].getD i 0

private lemma positive_prefix : ∀ k : Fin 96, 1 < k.val → 0 < partialSum potential k := by
  decide +kernel

/-- Cache the 191 divisor sums. The kernel checks this table independently
before using it in the 9025 comparisons. -/
private def table (i : ℕ) : ℤ :=
  [0, 1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24,
   31, 18, 39, 20, 42, 32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32,
   63, 48, 54, 48, 91, 38, 60, 56, 90, 42, 96, 44, 84, 78, 72, 48,
   124, 57, 93, 72, 98, 54, 120, 72, 120, 80, 90, 60, 168, 62, 96, 104,
   127, 84, 144, 68, 126, 96, 144, 72, 195, 74, 114, 124, 140, 96, 168, 80,
   186, 121, 126, 84, 224, 108, 132, 120, 180, 90, 234, 112, 168, 128, 144, 120,
   252, 98, 171, 156, 217, 102, 216, 104, 210, 192, 162, 108, 280, 110, 216, 152,
   248, 114, 240, 144, 210, 182, 180, 144, 360, 133, 186, 168, 224, 156, 312, 128,
   255, 176, 252, 132, 336, 160, 204, 240, 270, 138, 288, 140, 336, 192, 216, 168,
   403, 180, 222, 228, 266, 150, 372, 152, 300, 234, 288, 192, 392, 158, 240, 216,
   378, 192, 363, 164, 294, 288, 252, 168, 480, 183, 324, 260, 308, 174, 360, 248,
   372, 240, 270, 180, 546, 182, 336, 248, 360, 228, 384, 216, 336, 320, 360].getD i 0

private lemma table_correct : ∀ k : Fin 191, sigma k = table k := by decide +kernel

/-- Every cell is bounded by its row and column potentials. -/
private lemma dual : ∀ i j : Fin 95,
    potential i + potential j ≤
      2 * (3 * ((i.val : ℤ) + j.val + 1) - sigma (i.val + j.val + 2)) := by
  have h : ∀ i j : Fin 95, potential i + potential j ≤
      2 * (3 * ((i.val : ℤ) + j.val + 1) - table (i.val + j.val + 2)) := by decide +kernel
  intro i j
  have he : sigma (i.val + j.val + 2) = table (i.val + j.val + 2) :=
    table_correct ⟨_, by omega⟩
  rw [he]
  exact h i j

private lemma baseline (π : Equiv.Perm (Fin n)) (hn : 1 < n) :
    ∑ i, ((i.val : ℤ) + (π i).val + 1) = (n : ℤ) ^ 2 := by
  have h : (∑ i : Fin n, (i.val : ℤ)) * 2 = (n : ℤ) * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ))]
    have hh := congrArg (Nat.cast : ℕ → ℤ) (sum_range_id_mul_two n)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hh
    exact hh
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp π (fun i => (i.val : ℤ))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

private lemma sigma_ge (m : ℕ) (hm : 0 < m) : (m : ℤ) ≤ sigma m :=
  single_le_sum (f := fun d : ℕ => (d : ℤ)) (fun _ _ => Int.natCast_nonneg _)
    (Nat.mem_divisors_self m hm.ne')

/-- The two strict inequalities leave only one integral multiple. -/
theorem interval (π : Equiv.Perm (Fin n)) (hn : 1 < n) (hb : n < 96) :
    (n : ℤ) ^ 2 < score π ∧ score π < 3 * (n : ℤ) ^ 2 := by
  constructor
  · have hl : ∑ i, (((i.val : ℤ) + (π i).val + 1) + 1) ≤ score π := by
      refine sum_le_sum fun i _ => ?_
      have h := sigma_ge (i.val + (π i).val + 2) (by omega)
      push_cast at h
      linarith
    rw [sum_add_distrib, baseline π hn] at hl
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hl
    omega
  · have h : ∑ i, (potential i.val + potential (π i).val) ≤
        ∑ i, 2 * (3 * ((i.val : ℤ) + (π i).val + 1) - sigma (i.val + (π i).val + 2)) :=
      sum_le_sum fun i _ => dual ⟨i.val, by omega⟩ ⟨(π i).val, by omega⟩
    rw [sum_add_distrib, Equiv.sum_comp π (fun i => potential i.val), to_sum,
      ← mul_sum, sum_sub_distrib, ← mul_sum, baseline π hn] at h
    have hpos : 0 < partialSum potential n := positive_prefix ⟨n, hb⟩ hn
    unfold score
    linarith

/-- The first n > 3 admitting an integral multiplier other than 2 is 96. -/
theorem least_exception : IsLeast
    {n : ℕ | 3 < n ∧ ∃ (π : Equiv.Perm (Fin n)) (m : ℤ),
      m ≠ 2 ∧ score π = m * (n : ℤ) ^ 2} 96 := by
  refine ⟨⟨by decide, witness, 3, by decide, witness_score⟩, ?_⟩
  rintro n ⟨hn, π, m, hm, hπ⟩
  by_contra! hs
  obtain ⟨hl, hu⟩ := interval π (by omega) hs
  rw [hπ] at hl hu
  have hp : 0 < (n : ℤ) ^ 2 := pow_pos (by omega) _
  have h₁ : 1 < m := lt_of_mul_lt_mul_right (by simpa using hl : 1 * (n : ℤ) ^ 2 <
    m * (n : ℤ) ^ 2) hp.le
  have h₂ := lt_of_mul_lt_mul_right hu hp.le
  omega

end DivisorAssignment
