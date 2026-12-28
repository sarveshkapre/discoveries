import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum permanent of a Hessenberg–Toeplitz matrix

[OEIS A403329](https://oeis.org/A403329), proposed by Stefano Spezia.
Fatih Sik conjectured the recurrence
for the minimum in December 2026. The argument below proves optimality of the
increasing arrangement for every order at least two.

The sequence of diagonal entries starts at the subdiagonal. A first-row shift
lets us expand the matrix one column at a time using only two nonzero entries.
-/

open Finset

namespace HessenbergMinimum

/-- The band parameters are distinct elements of {1, …, n + 1}.
Only indices 0 through n enter the order-n matrix. -/
structure Admissible (a : ℕ → ℕ) (n : ℕ) : Prop where
  pos : ∀ i ≤ n, 1 ≤ a i
  le : ∀ i ≤ n, a i ≤ n + 1
  inj : Set.InjOn a (Set.Iic n)

/-- Upper Hessenberg–Toeplitz matrix with subdiagonal `a 0`, main diagonal
`a 1` and successive superdiagonals `a 2`, `a 3`, … . -/
def matrix (a : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i.val ≤ j.val + 1 then a (j.val + 1 - i.val) else 0

/-- The permanent of the leading square of order `n`. -/
def P (a : ℕ → ℕ) (n : ℕ) : ℕ := (matrix a n).permanent

/-- The minimum in A403329. -/
noncomputable def minimum (n : ℕ) : ℕ := sInf {v | ∃ a, Admissible a n ∧ P a n = v}

private def shifted (a : ℕ → ℕ) (k n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i.val = 0 then a (k + j.val + 1) else matrix a n i j

private def H (a : ℕ → ℕ) (k n : ℕ) : ℕ := (shifted a k n).permanent

private theorem shift_zero (a : ℕ → ℕ) (n : ℕ) : H a 0 n = P a n := by
  have h : shifted a 0 n = matrix a n := by
    ext i j
    by_cases hi : i.val = 0 <;> simp [shifted, matrix, hi]
  exact congrArg Matrix.permanent h

private theorem p_zero (a : ℕ → ℕ) : P a 0 = 1 := Matrix.permanent_isEmpty

private theorem h_one (a : ℕ → ℕ) (k : ℕ) : H a k 1 = a (k + 1) := by
  rw [H, Matrix.permanent_eq_elem_of_subsingleton _ 0]
  simp [shifted]

private theorem p_one (a : ℕ → ℕ) : P a 1 = a 1 := by
  rw [← shift_zero, h_one]

/-- Expand along column zero, using a row swap to put the chosen row first. -/
private theorem expand {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    M.permanent = ∑ i : Fin (n + 1), M i 0 *
      (Matrix.of fun r c : Fin n => M (Equiv.swap 0 i r.succ) c.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product,
    Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.permanent, Matrix.of_apply, Finset.mul_sum]

/-- The second minor retains the shifted top row, with one additional entry removed. -/
private theorem step (a : ℕ → ℕ) (k n : ℕ) :
    H a k (n + 2) = a (k + 1) * P a (n + 1) + a 0 * H a (k + 1) (n + 1) := by
  have h₀ : (Matrix.of fun r c : Fin (n + 1) =>
      shifted a k (n + 2) (Equiv.swap 0 0 r.succ) c.succ) = matrix a (n + 1) := by
    ext i j
    simp [shifted, matrix]
  have h₁ : (Matrix.of fun r c : Fin (n + 1) =>
      shifted a k (n + 2) (Equiv.swap 0 (Fin.succ 0) r.succ) c.succ) =
      shifted a (k + 1) (n + 1) := by
    ext i j
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [shifted, Nat.add_right_comm k 1, ← Nat.add_assoc]
    · have h : t.succ.succ ≠ 1 := by
        rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
        exact Fin.succ_ne_zero _
      simp [Equiv.swap_apply_def, shifted, matrix, h]
  rw [H, expand, Fin.sum_univ_succ, Fin.sum_univ_succ, h₀, h₁]
  simp [shifted, P, H, matrix]

private theorem p_step (a : ℕ → ℕ) (n : ℕ) :
    P a (n + 2) = a 1 * P a (n + 1) + a 0 * H a 1 (n + 1) := by
  rw [← shift_zero a (n + 2), step]

/-- The increasing band assignment. -/
def rising (i : ℕ) : ℕ := i + 1

private theorem rising_valid (n : ℕ) : Admissible rising n where
  pos i _ := Nat.succ_pos i
  le _ hi := Nat.succ_le_succ hi
  inj _ _ _ _ h := Nat.succ.inj h

/-- The initial row depends affinely on the shift. -/
private theorem affine_row (n k : ℕ) :
    H rising (k + 2) (n + 1) + H rising k (n + 1) =
      2 * H rising (k + 1) (n + 1) := by
  induction n generalizing k with
  | zero =>
    change H rising (k + 2) 1 + H rising k 1 = 2 * H rising (k + 1) 1
    rw [h_one, h_one, h_one]
    simp only [rising]
    omega
  | succ n ih =>
    rw [step, step, step]
    have h := ih (k + 1)
    simp [rising, Nat.add_assoc] at h ⊢
    nlinarith only [h]

/-- The increasing assignment itself satisfies Sik's recurrence from order three. -/
theorem rising_recurrence (n : ℕ) :
    P rising (n + 3) + 2 * P rising (n + 1) = 4 * P rising (n + 2) := by
  have h := affine_row n 0
  rw [shift_zero] at h
  have h₁ := p_step rising n
  have h₂ := p_step rising (n + 1)
  rw [step rising 1 n] at h₂
  simp [rising, Nat.add_assoc] at h h₁ h₂
  omega

private theorem q_mono (n : ℕ) : P rising n ≤ P rising (n + 1) := by
  cases n with
  | zero => rw [p_zero, p_one]; decide
  | succ n =>
    rw [p_step]
    simp [rising]
    omega

/-- Any prefix of distinct positive integers has sum at least 1 + ⋯ + k. -/
private theorem prefix_bound {a : ℕ → ℕ} {n k : ℕ} (ha : Admissible a n) (hk : k ≤ n) :
    ∑ i ∈ range (k + 1), (1 + i) ≤ ∑ i ∈ range (k + 1), a i := by
  let f (i : ℕ) : ℤ := a i
  have hb : ∀ i ∈ range (k + 1), i ∈ Set.Iic n := by
    intro i hi
    exact le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hk
  have hinj : Set.InjOn f ↑(range (k + 1)) := by
    intro i hi j hj heq
    dsimp [f] at heq
    exact ha.inj (hb i hi) (hb j hj) (by exact_mod_cast heq : a i = a j)
  have hmin : ∀ x ∈ (range (k + 1)).image f, (1 : ℤ) ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    dsimp [f]
    exact_mod_cast ha.pos i (hb i hi)
  have h := Finset.sum_range_le_sum hmin
  rw [card_image_of_injOn hinj, card_range, sum_image hinj] at h
  simp only [f] at h
  exact_mod_cast h

/-- Weight of a first-row choice in column `i`, including the forced subdiagonal. -/
private def weight (a : ℕ → ℕ) (i : ℕ) : ℕ := a 0 ^ i * a (i + 1)

private def total (a : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, weight a i

private theorem total_succ (a : ℕ → ℕ) (k : ℕ) :
    total a (k + 1) = total a k + weight a k := sum_range_succ _ _

private theorem rising_weight (k : ℕ) : weight rising k = k + 2 := by
  simp [weight, rising]

/-- With main diagonal at least two, every initial sum of weights dominates
the corresponding sum 2 + 3 + ⋯ + (k+1). For k ≥ 2 the second weight alone
recovers the cost of replacing the subdiagonal by 1 in the prefix bound. -/
private theorem total_le {a : ℕ → ℕ} {n : ℕ} (ha : Admissible a n) (hd : 2 ≤ a 1)
    (k : ℕ) (hk : k ≤ n) : total rising k ≤ total a k := by
  have hprefix := prefix_bound ha hk
  rw [sum_range_succ', sum_range_succ'] at hprefix
  have hr : total rising k = ∑ i ∈ range k, (1 + (i + 1)) := by
    unfold total
    apply sum_congr rfl
    intro i _
    rw [rising_weight]
    omega
  rcases k with _ | _ | k
  · simp [total]
  · simpa [total, weight, rising] using hd
  have hpos := ha.pos 0 (by omega)
  have hfirst : a 2 + a 0 ≤ weight a 1 + 1 := by
    have h₂ := ha.pos 2 (by omega)
    rw [weight, pow_one]
    nlinarith
  have hrest : ∑ i ∈ range k, a (i + 2 + 1) ≤ ∑ i ∈ range k, weight a (i + 2) := by
    apply sum_le_sum
    intro i _
    exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)
  rw [hr, total, sum_range_succ' (weight a), sum_range_succ' (fun i => weight a (i + 1))]
  rw [sum_range_succ' (fun i => a (i + 1)), sum_range_succ' (fun i => a (i + 1 + 1))]
    at hprefix
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.zero_add] at hprefix hrest ⊢
  have hw : weight a 0 = a 1 := by simp [weight]
  omega

private def excess (a : ℕ → ℕ) (k : ℕ) : ℕ := total a k - total rising k

private theorem balance {a : ℕ → ℕ} {n : ℕ} (ha : Admissible a n) (hd : 2 ≤ a 1)
    (k : ℕ) (hk : k + 1 ≤ n) :
    k + 2 + excess a (k + 1) = weight a k + excess a k := by
  have h := total_le ha hd k (by omega)
  have h' := total_le ha hd (k + 1) hk
  unfold excess
  rw [total_succ, total_succ, rising_weight] at h' ⊢
  omega

/-- Discrete summation by parts. An excess at the end of a prefix can pay
for a deficit later since the remaining leading squares decrease in size. -/
private theorem shifted_le {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N) (hd : 2 ≤ a 1)
    (n k : ℕ) (hk : k + n + 1 ≤ N) (hp : ∀ i ≤ n, P rising i ≤ P a i) :
    H rising k (n + 1) ≤ a 0 ^ k * H a k (n + 1) + excess a k * P rising n := by
  induction n generalizing k with
  | zero =>
    have hb := balance ha hd k (by omega)
    rw [p_zero, mul_one, h_one, h_one]
    change k + 2 ≤ weight a k + excess a k
    omega
  | succ n ih =>
    have hb := balance ha hd k (by omega)
    have htail := ih (k + 1) (by omega) (fun i hi => hp i (by omega))
    rw [step, step]
    change (k + 2) * P rising (n + 1) + 1 * H rising (k + 1) (n + 1) ≤ _
    rw [one_mul]
    calc
      _ ≤ (k + 2 + excess a (k + 1)) * P rising (n + 1) +
          a 0 ^ (k + 1) * H a (k + 1) (n + 1) := by
            rw [add_mul (k + 2) (excess a (k + 1))]
            have hm := Nat.mul_le_mul_left (excess a (k + 1)) (q_mono n)
            omega
      _ = weight a k * P rising (n + 1) + a 0 ^ (k + 1) * H a (k + 1) (n + 1) +
          excess a k * P rising (n + 1) := by rw [hb]; ring
      _ ≤ weight a k * P a (n + 1) + a 0 ^ (k + 1) * H a (k + 1) (n + 1) +
          excess a k * P rising (n + 1) :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hp _ le_rfl)) _) _
      _ = _ := by rw [weight, pow_succ]; ring

private theorem large_diagonal {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N) (hd : 2 ≤ a 1)
    (m : ℕ) (hm : m ≤ N) : P rising m ≤ P a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [p_zero, p_zero]
    | succ m =>
      have h := shifted_le ha hd m 0 (by omega) (fun i hi => ih i (by omega) (by omega))
      simpa [shift_zero, excess, total] using h

private theorem h_head (a : ℕ → ℕ) (k n : ℕ) :
    a (k + 1) * P a n ≤ H a k (n + 1) := by
  cases n with
  | zero => rw [p_zero, h_one, mul_one]
  | succ n => rw [step]; exact Nat.le_add_right _ _

/-- Each band past a diagonal of ones has value at least two, and it differs
from the subdiagonal. Thus even the second weight is at least 2 · 3. -/
private theorem unit_bounds {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N) (hd : a 1 = 1)
    {i : ℕ} (hi : 2 ≤ i) (hiN : i ≤ N) : 2 ≤ a 0 ∧ 2 ≤ a i ∧ 6 ≤ a 0 * a i := by
  have h₀ := ha.pos 0 (by omega)
  have hᵢ := ha.pos i hiN
  have hn : a 0 ≠ a 1 := fun h => Nat.zero_ne_one (ha.inj
    (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) h)
  have hm : a i ≠ a 1 := by
    intro h
    have := ha.inj (Set.mem_Iic.mpr hiN) (Set.mem_Iic.mpr (by omega)) h
    omega
  have hj : a i ≠ a 0 := by
    intro h
    have := ha.inj (Set.mem_Iic.mpr hiN) (Set.mem_Iic.mpr (by omega)) h
    omega
  refine ⟨by omega, by omega, ?_⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact Nat.mul_le_mul (show 3 ≤ a 0 by omega) (show 2 ≤ a i by omega)
  · exact Nat.mul_le_mul (show 2 ≤ a 0 by omega) (show 3 ≤ a i by omega)

/-- Keep just the first three summands of the column expansion. -/
private theorem first_three {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N)
    (hd : a 1 = 1) (hN : 3 ≤ N) (n : ℕ) :
    P a (n + 2) + 6 * P a (n + 1) + 12 * P a n ≤ P a (n + 3) := by
  have h₂ := (unit_bounds ha hd (i := 2) le_rfl (by omega)).2.2
  obtain ⟨hb, _, h₃⟩ := unit_bounds ha hd (i := 3) (by decide) hN
  have hw : 12 ≤ a 0 * (a 0 * a 3) := Nat.mul_le_mul hb h₃
  rw [p_step a (n + 1), hd, one_mul, step]
  calc
    _ ≤ P a (n + 2) + (a 0 * a 2) * P a (n + 1) + a 0 * (a 0 * a 3) * P a n := by
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _)
            (Nat.mul_le_mul_right _ hw)
    _ = P a (n + 2) + a 0 * (a 2 * P a (n + 1) + a 0 * (a 3 * P a n)) := by ring
    _ ≤ _ := by
      have h := h_head a 2 n
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ h) _)) _

private theorem p_two (a : ℕ → ℕ) :
    P a 2 = a 1 * a 1 + a 0 * a 2 := by
  rw [p_step, p_one, h_one]

private theorem unit_two {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N)
    (hd : a 1 = 1) (hN : 2 ≤ N) : 7 ≤ P a 2 := by
  have h₂ := (unit_bounds ha hd le_rfl hN).2.2
  rw [p_two, hd]
  omega

/-- A slightly sharper bound at order three starts the induction. -/
private theorem unit_three {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N)
    (hd : a 1 = 1) (hN : 3 ≤ N) : 29 ≤ P a 3 := by
  obtain ⟨_, h₂, hw₂⟩ := unit_bounds ha hd (i := 2) le_rfl (by omega)
  obtain ⟨hb, h₃, hw₃⟩ := unit_bounds ha hd (i := 3) (by decide) hN
  have hne : a 2 ≠ a 3 := by
    intro h
    have := ha.inj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hN) h
    omega
  have hsum : 28 ≤ 2 * (a 0 * a 2) + a 0 * (a 0 * a 3) := by
    by_cases h : a 0 = 2
    · rw [h] at hw₂ hw₃ ⊢
      omega
    · have := Nat.mul_le_mul (show 3 ≤ a 0 by omega) hw₃
      omega
  rw [p_step, p_two, step, h_one, p_one, hd]
  nlinarith only [hsum]


/-- The three-term bound for a unit diagonal is stronger than the growth
required by the increasing assignment. -/
private theorem q_growth (n : ℕ) :
    P rising (n + 5) ≤ P rising (n + 4) + 6 * P rising (n + 3) + 12 * P rising (n + 2) := by
  have h₁ := rising_recurrence n
  have h₂ := rising_recurrence (n + 1)
  have h₃ := rising_recurrence (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ h₃
  omega

private theorem rising_initial : P rising 2 = 7 ∧ P rising 3 = 24 := by
  have h₂ : P rising 2 = 7 := by rw [p_two]; rfl
  have h₃ : P rising 3 = 24 := by
    have h := rising_recurrence 0
    rw [p_one, h₂] at h
    change P rising 3 + 2 * 2 = 4 * 7 at h
    omega
  exact ⟨h₂, h₃⟩

private theorem unit_diagonal {a : ℕ → ℕ} {N : ℕ} (ha : Admissible a N) (hd : a 1 = 1)
    (m : ℕ) (hm : m + 2 ≤ N) : P rising (m + 2) ≤ P a (m + 2) := by
  obtain ⟨h₂, h₃⟩ := rising_initial
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | n
    · exact h₂.le.trans (unit_two ha hd hm)
    · exact h₃.le.trans (le_trans (by decide : 24 ≤ 29) (unit_three ha hd hm))
    · have h₄ := rising_recurrence 1
      have h := first_three ha hd (by omega) 1
      rw [p_one, hd] at h
      have hlow := unit_two ha hd (by omega)
      have hhigh := unit_three ha hd (by omega)
      simp only [Nat.reduceAdd] at h₄ h ⊢
      omega
    · refine (q_growth n).trans (le_trans ?_ (first_three ha hd (by omega) (n + 2)))
      exact Nat.add_le_add (Nat.add_le_add (ih (n + 2) (by omega) (by omega))
        (Nat.mul_le_mul_left _ (ih (n + 1) (by omega) (by omega))))
        (Nat.mul_le_mul_left _ (ih n (by omega) (by omega)))

/-- For every order at least two, listing the bands from 1 to n+1 in
increasing order, beginning at the subdiagonal, attains the minimum. -/
theorem rising_minimizes (n : ℕ) :
    IsLeast {v | ∃ a, Admissible a (n + 2) ∧ P a (n + 2) = v} (P rising (n + 2)) := by
  refine ⟨⟨rising, rising_valid _, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases (ha.pos 1 (by omega)).eq_or_lt with hd | hd
  · exact unit_diagonal ha hd.symm n le_rfl
  · exact large_diagonal ha hd _ le_rfl

/-- The two initial values used by the recurrence. -/
theorem minimum_initial : minimum 2 = 7 ∧ minimum 3 = 24 := by
  have h₂ : minimum 2 = P rising 2 := (rising_minimizes 0).csInf_eq
  have h₃ : minimum 3 = P rising 3 := (rising_minimizes 1).csInf_eq
  exact ⟨h₂.trans rising_initial.1, h₃.trans rising_initial.2⟩

/-- Fatih Sik's conjecture for A403329. The additive form avoids truncated
subtraction and starts at order four, exactly as in the conjecture. -/
theorem minimum_recurrence (n : ℕ) :
    minimum (n + 4) + 2 * minimum (n + 2) = 4 * minimum (n + 3) := by
  have h (m : ℕ) : minimum (m + 2) = P rising (m + 2) := (rising_minimizes m).csInf_eq
  rw [h (n + 2), h n, h (n + 1)]
  exact rising_recurrence (n + 1)

end HessenbergMinimum
