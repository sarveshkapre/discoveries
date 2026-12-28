import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Hanna's matrix of flattened powers, A105535 and A105536

All positions start at zero. The entry in column j of row n is term j
of the flattened (n - j + 1) - st matrix power. We construct the matrix and
show that the ratio of successive row sums tends to positive infinity.
-/

namespace PowerTriangle

open Finset Filter

abbrev Array2 := ℕ → ℕ → ℕ

/-- Multiplication of lower triangular matrices needs only finite sums. -/
def power (A : Array2) : ℕ → Array2
  | 0 => fun r s => if r = s then 1 else 0
  | m + 1 => fun r s => ∑ t ∈ range (r + 1), A r t * power A m t s

def tri (r : ℕ) := r * (r + 1) / 2

theorem double_tri (r : ℕ) : 2 * tri r = r ^ 2 + r := by
  unfold tri
  have e : r * (r + 1) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have := Nat.mod_lt r (by decide : 0 < 2)
    interval_cases r % 2 <;> decide
  rw [show r ^ 2 + r = r * (r + 1) by ring]
  omega

theorem tri_succ (r : ℕ) : tri (r + 1) = tri r + r + 1 := by
  nlinarith [double_tri r, double_tri (r + 1)]

theorem has_slot (j : ℕ) : ∃ r, tri r ≤ j ∧ j ≤ tri r + r := by
  induction j with
  | zero => exact ⟨0, by decide⟩
  | succ j ih =>
    obtain ⟨r, a, b⟩ := ih
    by_cases e : j = tri r + r
    · exact ⟨r + 1, by rw [tri_succ]; omega⟩
    · exact ⟨r, by omega⟩

noncomputable def row (j : ℕ) := (has_slot j).choose
noncomputable def col (j : ℕ) := j - tri (row j)

theorem slot (j : ℕ) : col j ≤ row j ∧ tri (row j) + col j = j := by
  have h := (has_slot j).choose_spec
  change tri (row j) ≤ j ∧ j ≤ tri (row j) + row j at h
  unfold col
  omega

theorem slot_at {s r : ℕ} (h : s ≤ r) :
    row (tri r + s) = r ∧ col (tri r + s) = s := by
  have hm : StrictMono tri := strictMono_nat_of_lt_succ (by intro i; rw [tri_succ]; omega)
  obtain ⟨a, b⟩ := slot (tri r + s)
  have e : row (tri r + s) = r := by
    rcases lt_trichotomy (row (tri r + s)) r with lt | eq | gt
    · have := hm.monotone lt
      rw [tri_succ] at this
      omega
    · exact eq
    · have := hm.monotone gt
      rw [tri_succ] at this
      omega
  rw [e] at b
  exact ⟨e, by omega⟩

/-- The source starts at one and specifies every diagonal by flattening a power. -/
structure Hanna (A : Array2) : Prop where
  seed : A 0 0 = 1
  lower : ∀ i j, i < j → A i j = 0
  law : ∀ n j, j ≤ n → A n j = power A (n - j + 1) (row j) (col j)

variable {A : Array2}

private theorem depends {B : Array2} {n : ℕ}
    (h : ∀ i < n, ∀ j, A i j = B i j) (m r s : ℕ) (hr : r < n) :
    power A m r s = power B m r s := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    rw [power, power]
    apply sum_congr rfl
    intro i hi
    rw [h r hr, ih i (by have := mem_range.mp hi; omega)]

noncomputable def triangle (n j : ℕ) : ℕ :=
  if n < j then 0
  else if row j < n then
    power (fun i k => if _h : i < n then triangle i k else 0)
      (n - j + 1) (row j) (col j)
  else 1
termination_by n

theorem isHanna : Hanna triangle where
  seed := by rw [triangle]; simp
  lower i j h := by rw [triangle, if_pos h]
  law n j hj := by
    by_cases h : row j < n
    · conv => lhs; rw [triangle, if_neg (not_lt.mpr hj), if_pos h]
      apply depends (n := n) _ _ _ _ h
      intro i hi k
      simp [hi]
    · have hs := slot j
      have hd := double_tri (row j)
      have hr : row j ≤ 1 := by nlinarith
      have he : n = j ∧ row j = j ∧ col j = 0 := by
        have : row j = 0 ∨ row j = 1 := by omega
        rcases this with e | e <;> rw [e] at hd hs <;> norm_num [tri] at hd hs <;> omega
      obtain ⟨rfl, e, c⟩ := he
      rw [c, e, Nat.sub_self]
      have z : triangle 0 0 = 1 := by rw [triangle]; simp
      rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · simp [power, z]
      · have l : triangle 1 0 = 1 := by
          have e0 : row 0 = 0 := (slot_at (le_refl 0)).1
          have c0 : col 0 = 0 := (slot_at (le_refl 0)).2
          rw [triangle]
          simp [e0, c0, power, z]
        have d : triangle 1 1 = 1 := by rw [triangle]; simp [e]
        simp [power, l, d]

theorem power_step (A : Array2) (m r s : ℕ) :
    power A (m + 1) r s = ∑ t ∈ range (r + 1), A r t * power A m t s := rfl

theorem below (A : Array2) (m r s : ℕ) (h : r < s) : power A m r s = 0 := by
  induction m generalizing r with
  | zero => simp [power, h.ne]
  | succ m ih =>
    rw [power]
    apply sum_eq_zero
    intro i hi
    rw [ih i (by have := mem_range.mp hi; omega), mul_zero]

theorem diagonal (A : Array2) (m r : ℕ) : power A m r r = (A r r) ^ m := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power_step, sum_range_succ, ih, pow_succ', sum_eq_zero, zero_add]
    intro i hi
    rw [below A m i r (mem_range.mp hi), mul_zero]

namespace Hanna

variable (h : Hanna A)
include h

theorem first_col (n : ℕ) : A n 0 = 1 := by
  have a : row 0 = 0 := (slot_at (le_refl 0)).1
  have b : col 0 = 0 := (slot_at (le_refl 0)).2
  rw [h.law n 0 (Nat.zero_le _), a, b, diagonal, h.seed, one_pow]

theorem next : A 1 1 = 1 := by
  have a : row 1 = 1 := (slot_at (show 0 ≤ 1 by decide)).1
  have b : col 1 = 0 := (slot_at (show 0 ≤ 1 by decide)).2
  rw [h.law 1 1 le_rfl, a, b]
  simp [power, h.first_col]

theorem step_one (m : ℕ) : power A m 1 0 = m := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power_step, sum_range_succ, sum_range_one, diagonal, h.seed, h.first_col, h.next, ih]
    simp [Nat.add_comm]

theorem second_col (n : ℕ) (hn : 1 ≤ n) : A n 1 = n := by
  have a : row 1 = 1 := (slot_at (show 0 ≤ 1 by decide)).1
  have b : col 1 = 0 := (slot_at (show 0 ≤ 1 by decide)).2
  rw [h.law n 1 hn, a, b, h.step_one]
  omega

end Hanna

theorem row_bound (j : ℕ) : row j ^ 2 + row j ≤ 2 * j := by
  rw [← double_tri]
  have := slot j
  omega

theorem row_lt {j : ℕ} (hj : 2 ≤ j) : row j < j := by
  by_contra! e
  nlinarith [row_bound j]

/-- Each multiplication uses at most r + 1 ≤ 2^r summands. -/
private theorem block {r : ℕ} (h : ∀ i ≤ r, ∀ j ≤ i, A i j ≤ 2 ^ (i ^ 2))
    (m i s : ℕ) (hi : i ≤ r) :
    power A m i s ≤ 2 ^ ((r ^ 2 + r) * m) := by
  induction m generalizing i with
  | zero => simp [power]; split <;> simp
  | succ m ih =>
    rw [power_step]
    calc
      _ ≤ ∑ _ ∈ range (i + 1), 2 ^ (r ^ 2) * 2 ^ ((r ^ 2 + r) * m) := by
        apply sum_le_sum
        intro j hj
        have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
        exact Nat.mul_le_mul ((h i hi j hji).trans
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hi 2)))
          (ih j (hji.trans hi))
      _ = (i + 1) * (2 ^ (r ^ 2) * 2 ^ ((r ^ 2 + r) * m)) := by simp
      _ ≤ 2 ^ r * (2 ^ (r ^ 2) * 2 ^ ((r ^ 2 + r) * m)) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hi.trans_lt Nat.lt_two_pow_self))
      _ = 2 ^ ((r ^ 2 + r) * (m + 1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

namespace Hanna

variable (h : Hanna A)
include h

theorem unique {B : Array2} (g : Hanna B) : A = B := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    funext j
    rcases lt_or_ge n j with lt | le
    · rw [h.lower n j lt, g.lower n j lt]
    rcases j with _ | _ | j
    · rw [h.first_col, g.first_col]
    · rw [h.second_col n le, g.second_col n le]
    · rw [h.law n _ le, g.law n _ le]
      exact depends (fun i hi => congrFun (ih i hi)) _ _ _ ((row_lt (by omega)).trans_le le)

/-- The sharper column - dependent estimate will make all strict steps telescope. -/
theorem size (n j : ℕ) (hj : j ≤ n) :
    A n j ≤ 2 ^ (n ^ 2) ∧ A n j ≤ 2 ^ (2 * j * (n - j + 1)) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    rcases j with _ | _ | j
    · rw [h.first_col]
      exact ⟨Nat.one_le_pow _ _ (by decide), Nat.one_le_pow _ _ (by decide)⟩
    · rw [h.second_col _ hj]
      have e := Nat.lt_two_pow_self (n := n)
      have : n - 1 + 1 = n := by omega
      rw [this]
      exact ⟨e.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith)),
        e.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · generalize he : j + 2 = t at *
      have hr := (row_lt (show 2 ≤ t by omega)).trans_le hj
      have hg : A n t ≤ 2 ^ (2 * t * (n - t + 1)) := by
        rw [h.law n t hj]
        exact (block (fun i hi k hk => (ih i (hi.trans_lt hr) k hk).1) _ _ _ le_rfl).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (row_bound _)))
      refine ⟨hg.trans (Nat.pow_le_pow_right (by decide) ?_), hg⟩
      have e := Nat.sub_add_cancel hj
      have ht : 2 ≤ t := by omega
      nlinarith [Nat.zero_le ((n - t) ^ 2), Nat.mul_le_mul_left t ht]

end Hanna

/-- Weight of a starting row. The linear term pays for summing over choices. -/
def weight (r : ℕ) := 2 ^ (2 * r ^ 2 + r)

private theorem geometric (r : ℕ) : ∑ i ∈ range r, 2 ^ i ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    omega

namespace Hanna

variable (h : Hanna A)
include h

theorem strict_steps (r : ℕ) : ∑ i ∈ range r, A r i * weight i ≤ weight r := by
  calc
    _ ≤ ∑ i ∈ range r, 2 ^ (2 * r ^ 2) * 2 ^ i := by
      refine sum_le_sum fun i hi => ?_
      have e := mem_range.mp hi
      refine (Nat.mul_le_mul_right _ (h.size r i e.le).2).trans ?_
      unfold weight
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have t := Nat.sub_add_cancel e.le
      nlinarith [Nat.mul_le_mul_left i e, Nat.zero_le ((r - i) ^ 2)]
    _ ≤ 2 ^ (2 * r ^ 2) * 2 ^ r := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (geometric r)
    _ = weight r := (pow_add _ _ _).symm

/-- Applying one more power beats any factor L up to a controlled error.
A large diagonal entry already pays for the whole term. In the other
rows the strict steps and diagonal together cost at most L + 1. -/
theorem defect (L m r s : ℕ) :
    L * power A m r s ≤ power A (m + 1) r s + L * (L + 1) ^ m * weight r := by
  induction m generalizing r with
  | zero =>
    have e : L ≤ L * weight r := Nat.le_mul_of_pos_right _ (by unfold weight; positivity)
    rw [pow_zero, mul_one]
    simp only [power]
    split <;> simp only [mul_one, mul_zero] <;> omega
  | succ m ih =>
    rcases le_total L (A r r) with ge | le
    · refine (Nat.mul_le_mul_right _ ge).trans ?_
      rw [power_step A (m + 1), sum_range_succ]
      omega
    have hw : ∑ i ∈ range (r + 1), A r i * weight i ≤ (L + 1) * weight r := by
      rw [sum_range_succ, add_mul, one_mul, add_comm (L * _)]
      exact Nat.add_le_add (h.strict_steps r) (Nat.mul_le_mul_right _ le)
    calc
      _ = ∑ i ∈ range (r + 1), A r i * (L * power A m i s) := by
        rw [power_step, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ ∑ i ∈ range (r + 1),
            A r i * (power A (m + 1) i s + L * (L + 1) ^ m * weight i) :=
        sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ih i)
      _ = power A (m + 2) r s +
            L * (L + 1) ^ m * ∑ i ∈ range (r + 1), A r i * weight i := by
        simp only [mul_add, sum_add_distrib]
        rw [power_step A (m + 1), mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := by
        have e := Nat.mul_le_mul_left (L * (L + 1) ^ m) hw
        rw [pow_succ (L + 1)]
        exact Nat.add_le_add_left (by simpa only [mul_assoc] using e) _

end Hanna

def rowSum (A : Array2) (n : ℕ) := ∑ j ∈ range (n + 1), A n j

private theorem absorb (n L : ℕ) :
    (n + 1) * (L * (L + 1) ^ (n + 1) * 2 ^ (4 * n)) ≤
      (2 * ((L + 1) * (L + 1) * 2 ^ 4)) ^ (n + 1) := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ ?_) (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (Nat.le_succ _).trans
    (by simpa using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ n + 1 by omega))

namespace Hanna

variable (h : Hanna A)
include h

theorem row_positive (n : ℕ) : 0 < rowSum A n := by
  have e : A n 0 ≤ rowSum A n :=
    single_le_sum (f := A n) (fun _ _ => Nat.zero_le _) (by simp)
  rw [h.first_col] at e
  exact e

theorem row_defect (n L : ℕ) :
    L * rowSum A n ≤ rowSum A (n + 1) + (2 * ((L + 1) * (L + 1) * 2 ^ 4)) ^ (n + 1) := by
  let err := L * (L + 1) ^ (n + 1) * 2 ^ (4 * n)
  unfold rowSum
  rw [mul_sum, sum_range_succ (A (n + 1))]
  calc
    _ ≤ ∑ j ∈ range (n + 1), (A (n + 1) j + err) := by
      apply sum_le_sum
      intro j hj
      have e : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [h.law _ _ e, h.law _ _ (e.trans (Nat.le_succ _)),
        show n + 1 - j + 1 = n - j + 1 + 1 by omega]
      refine (h.defect L _ _ _).trans (Nat.add_le_add_left ?_ _)
      have w : 2 * row j ^ 2 + row j ≤ 4 * n := by have := row_bound j; omega
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.pow_le_pow_right (by decide) w)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
      exact Nat.add_le_add (Nat.le_add_right _ _) (absorb n L)

/-- Every positive integer occurs on the diagonal. Flattening a diagonal
entry of a power therefore provides a column with any prescribed base. -/
theorem dominates (B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ n in atTop, B ^ (n + 1) ≤ rowSum A n := by
  let i := B ^ 2
  have hi : 1 ≤ i := Nat.one_le_pow _ _ hB
  let m := tri i + 1
  have d : A m m = i := by
    rw [h.law m m le_rfl, Nat.sub_self, show 0 + 1 = 1 by rfl]
    obtain ⟨hr, hc⟩ := slot_at hi
    unfold m
    rw [hr, hc, power_step A 0]
    rw [sum_eq_single_of_mem 1 (by simp; exact hi)]
    · simp [power, h.second_col i hi]
    · intro b _ hb
      simp [power, hb]
  let j := tri m + m
  filter_upwards [eventually_ge_atTop (2 * j)] with n hn
  have hj : j ≤ n := by omega
  have a : A n j = i ^ (n - j + 1) := by
    rw [h.law n j hj]
    obtain ⟨hr, hc⟩ := slot_at (le_refl m)
    change power A _ (row (tri m + m)) (col (tri m + m)) = _
    rw [hr, hc, diagonal, d]
  refine le_trans ?_ (single_le_sum (f := A n) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))
  rw [a, show i = B ^ 2 by rfl, ← pow_mul]
  exact Nat.pow_le_pow_right hB (by omega)

/-- The successive row - sum ratio tends to positive infinity. -/
theorem growth :
    Tendsto (fun n => (rowSum A (n + 1) : ℝ) / rowSum A n) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨L, hL⟩ := exists_nat_gt x
  filter_upwards [h.dominates (2 * ((L + 1 + 1) * (L + 1 + 1) * 2 ^ 4)) (by change 0 < _; positivity)]
    with n hn
  apply hL.le.trans
  apply (le_div_iff₀ (show (0 : ℝ) < rowSum A n by exact_mod_cast h.row_positive n)).mpr
  have e := h.row_defect n (L + 1)
  rw [add_mul, one_mul] at e
  exact_mod_cast (show L * rowSum A n ≤ rowSum A (n + 1) by omega)

end Hanna

theorem ratio :
    Tendsto (fun n => (rowSum triangle (n + 1) : ℝ) / rowSum triangle n) atTop atTop :=
  isHanna.growth

end PowerTriangle
