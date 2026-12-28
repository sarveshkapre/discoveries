import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The ratio limit for Hanna's flattened columns (A105540 and A105541)

The power and flattening conventions are shared with the companion A105535
formalization. Here the power depends on the column. The diagonal is one
and a falling factorial gives a lower bound on the first column of a power.
-/

namespace ColumnPowers

open Finset Filter Topology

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

theorem row_bound (j : ℕ) : row j ^ 2 + row j ≤ 2 * j := by
  rw [← double_tri]
  have := slot j
  omega

theorem row_lt {j : ℕ} (hj : 2 ≤ j) : row j < j := by
  by_contra! e
  nlinarith [row_bound j]

/-- Two initial values are necessary because the first two entries of
the flattened matrix already lie in column zero. -/
structure Hanna (A : Array2) : Prop where
  seed : A 0 0 = 1
  step : A 1 0 = 1
  lower : ∀ i j, i < j → A i j = 0
  law : ∀ n j, j ≤ n → A n j = power A (j + 1) (row (n - j)) (col (n - j))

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
  else if row (n - j) < n then
    power (fun i k => if _h : i < n then triangle i k else 0)
      (j + 1) (row (n - j)) (col (n - j))
  else 1
termination_by n

private theorem initial {n j : ℕ} (hj : j ≤ n) (h : n ≤ row (n - j)) :
    j = 0 ∧ n ≤ 1 ∧ row (n - j) = n ∧ col (n - j) = 0 := by
  have ht := slot (n - j)
  have hr : row (n - j) ≤ 1 := by nlinarith [row_bound (n - j), Nat.sub_le n j]
  rcases show row (n - j) = 0 ∨ row (n - j) = 1 by omega with e | e <;>
    rw [e] at ht <;> norm_num [tri] at ht <;> omega

theorem isHanna : Hanna triangle where
  seed := by rw [triangle]; simp
  step := by
    have r : row 1 = 1 := (slot_at (show 0 ≤ 1 by decide)).1
    rw [triangle]
    simp [r]
  lower i j h := by rw [triangle, if_pos h]
  law n j hj := by
    by_cases h : row (n - j) < n
    · conv => lhs; rw [triangle, if_neg (not_lt.mpr hj), if_pos h]
      apply depends (n := n) _ _ _ _ h
      intro i hi k
      simp [hi]
    · obtain ⟨rfl, hn, hr, hc⟩ := initial hj (not_lt.mp h)
      rw [hr, hc]
      simp [power]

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

theorem unique {B : Array2} (g : Hanna B) : A = B := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    funext j
    rcases lt_or_ge n j with lt | le
    · rw [h.lower n j lt, g.lower n j lt]
    by_cases e : row (n - j) < n
    · rw [h.law n _ le, g.law n _ le]
      exact depends (fun i hi => congrFun (ih i hi)) _ _ _ e
    obtain ⟨rfl, hn, _⟩ := initial le (not_lt.mp e)
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · rw [h.seed, g.seed]
    · rw [h.step, g.step]

theorem unit (n : ℕ) : A n n = 1 := by
  have a : row 0 = 0 := (slot_at (le_refl 0)).1
  have b : col 0 = 0 := (slot_at (le_refl 0)).2
  rw [h.law n n le_rfl, Nat.sub_self, a, b, diagonal, h.seed, one_pow]

theorem step_one (m : ℕ) : power A m 1 0 = m := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power_step, sum_range_succ, sum_range_one, diagonal, h.seed, h.step, h.unit, ih]
    simp [Nat.add_comm]

theorem subdiagonal (n : ℕ) : A (n + 1) n = n + 1 := by
  have a : row 1 = 1 := (slot_at (show 0 ≤ 1 by decide)).1
  have b : col 1 = 0 := (slot_at (show 0 ≤ 1 by decide)).2
  rw [h.law _ _ (Nat.le_succ n), show n.succ - n = 1 by omega, a, b, h.step_one]

end Hanna

/-- Applying the factorial majorant once raises the parameter by one. -/
private theorem sum_factorial (p r : ℕ) :
    ∑ t ∈ range (r + 1), r.descFactorial (r - t) * p.ascFactorial t =
      (p + 1).ascFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.sub_self, Nat.descFactorial_zero, one_mul]
    have e :
        (∑ t ∈ range (r + 1), (r + 1).descFactorial (r + 1 - t) * p.ascFactorial t) =
          (r + 1) * (p + 1).ascFactorial r := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      rw [show r + 1 - t = r - t + 1 by omega, Nat.succ_descFactorial_succ, mul_assoc]
    rw [e, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial, Nat.ascFactorial_succ]
    ring

private theorem rising_le {i j : ℕ} (h : i ≤ j) (p : ℕ) :
    (p + 1).ascFactorial i ≤ (p + 1).ascFactorial j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Nat.ascFactorial_succ]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem pow_bound {r : ℕ} (h : ∀ i ≤ r, ∀ j ≤ i, A i j ≤ i.descFactorial (i - j))
    (p i s : ℕ) (hi : i ≤ r) :
    power A (p + 1) i s ≤ (p + 1).ascFactorial i := by
  induction p generalizing i with
  | zero =>
    rcases lt_or_ge i s with lt | le
    · rw [below _ _ _ _ lt]
      omega
    rw [power_step, sum_eq_single_of_mem s (mem_range.mpr (Nat.lt_succ_of_le le))]
    · simp only [power, if_true, mul_one, Nat.zero_add, Nat.one_ascFactorial]
      refine (h i hi s le).trans ?_
      have e := Nat.factorial_mul_descFactorial (Nat.sub_le i s)
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq e
    · intro t _ ht
      simp [power, ht]
  | succ p ih =>
    rw [power_step, ← sum_factorial]
    refine sum_le_sum fun j hj => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact Nat.mul_le_mul (h i hi j le) (ih j (le.trans hi))

namespace Hanna

variable (h : Hanna A)
include h

theorem entry (n j : ℕ) (hj : j ≤ n) : A n j ≤ n.descFactorial (n - j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases e : row (n - j) < n
    · rw [h.law n j hj]
      have hr : row (n - j) ≤ n - j := by nlinarith [row_bound (n - j)]
      refine (pow_bound (fun i hi k hk => ih i (hi.trans_lt e) k hk)
        j _ _ le_rfl).trans ((rising_le hr j).trans ?_)
      rw [← Nat.add_descFactorial_eq_ascFactorial, Nat.add_sub_of_le hj]
    obtain ⟨rfl, hn, _⟩ := initial hj (not_lt.mp e)
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · simp [h.seed]
    · simp [h.step]

theorem upper (p r s : ℕ) : power A (p + 1) r s ≤ (p + r) ^ r :=
  (pow_bound (fun i _ => h.entry i) p r s le_rfl).trans (Nat.ascFactorial_le_pow_add p r)

/-- Counting only diagonal and first subdiagonal steps suffices below. -/
theorem lower_power (p r : ℕ) : p.descFactorial r ≤ power A p r 0 := by
  induction p generalizing r with
  | zero =>
    cases r with
    | zero => simp [power]
    | succ r => rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; exact Nat.zero_le _
  | succ p ih =>
    cases r with
    | zero => simp [diagonal, h.seed]
    | succ r =>
      have e : (p + 1).descFactorial (r + 1) =
          (r + 1) * p.descFactorial r + p.descFactorial (r + 1) := by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
        by_cases le : r ≤ p
        · nlinarith [Nat.sub_add_cancel le, congrArg (· * p.descFactorial r) (Nat.sub_add_cancel le)]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : p < r)]
          simp
      rw [e, power_step, sum_range_succ, sum_range_succ, h.unit, h.subdiagonal, one_mul]
      exact Nat.add_le_add ((Nat.mul_le_mul_left _ (ih r)).trans (Nat.le_add_left _ _)) (ih _)

end Hanna

/-- Contribution from a strict first step of a path. -/
def gap (A : Array2) (p r s : ℕ) := ∑ i ∈ range r, A r i * power A p i s

namespace Hanna

variable (h : Hanna A)
include h

theorem split_power (p r s : ℕ) :
    power A (p + 1) r s = power A p r s + gap A p r s := by
  rw [power_step, sum_range_succ, h.unit, one_mul, add_comm, gap]

/-- A path through row r has at most r strict steps. This inequality
counts marked steps, including when the total number of steps is small. -/
theorem mark (p r s : ℕ) :
    (p + 1) * gap A p r s ≤ r * power A (p + 1) r s := by
  induction p generalizing r with
  | zero =>
    cases r with
    | zero => simp [gap]
    | succ r =>
      rw [Nat.zero_add, one_mul, h.split_power]
      exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | succ p ih =>
    have e : gap A (p + 1) r s = gap A p r s +
        ∑ i ∈ range r, A r i * gap A p i s := by
      simp only [gap, h.split_power, mul_add, sum_add_distrib]
    have t : (p + 1) * (∑ i ∈ range r, A r i * gap A p i s) + gap A (p + 1) r s
        ≤ r * gap A (p + 1) r s := by
      unfold gap
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have le : i + 1 ≤ r := mem_range.mp hi
      change (p + 1) * (A r i * gap A p i s) + A r i * power A (p + 1) i s ≤ _
      calc
        _ = A r i * ((p + 1) * gap A p i s + power A (p + 1) i s) := by ring
        _ ≤ A r i * ((i + 1) * power A (p + 1) i s) := by
          rw [add_mul i, one_mul]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (ih i) _)
        _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ le
    rw [h.split_power (p + 1)]
    have eq := congrArg ((p + 1) * ·) e
    nlinarith only [ih r, t, eq]

end Hanna

def rowSum (A : Array2) (n : ℕ) := ∑ j ∈ range (n + 1), A n j

/-- Use the distance from the diagonal to line up two consecutive rows. -/
def term (A : Array2) (n d : ℕ) := A n (n - d)

theorem by_offset (A : Array2) (n : ℕ) :
    rowSum A n = ∑ d ∈ range (n + 1), term A n d := by
  simpa [rowSum, term] using (sum_range_reflect (A n) (n + 1)).symm

def cap (k L : ℕ) := (5 * (L + 1) * k) ^ (5 * k)

namespace Hanna

variable (h : Hanna A)
include h

theorem read (n d : ℕ) (hd : d ≤ n) :
    term A n d = power A (n - d + 1) (row d) (col d) := by
  rw [term, h.law _ _ (Nat.sub_le _ _), Nat.sub_sub_self hd]

theorem mono (n : ℕ) : rowSum A n ≤ rowSum A (n + 1) := by
  rw [by_offset, by_offset, sum_range_succ (term A (n + 1))]
  refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
  intro d hd
  have le := Nat.le_of_lt_succ (mem_range.mp hd)
  rw [h.read n d le, h.read _ d (le.trans (Nat.le_succ n)),
    show n + 1 - d + 1 = n - d + 1 + 1 by omega, h.split_power (n - d + 1)]
  exact Nat.le_add_right _ _

theorem positive (n : ℕ) : 0 < rowSum A n := by
  have e : A n n ≤ rowSum A n :=
    single_le_sum (f := A n) (fun _ _ => Nat.zero_le _) (by simp)
  rw [h.unit] at e
  exact e

private theorem short_power {p r k : ℕ} (L s : ℕ) (hk : 1 ≤ k)
    (hr : r ≤ 5 * k) (hp : p ≤ L * r) :
    power A (p + 1) r s ≤ cap k L := by
  have e : p + r ≤ 5 * (L + 1) * k := by nlinarith
  exact (h.upper _ _ _).trans ((Nat.pow_le_pow_left e r).trans
    (Nat.pow_le_pow_right (by positivity) hr))

private theorem charge {r k : ℕ} (L p s : ℕ) (hk : 1 ≤ k) (hr : r ≤ 5 * k) :
    L * power A (p + 1) r s ≤
      L * power A p r s + power A (p + 1) r s + L * cap k L := by
  by_cases hp : p ≤ L * r
  · exact (Nat.mul_le_mul_left _ (h.short_power L s hk hr hp)).trans (Nat.le_add_left _ _)
  have e : L * gap A p r s ≤ power A (p + 1) r s := by
    by_cases z : r = 0
    · simp [gap, z]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
    rw [← mul_assoc, mul_comm r L]
    exact (Nat.mul_le_mul_right _ (by omega : L * r ≤ p + 1)).trans (h.mark _ _ _)
  have q := congrArg (L * ·) (h.split_power p r s)
  rw [mul_add] at q
  omega

/-- Compare the two row sums using the same offset for their common terms. -/
theorem comparison (n k L : ℕ) (hk : 1 ≤ k) (hr : ∀ d ≤ n + 1, row d ≤ 5 * k) :
    L * rowSum A (n + 1) ≤ L * rowSum A n + rowSum A (n + 1) +
      (n + 2) * (L * cap k L) := by
  have e : (∑ d ∈ range (n + 1), L * term A (n + 1) d)
      ≤ ∑ d ∈ range (n + 1), (L * term A n d + term A (n + 1) d + L * cap k L) := by
    refine sum_le_sum fun d hd => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hd)
    have ld := le.trans (Nat.le_succ n)
    rw [h.read n d le, h.read _ d ld, show n + 1 - d + 1 = n - d + 1 + 1 by omega]
    exact h.charge _ _ _ hk (hr _ ld)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    smul_eq_mul] at e
  have u : term A (n + 1) (n + 1) ≤ cap k L := by
    rw [h.read _ _ le_rfl, Nat.sub_self]
    exact h.short_power _ _ hk (hr _ le_rfl) (Nat.zero_le _)
  rw [by_offset, by_offset, sum_range_succ (term A (n + 1)), mul_add]
  nlinarith only [e, Nat.mul_le_mul_left L u, Nat.zero_le (term A (n + 1) (n + 1))]

end Hanna

private theorem row_mono : Monotone row := by
  intro i j h
  by_contra! lt
  have hm : StrictMono tri := strictMono_nat_of_lt_succ (by intro l; rw [tri_succ]; omega)
  have e := hm.monotone lt
  rw [tri_succ] at e
  have a := slot i
  have b := slot j
  omega

/-- Partition into blocks of four successive possible final row indices. -/
private theorem scale (K n : ℕ) (hK : 4 ≤ K) (hn : tri (4 * K) ≤ n) :
    ∃ k ≥ K, 8 * k ^ 2 ≤ n ∧ n + 2 ≤ 32 * k ^ 2 ∧ ∀ d ≤ n + 1, row d ≤ 5 * k := by
  let r := row (n + 1)
  let k := r / 4
  have hr : 4 * K ≤ r := by
    have e := row_mono (hn.trans (Nat.le_succ n))
    have u : row (tri (4 * K)) = 4 * K := (slot_at (Nat.zero_le (4 * K))).1
    rwa [u] at e
  have hk : K ≤ k := by unfold k; omega
  have h1 : 4 * k ≤ r := by unfold k; omega
  have h2 : r ≤ 5 * k := by unfold k; omega
  have a : r ^ 2 + r ≤ 2 * (n + 1) := row_bound _
  have b : 2 * (n + 1) ≤ r ^ 2 + 3 * r := by
    have s : col (n + 1) ≤ r ∧ tri r + col (n + 1) = n + 1 := slot _
    have := double_tri r
    omega
  refine ⟨k, hk, ?_, ?_, fun _ hd => (row_mono hd).trans h2⟩
  · nlinarith [Nat.pow_le_pow_left h1 2]
  · nlinarith [Nat.pow_le_pow_left h2 2]

namespace Hanna

variable (h : Hanna A)
include h

/-- In a row at scale k, one long power reaching row 3k already
contributes at least k to the power 6k. -/
theorem large_term (n k : ℕ) (hk : 4 ≤ k) (hn : 8 * k ^ 2 ≤ n) :
    (k ^ 6) ^ k ≤ rowSum A n := by
  let d := tri (3 * k)
  have e : 2 * d = (3 * k) ^ 2 + 3 * k := double_tri _
  have hd : d ≤ n := by nlinarith
  have q : k ^ 2 ≤ n - d + 1 + 1 - 3 * k := by
    have : k ^ 2 + 3 * k + d ≤ n + 2 := by nlinarith
    omega
  have hr : row d = 3 * k := (slot_at (Nat.zero_le (3 * k))).1
  have hc : col d = 0 := (slot_at (Nat.zero_le (3 * k))).2
  rw [by_offset]
  refine le_trans ?_ (single_le_sum (f := term A n) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hd)))
  rw [h.read n d hd, hr, hc, show (k ^ 6) ^ k = (k ^ 2) ^ (3 * k) by
    rw [← pow_mul, ← pow_mul]; congr 1; ring]
  exact (Nat.pow_le_pow_left q _).trans
    ((Nat.pow_sub_le_descFactorial _ _).trans (h.lower_power _ _))

end Hanna

private theorem absorb (n k L : ℕ) (hk : 4 ≤ k) (hL : 1 ≤ L)
    (hn : n + 2 ≤ 32 * k ^ 2) (hb : 128 * L * (5 * (L + 1)) ^ 5 ≤ k) :
    (n + 2) * (L * cap k L) ≤ (k ^ 6) ^ k := by
  let C := 5 * (L + 1)
  have a : k ^ 2 ≤ 4 ^ k := by
    have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 2
    rw [← pow_mul, mul_comm k, pow_mul] at e
    exact e
  have b : 32 * L ≤ (32 * L) ^ k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 32 * L) (by omega : 1 ≤ k)
  calc
    _ ≤ (32 * L) * k ^ 2 * cap k L := by
      rw [show 32 * L * k ^ 2 * cap k L = 32 * k ^ 2 * (L * cap k L) by ring]
      exact Nat.mul_le_mul_right _ hn
    _ ≤ (32 * L) ^ k * 4 ^ k * cap k L := Nat.mul_le_mul_right _ (Nat.mul_le_mul b a)
    _ = (128 * L * C ^ 5 * k ^ 5) ^ k := by
      unfold cap C
      rw [pow_mul, mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.mul_le_mul_right (k ^ 5) hb).trans_eq (by ring)) _

namespace Hanna

variable (h : Hanna A)
include h

/-- An explicit threshold for any prescribed relative error 2 / M. -/
def threshold (M : ℕ) := tri (4 * (4 + 128 * (M + 1) * (5 * (M + 1 + 1)) ^ 5))

theorem relative (M n : ℕ) (hn : threshold M ≤ n) :
    M * rowSum A (n + 1) ≤ (M + 2) * rowSum A n := by
  obtain ⟨k, hk, lo, hi, hr⟩ := scale (4 + 128 * (M + 1) * (5 * (M + 1 + 1)) ^ 5)
    n (Nat.le_add_right _ _) hn
  have e := h.comparison n k (M + 1) (by omega) hr
  have a := (absorb n k (M + 1) (by omega) (by omega) hi (by omega)).trans
    (h.large_term n k (by omega) lo)
  nlinarith only [e, a]

theorem growth :
    Tendsto (fun n => (rowSum A (n + 1) : ℝ) / rowSum A n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have pos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have small : (2 : ℝ) < M * ε := (div_lt_iff₀ he).mp hM
  filter_upwards [eventually_ge_atTop (threshold M)] with n hn
  have p : (0 : ℝ) < rowSum A n := by exact_mod_cast h.positive n
  have lower : (1 : ℝ) ≤ rowSum A (n + 1) / (rowSum A n : ℝ) := by
    rw [le_div_iff₀ p, one_mul]
    exact_mod_cast h.mono n
  have up : (M : ℝ) * rowSum A (n + 1) ≤ ((M : ℝ) + 2) * rowSum A n := by
    exact_mod_cast h.relative M n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lower), sub_lt_iff_lt_add, div_lt_iff₀ p]
  apply lt_of_mul_lt_mul_left _ pos.le
  nlinarith only [up, mul_lt_mul_of_pos_right small p]

end Hanna

theorem ratio :
    Tendsto (fun n => (rowSum triangle (n + 1) : ℝ) / rowSum triangle n) atTop (𝓝 1) :=
  isHanna.growth

end ColumnPowers
