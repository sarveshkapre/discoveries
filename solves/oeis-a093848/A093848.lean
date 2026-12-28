import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Count
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Parity runs and their square-root deficit (A093848)

Benoit Cloitre asked for the exponent in 2n - a(n). We first construct
the lexicographically earliest strictly increasing sequence and certify its
prescribed run lengths. Position zero is an auxiliary sentinel throughout.
-/

namespace ParityRuns

open Finset Filter Topology Real

/-- Completed run endpoints, latest first. -/
def ends : ℕ → List ℕ
  | 0 => []
  | i + 1 =>
    let t := ends i
    (t.headD 0 + (2*(i+1) - (t.countP (· ≤ i) + 1))) :: t

def last (i : ℕ) := (ends i).headD 0

def idx : ℕ → ℕ
  | 0 => 0
  | n + 1 => (ends n).countP (· < n+1) + 1

def term (n : ℕ) := 2*n - idx n

theorem next_end (i : ℕ) : last (i+1) = last i + term (i+1) := by
  simp [last, ends, term, idx]

theorem length_ends (i : ℕ) : (ends i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ends, ih]

theorem idx_le (n : ℕ) : idx n ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [idx]
    exact Nat.succ_le_succ ((List.countP_le_length).trans (length_ends n).le)

theorem increasing : StrictMono last := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [next_end, term]
  have := idx_le (i+1)
  omega

theorem all_ends (i : ℕ) :
    (ends i).reverse = (List.range i).map (fun j => last (j+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    change (last (i+1) :: ends i).reverse = _
    rw [List.reverse_cons]

/-- Block i+1 starts just after endpoint i. -/
theorem block {i n : ℕ}
    (lo : last i < n) (hi : n ≤ last (i+1)) :
    idx n = i+1 := by
  have hi' : i ≤ last i := increasing.id_le i
  rw [show idx n = (ends (n-1)).countP (· < n) + 1 by
    cases n with
    | zero => omega
    | succ n => rfl]
  rw [← List.countP_reverse, all_ends, List.countP_map,
    show n-1 = i + (n-1-i) by omega, List.range_add, List.countP_append]
  congr 1
  have first : ((List.range i).countP
      ((fun e => decide (e < n)) ∘ (fun j => last (j+1)))) = i := by
    conv_rhs => rw [← List.length_range (n := i)]
    apply List.countP_eq_length.mpr
    intro k hk
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact lt_of_le_of_lt (increasing.monotone (List.mem_range.mp hk)) lo
  rw [first, List.countP_map]
  suffices ((List.range (n-1-i)).countP
      (((fun e => decide (e < n)) ∘ (fun j => last (j+1))) ∘ (fun x => i+x))) = 0 by
    rw [this, Nat.add_zero]
  apply List.countP_eq_zero.mpr
  intro k _
  simp only [Function.comp_apply, decide_eq_true_eq, not_lt]
  exact le_trans hi (increasing.monotone (by omega))

private theorem locate {n i : ℕ} (hn : 0 < n) (h : n ≤ last (i+1)) :
    ∃ j, last j < n ∧ n ≤ last (j+1) := by
  induction i with
  | zero => exact ⟨0, hn, h⟩
  | succ i ih =>
    by_cases e : n ≤ last (i+1)
    · exact ih e
    · exact ⟨i+1, by omega, h⟩

theorem position {n : ℕ} (hn : 0 < n) :
    last (idx n - 1) < n ∧ n ≤ last (idx n) := by
  obtain ⟨j, l, h⟩ := locate hn (increasing.id_le (n+1) |>.trans' (Nat.le_succ _))
  rw [block l h, Nat.add_sub_cancel]
  exact ⟨l, h⟩

theorem idx_pos {n : ℕ} (hn : 0 < n) : 0 < idx n := by
  cases n with
  | zero => omega
  | succ n => exact Nat.succ_pos _

theorem advance (n : ℕ) :
    idx n ≤ idx (n+1) ∧ idx (n+1) ≤ idx n + 1 := by
  by_cases h : n = 0
  · subst n; decide
  have h₁ := position (Nat.pos_of_ne_zero h)
  have h₂ := position (n := n+1) (Nat.succ_pos n)
  have e₁ := increasing.lt_iff_lt.mp (lt_of_lt_of_le h₁.1 (by omega : n ≤ last (idx (n+1))))
  have e₂ := increasing.le_iff_le.mp
    (show last (idx (n+1)-1) ≤ last (idx n) by omega)
  omega

theorem term_strict : StrictMono term := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold term
  have := advance n
  have := idx_le n
  omega

/-- Strict increase and the given alternating run lengths. Taking the
endpoint difference fixes the size of each run. -/
structure Follows (a e : ℕ → ℕ) : Prop where
  start : a 0 = 0
  first : a 1 = 1
  strict : StrictMono a
  zero : e 0 = 0
  cut (i : ℕ) : e (i+1) = e i + a (i+1)
  parity {i n : ℕ} : e i < n → n ≤ e (i+1) → a n % 2 = (i+1) % 2

theorem follows : Follows term last where
  start := rfl
  first := by decide
  strict := term_strict
  zero := rfl
  cut := next_end
  parity := by
    intro i n l h
    have eq := block l h
    have := idx_le n
    unfold term
    omega

private theorem same_cuts {a e : ℕ → ℕ} (h : Follows a e)
    (n : ℕ) (he : ∀ j ≤ n, a j = term j) : e n = last n := by
  induction n with
  | zero => exact h.zero
  | succ n ih =>
    rw [h.cut, next_end, he _ le_rfl, ih (fun j hj => he j (by omega))]

/-- At every possible first difference the constructed sequence wins. -/
theorem earliest {a e : ℕ → ℕ} (h : Follows a e) (n : ℕ)
    (he : ∀ j ≤ n, a j = term j) : term (n+1) ≤ a (n+1) := by
  by_cases hn : n = 0
  · subst n; rw [h.first, follows.first]
  have hn' := Nat.pos_of_ne_zero hn
  have str : a n < a (n+1) := h.strict (Nat.lt_succ_self n)
  rw [he _ le_rfl] at str
  have lim := idx_le n
  have adv := advance n
  by_cases s : idx n = idx (n+1)
  · have hp := idx_pos hn'
    have e₁ := same_cuts h (idx n) fun j h => he j (h.trans lim)
    have e₂ := same_cuts h (idx n-1) fun j h => he j (by omega)
    have L : e (idx n-1) < n+1 := by rw [e₂]; exact (position hn').1.trans (by omega)
    have U : n+1 ≤ e (idx n-1+1) := by
      rw [Nat.sub_add_cancel hp, e₁, s]
      exact (position (Nat.succ_pos n)).2
    have hp' := h.parity L U
    unfold term at str ⊢
    omega
  · unfold term at str ⊢
    omega

theorem mass (k : ℕ) :
    last k + (∑ j ∈ range k, idx (j+1)) = k*(k+1) := by
  induction k with
  | zero => simp [last, ends]
  | succ k ih =>
    rw [sum_range_succ, next_end, term]
    have := idx_le (k+1)
    rw [show (k+1) * ((k+1)+1) = k*(k+1)+2*(k+1) by ring]
    omega

theorem coarse (k : ℕ) : k*(k+1) ≤ 2*last k ∧ last k ≤ k^2 := by
  induction k with
  | zero => simp [last, ends]
  | succ k ih =>
    rw [next_end, term]
    have h := idx_le (k+1)
    have l := idx_pos (n := k+1) (Nat.succ_pos k)
    rw [show (k+1) * ((k+1)+1) = k*(k+1)+2*(k+1) by ring,
        show (k+1)^2 = k^2+2*k+1 by ring]
    omega

theorem idx_mono : Monotone idx := monotone_nat_of_le_succ fun n => (advance n).1

theorem initial {n : ℕ} (hn : 0 < n) :
    n ≤ (idx n)^2 ∧ (idx n)^2 ≤ 4*n := by
  have l := (position hn).1
  have h := (coarse (idx n-1)).1
  have u := idx_le n
  have p := idx_pos hn
  rw [Nat.sub_add_cancel p, Nat.sub_mul, Nat.one_mul] at h
  exact ⟨(position hn).2.trans (coarse (idx n)).2, by rw [sq]; omega⟩

private theorem at_end {n : ℕ} (hn : 0 < n) :
    last (idx n) ≤ n + 2 * idx n := by
  have p := idx_pos hn
  have e := next_end (idx n-1)
  rw [Nat.sub_add_cancel p, term] at e
  have := (position hn).1
  omega

private theorem partial_bound (k : ℕ) :
    ∑ j ∈ range k, idx (j+1) ≤ k * idx k := by
  calc
    _ ≤ ∑ _j ∈ range k, idx k := sum_le_sum fun j hj =>
      idx_mono (mem_range.mp hj)
    _ = _ := by simp

theorem refined_nat {n : ℕ} (hn : 0 < n) :
    (idx n)^2 ≤ n + idx n * (1 + idx (idx n)) := by
  have h := mass (idx n)
  rw [Nat.mul_add, Nat.mul_one] at h
  have l := at_end hn
  have t := partial_bound (idx n)
  rw [sq, Nat.mul_add, Nat.mul_one]
  omega

theorem root_range {n : ℕ} (hn : 0 < n) :
    √(n : ℝ) ≤ idx n ∧ (idx n : ℝ) ≤ 2*√n := by
  have l : (n : ℝ) ≤ (idx n : ℝ)^2 := by exact_mod_cast (initial hn).1
  have h : (idx n : ℝ)^2 ≤ 4*n := by exact_mod_cast (initial hn).2
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity, l⟩,
    le_of_sq_le_sq (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]) (by positivity)⟩

theorem error {n : ℕ} (hn : 0 < n) :
    (idx n : ℝ) - √n ≤ 3 * √(idx n : ℝ) := by
  have hp := idx_pos hn
  have hk : 0 < (idx n : ℝ) := by exact_mod_cast hp
  have z : (idx n : ℝ)^2 ≤ (n : ℝ) + idx n * (1 + (idx (idx n) : ℝ)) := by
    exact_mod_cast refined_nat hn
  have e : (1 : ℝ) ≤ √(idx n : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using
      (show (1 : ℝ) ≤ idx n by exact_mod_cast hp))
  have l := (root_range hn).1
  have h := (root_range hp).2
  apply le_of_mul_le_mul_left _ hk
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ),
    mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg (n : ℝ)), mul_le_mul_of_nonneg_left h hk.le,
    mul_le_mul_of_nonneg_left e hk.le]

theorem expansion {n : ℕ} (hn : 0 < n) :
    √(n : ℝ) ≤ 2 * (n : ℝ) - term n ∧
    2 * (n : ℝ) - term n ≤ √n + 6 * √(√n) := by
  have e : 2 * (n : ℝ) - term n = idx n := by
    unfold term
    rw [Nat.cast_sub (by have := idx_le n; omega)]
    push_cast
    ring
  have h : √(idx n : ℝ) ≤ 2 * √(√n) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by
      nlinarith [(root_range hn).2, Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ)),
        Real.sqrt_nonneg (n : ℝ)]⟩
  rw [e]
  exact ⟨(root_range hn).1, by linarith [error hn]⟩

/-- The exponent in Cloitre's question is one half with coefficient one. -/
theorem asymptotic :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) - term n) / √n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ht
  have hv : Tendsto (fun n : ℕ => 1 + 6 / √(√(n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hu.const_div_atTop 6)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (one_le_div (by positivity)).mpr (expansion hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ (by positivity : 0 < √(n : ℝ))).mpr
    have e : 6 / √(√(n : ℝ)) * √n = 6 * √(√n) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))]
    rw [add_mul, one_mul, e]
    exact (expansion hn).2

/-- A linear approximation to the inverse endpoint equation, with an
explicit error. This will control even the small terms in the expansion. -/
theorem residual {n : ℕ} (hn : 0 < n) :
    |2 * (idx n : ℝ) * (idx n - √n) -
      ∑ j ∈ range (idx n), (idx (j+1) : ℝ)| ≤ 10 * idx n := by
  have m : (last (idx n) : ℝ) + (∑ j ∈ range (idx n), (idx (j+1) : ℝ)) =
      idx n * ((idx n : ℝ) + 1) := by exact_mod_cast mass (idx n)
  have lo : (n : ℝ) ≤ last (idx n) := by exact_mod_cast (position hn).2
  have hi : (last (idx n) : ℝ) ≤ n + 2 * (idx n : ℝ) := by exact_mod_cast at_end hn
  have he := pow_le_pow_left₀ (sub_nonneg.mpr (root_range hn).1) (error hn) 2
  have ht := sq_nonneg ((idx n : ℝ) - √n)
  rw [abs_le]
  constructor <;> nlinarith [Real.sq_sqrt (Nat.cast_nonneg (idx n)),
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- A comparison principle with a universal constant. Test an approximation
against the half-average equation rather than solving the inverse recurrence. -/
theorem stability (u : ℕ → ℝ)
    (h : ∀ m : ℕ, 0 < m →
      |2 * (idx m : ℝ) * (u m - √m) - ∑ j ∈ range (idx m), u (j+1)| ≤ 8 * idx m)
    (n : ℕ) (hn : 0 < n) : |(idx n : ℝ) - u n| ≤ 18 := by
  let err (j : ℕ) := |(idx j : ℝ) - u j|
  obtain ⟨m, hmem, hmax⟩ := exists_max_image (Icc 1 n) err ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  obtain ⟨hm, hmn⟩ := mem_Icc.mp hmem
  have hu : |(∑ j ∈ range (idx m), (idx (j+1) : ℝ)) -
             ∑ j ∈ range (idx m), u (j+1)| ≤ (idx m : ℝ) * err m := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ range (idx m), err m := by
        apply sum_le_sum
        intro j hj
        apply hmax
        have := mem_range.mp hj
        have := idx_le m
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      _ = _ := by simp
  apply (hmax n (mem_Icc.mpr ⟨hn, le_rfl⟩)).trans
  have hp : (0 : ℝ) < idx m := by exact_mod_cast idx_pos hm
  apply le_of_mul_le_mul_left _ hp
  obtain ⟨a, b⟩ := abs_le.mp (residual hm)
  obtain ⟨c, d⟩ := abs_le.mp (h m hm)
  obtain ⟨e, f⟩ := abs_le.mp hu
  unfold err at *
  rcases le_total (u m) (idx m : ℝ) with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at e f ⊢
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at e f ⊢
    nlinarith

end ParityRuns
