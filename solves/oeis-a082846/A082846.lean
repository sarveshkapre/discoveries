import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mean of Cloitre's three-letter filling rule

The seed is 123, with the first new anchor at position 6, as in the
worked example in A082846. Edges store two successive letters. After
the initial three letters the edge stream has the form S, σS, σ²S, ...
-/

namespace CyclicFill

open Filter Topology

inductive Edge where
  | e31 | e12 | e23 | e22 | e13 | e32 | e33
  deriving DecidableEq

open Edge

def src : Edge → ℕ
  | e12 | e13 => 1
  | e22 | e23 => 2
  | _ => 3

def dst : Edge → ℕ
  | e31 => 1
  | e12 | e22 | e32 => 2
  | _ => 3

def expand : Edge → List Edge
  | e31 => [e31]
  | e12 => [e12, e22]
  | e23 => [e23, e31, e13]
  | e22 => [e23, e32]
  | e13 => [e12, e23, e33]
  | e32 => [e31, e12]
  | e33 => [e31, e12, e23]

/-- After the previous anchor x, insert y−1 cyclic fillers and then y. -/
def gap (x y : ℕ) := ((List.range (y - 1)).map fun i => (x + i) % 3 + 1) ++ [y]

def follows (x : ℕ) : List Edge → Bool
  | [] => true
  | e :: w => x == src e && follows (dst e) w

theorem local_rule (e : Edge) :
    follows (src e) (expand e) = true ∧
    (expand e).map dst = gap (src e) (dst e) ∧
    (expand e).length = dst e ∧ (expand e).getLast?.map dst = some (dst e) := by
  cases e <;> decide

def seed : List Edge := [e31, e12, e23]

def grow : ℕ → Edge → List Edge
  | 0, e => [e]
  | k + 1, e => (expand e).flatMap (grow k)

def layers : ℕ → List Edge
  | 0 => []
  | k + 1 => layers k ++ seed.flatMap (grow k)

private lemma grow_add (k j : ℕ) (e : Edge) :
    grow (k + j) e = (grow k e).flatMap (grow j) := by
  induction k generalizing e with
  | zero => simp [grow]
  | succ k ih =>
    rw [Nat.succ_add, grow, grow, List.flatMap_assoc]
    exact congrArg (fun f => (expand e).flatMap f) (funext ih)

/-- The old edge stream drives the blocks immediately after 123123. -/
theorem unfold_layers (k : ℕ) :
    layers (k + 1) = seed ++ (layers k).flatMap expand := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : grow 1 = expand := by funext e; cases e <;> rfl
    have step : grow (k + 1) = fun e => (grow k e).flatMap expand := by
      funext e
      rw [grow_add k 1, eq]
    conv_lhs => rw [layers, ih]
    conv_rhs => rw [layers]
    rw [List.flatMap_append, List.flatMap_assoc, List.append_assoc, step]

def mass (w : List Edge) := (w.map dst).sum

private lemma mass_expand (w : List Edge) : mass w = (w.flatMap expand).length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [List.flatMap_cons, List.length_append, (local_rule e).2.2.1, ← ih]
    rfl

private def L (k : ℕ) (e : Edge) : ℝ := (grow k e).length

private lemma six (e : Edge) :
    (grow 6 e).length + (grow 2 e).length + 1 =
      2 * (grow 5 e).length + (grow 3 e).length := by
  cases e <;> decide +kernel

private lemma recurrence (k : ℕ) (e : Edge) :
    L (k + 6) e + L (k + 2) e + L k e =
      2 * L (k + 5) e + L (k + 3) e := by
  have aux (w : List Edge) :
      (w.flatMap (grow 6)).length + (w.flatMap (grow 2)).length + w.length =
        2 * (w.flatMap (grow 5)).length + (w.flatMap (grow 3)).length := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := six x
      omega
  unfold L
  rw [grow_add k 6, grow_add k 2, grow_add k 5, grow_add k 3]
  exact_mod_cast aux (grow k e)

def poly (x : ℝ) := x ^ 5 - x ^ 4 - x ^ 3 - 2 * x ^ 2 - x - 1

def Root (x : ℝ) : Prop := 2.0943093717 ≤ x ∧ x ≤ 2.0943093718 ∧ poly x = 0

theorem root_exists : ∃ c, Root c := by
  have cont : Continuous poly := by unfold poly; fun_prop
  obtain ⟨c, hc, eq⟩ := intermediate_value_Icc
    (show (2.0943093717 : ℝ) ≤ 2.0943093718 by norm_num) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (poly 2.0943093717) (poly 2.0943093718) by
      constructor <;> norm_num [poly])
  exact ⟨c, hc.1, hc.2, eq⟩

/-- Coefficients of the length recurrence after removing the factor X-c. -/
private def A (c : ℝ) := c - 2
private def B (c : ℝ) := c * A c
private def C (c : ℝ) := c * B c - 1
private def D (c : ℝ) := c * C c + 1
private def E (c : ℝ) := c * D c

private lemma coefficients {c : ℝ} (h : Root c) :
    |A c| ≤ 0.1 ∧ |B c| ≤ 0.2 ∧ |C c| ≤ 0.6 ∧ |D c| ≤ 0.24 ∧ |E c| ≤ 0.48 := by
  have l := h.1
  have u := h.2.1
  have a : 0.094309 ≤ A c ∧ A c ≤ 0.094310 := by unfold A; constructor <;> linarith
  have b : 0.19751 ≤ B c ∧ B c ≤ 0.19752 := by unfold B; constructor <;> nlinarith
  have d : -0.58636 ≤ C c ∧ C c ≤ -0.58633 := by unfold C; constructor <;> nlinarith
  have f : -0.22803 ≤ D c ∧ D c ≤ -0.22795 := by unfold D; constructor <;> nlinarith
  unfold E
  simp only [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

private def err (c : ℝ) (k : ℕ) (e : Edge) := L (k + 1) e - c * L k e

private lemma relation {c : ℝ} (h : Root c) (k : ℕ) (e : Edge) :
    err c (k + 5) e = -(A c * err c (k + 4) e + B c * err c (k + 3) e +
      C c * err c (k + 2) e + D c * err c (k + 1) e + E c * err c k e) := by
  have root := h.2.2
  unfold poly at root
  unfold err E D C B A
  linear_combination recurrence k e - (c - 1) * L k e * root

private lemma short (k : ℕ) (hk : k ≤ 5) (e : Edge) : L k e ≤ 243 := by
  have bound : ∀ i : Fin 6, (grow i.val e).length ≤ 243 := by cases e <;> decide +kernel
  unfold L
  exact_mod_cast bound ⟨k, by omega⟩

private lemma error_bound {c : ℝ} (h : Root c) (e : Edge) (k : ℕ) :
    |err c k e| ≤ 1000 * (4 / 3 : ℝ) ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 5
    · have step := short (k + 1) small e
      have prev := short k (by omega) e
      have l : 0 ≤ L k e := by unfold L; positivity
      have u : 0 ≤ L (k + 1) e := by unfold L; positivity
      have inc := one_le_pow₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num) (n := k)
      rw [err, abs_le]
      constructor <;> nlinarith [h.1, h.2.1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    obtain ⟨a, b, d, f, g⟩ := coefficients h
    rw [relation h, abs_neg]
    have prod {x y : ℝ} {i : ℕ} (p : |x| ≤ y) (hi : i < j + 5) :
        |x * err c i e| ≤ y * (1000 * (4 / 3 : ℝ) ^ i) := by
      rw [abs_mul]
      exact mul_le_mul p (ih i hi) (abs_nonneg _) ((abs_nonneg _).trans p)
    have bound := abs_add_le (A c * err c (j + 4) e + B c * err c (j + 3) e)
      (C c * err c (j + 2) e)
    have xy := (abs_add_le _ _).trans (add_le_add
      (prod a (show j + 4 < j + 5 by omega)) (prod b (show j + 3 < j + 5 by omega)))
    have xyz := bound.trans (add_le_add xy (prod d (by omega)))
    have xyzw := (abs_add_le _ _).trans (add_le_add xyz (prod f (show j + 1 < j + 5 by omega)))
    refine ((abs_add_le _ _).trans (add_le_add xyzw (prod g (by omega)))).trans ?_
    simp only [pow_add]
    linarith [show (0 : ℝ) ≤ (4 / 3 : ℝ) ^ j by positivity]

def error (c : ℝ) (w : List Edge) : ℝ := (mass w : ℝ) - c * w.length

private lemma error_join (c : ℝ) (v w : List Edge) :
    error c (v ++ w) = error c v + error c w := by
  simp [error, mass]
  ring

private lemma whole {c : ℝ} (h : Root c) (k : ℕ) (e : Edge) :
    |error c (grow k e)| ≤ 1000 * (4 / 3 : ℝ) ^ k := by
  have eq : grow 1 = expand := by funext e; cases e <;> rfl
  have bound := error_bound h e k
  rwa [err, L, L, grow_add k 1, eq, ← mass_expand] at bound

/-- At most one of the children is cut short. -/
private lemma cut {c : ℝ} (h : Root c) (k : ℕ) (w : List Edge) (n : ℕ)
    (front : ∀ e j, |error c ((grow k e).take j)| ≤ 9000 * (4 / 3 : ℝ) ^ k) :
    |error c ((w.flatMap (grow k)).take n)| ≤
      (1000 * w.length + 9000) * (4 / 3 : ℝ) ^ k := by
  induction w generalizing n with
  | nil => simp [error, mass]; positivity
  | cons e w ih =>
    rw [List.flatMap_cons]
    by_cases hi : n ≤ (grow k e).length
    · rw [List.take_append_of_le_length hi]
      exact (front e n).trans (mul_le_mul_of_nonneg_right (by simp; positivity) (by positivity))
    rw [List.take_append, List.take_of_length_le (le_of_not_ge hi), error_join, List.length_cons]
    refine ((abs_add_le _ _).trans (add_le_add (whole h k e) (ih _))).trans ?_
    push_cast
    exact le_of_eq (by ring)

private lemma front_bound {c : ℝ} (h : Root c) (k : ℕ) (e : Edge) (n : ℕ) :
    |error c ((grow k e).take n)| ≤ 9000 * (4 / 3 : ℝ) ^ k := by
  induction k generalizing n e with
  | zero =>
    cases n with
    | zero => simp [error, mass]
    | succ n =>
      rw [grow, List.take_of_length_le (by simp)]
      have he : (dst e : ℝ) ≤ 3 := by cases e <;> norm_num [dst]
      have := h.1
      have := h.2.1
      simp [error, mass, abs_le]
      constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (dst e))]
  | succ k ih =>
    rw [grow, pow_succ]
    refine (cut h k (expand e) n ih).trans ?_
    have : ((expand e).length : ℝ) ≤ 3 := by cases e <;> norm_num [expand]
    have hp : 0 ≤ (4 / 3 : ℝ) ^ k := by positivity
    nlinarith

private lemma layers_bound {c : ℝ} (h : Root c) (k n : ℕ) :
    |error c ((layers k).take n)| ≤ 36000 * (4 / 3 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [layers, error, mass]
  | succ k ih =>
    rw [layers, List.take_append, error_join, pow_succ]
    refine ((abs_add_le _ _).trans (add_le_add ih
      (cut h k seed _ (front_bound h k)))).trans ?_
    rw [show seed.length = 3 by rfl]
    push_cast
    exact le_of_eq (by ring)

/-- The edge 31 is stationary. Give it weight zero. -/
private noncomputable def weight : Edge → ℝ
  | e31 => 0
  | e32 => 1 / 2
  | _ => 1

private lemma lower (k : ℕ) (e : Edge) :
    weight e * (3 / 2 : ℝ) ^ k ≤ ((grow k e).length : ℝ) := by
  induction k generalizing e with
  | zero => cases e <;> norm_num [weight, grow]
  | succ k ih =>
    have a := ih e31
    have b := ih e12
    have d := ih e23
    have f := ih e22
    have g := ih e13
    have i := ih e32
    have j := ih e33
    simp only [weight] at a b d f g i j
    cases e <;> simp only [weight, grow, expand, List.flatMap_cons, List.flatMap_nil,
      List.length_append, List.length_nil, Nat.cast_add, Nat.cast_zero, pow_succ] <;>
        linarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ k by positivity]

private lemma growth (k : ℕ) : (3 / 2 : ℝ) ^ k ≤ (layers (k + 1)).length := by
  have hb := lower k e12
  simp only [weight, one_mul] at hb
  refine hb.trans ?_
  apply Nat.cast_le.mpr
  simp only [layers, seed, List.flatMap_cons, List.length_append]
  omega

theorem enough (k : ℕ) : k ≤ (layers k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [layers, List.length_append]
    have : 0 < (seed.flatMap (grow k)).length := by
      simp only [seed, List.flatMap_cons, List.length_append]
      have h := lower k e12
      simp only [weight, one_mul] at h
      have : 0 < (grow k e12).length := by
        exact_mod_cast lt_of_lt_of_le (show (0 : ℝ) < (3 / 2 : ℝ) ^ k by positivity) h
      omega
    omega

private lemma stable {j k n : ℕ} (hj : n ≤ (layers j).length) (le : j ≤ k) :
    (layers k).take n = (layers j).take n := by
  induction k, le using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hn : n ≤ (layers k).length := by
      have eq := congrArg List.length ih
      simp only [List.length_take, min_eq_left hj] at eq
      omega
    rw [layers, List.take_append_of_le_length hn, ih]

/-- First n letters, with the three prescribed letters outside the edge stream. -/
def first (n : ℕ) := ([1, 2, 3] ++ (layers n).map dst).take n

/-- A082847, starting with the empty sum. -/
def total (n : ℕ) := (first n).sum

theorem total_at {k n : ℕ} (hn : 3 ≤ n) (large : n - 3 ≤ (layers k).length) :
    total n = 6 + mass ((layers k).take (n - 3)) := by
  have eq : (layers n).take (n - 3) = (layers k).take (n - 3) := by
    rw [← stable (j := n) (k := n + k) ((Nat.sub_le _ _).trans (enough n)) (by omega),
      stable large (by omega)]
  rw [total, first, List.take_append, List.take_of_length_le (by simpa),
    List.sum_append, ← List.map_take, show [1, 2, 3].length = 3 by rfl, eq]
  rfl

private lemma covering (m n : ℕ) (h : (layers (m + 1)).length < n) :
    ∃ k ≥ m, (layers (k + 1)).length < n ∧ n ≤ (layers (k + 2)).length := by
  have step (j : ℕ) (big : n ≤ (layers (j + 1)).length) (le : m ≤ j) :
      ∃ k ≥ m, (layers (k + 1)).length < n ∧ n ≤ (layers (k + 2)).length := by
    induction j, le using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      by_cases small : n ≤ (layers (j + 1)).length
      · exact ih small
      · exact ⟨j, hj, by omega, big⟩
  exact step (m + n) ((show n ≤ m + n + 1 by omega).trans (enough _)) (by omega)

private lemma estimate {c : ℝ} (hc : Root c) (k n : ℕ)
    (lo : (layers (k + 1)).length < n - 3) (hi : n - 3 ≤ (layers (k + 2)).length) :
    |(total n : ℝ) / n - c| ≤ 65000 * (8 / 9 : ℝ) ^ k := by
  let w := (layers (k + 2)).take (n - 3)
  have hn : 3 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
  have len : (w.length : ℝ) = (n : ℝ) - 3 := by
    unfold w
    rw [List.length_take, min_eq_left hi, Nat.cast_sub hn, Nat.cast_ofNat]
  have eq : (total n : ℝ) - c * n = (6 - 3 * c) + error c w := by
    rw [total_at hn hi, Nat.cast_add, Nat.cast_ofNat, error, len]
    unfold w
    ring
  have bound : |(total n : ℝ) - c * n| ≤ 65000 * (4 / 3 : ℝ) ^ k := by
    rw [eq]
    have tiny : |6 - 3 * c| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2.1]
    refine ((abs_add_le _ _).trans (add_le_add tiny (layers_bound hc (k + 2) (n - 3)))).trans ?_
    rw [pow_add]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num) (n := k)]
  have big : (3 / 2 : ℝ) ^ k ≤ n := (growth k).trans (Nat.cast_le.mpr (by omega))
  rw [div_sub' hn'.ne', mul_comm (n : ℝ) c, abs_div, abs_of_pos hn']
  refine (div_le_div₀ (by positivity) bound (by positivity) big).trans ?_
  rw [mul_div_assoc, ← div_pow]
  norm_num

theorem mean {c : ℝ} (hc : Root c) :
    Tendsto (fun n : ℕ => (total n : ℝ) / n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num : (8 : ℝ) / 9 < 1)).const_mul 65000
  rw [mul_zero] at limit
  obtain ⟨m, hm⟩ := eventually_atTop.1 (limit.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop ((layers (m + 1)).length + 4)] with n hn
  obtain ⟨k, hk, lo, hi⟩ := covering m (n - 3) (by omega)
  rw [Real.dist_eq]
  exact (estimate hc k n lo hi).trans_lt (hm k hk)

theorem answer : ∃ c, Root c ∧ Tendsto (fun n : ℕ => (total n : ℝ) / n) atTop (𝓝 c) :=
  root_exists.imp fun _ h => ⟨h, mean h⟩

/-- Read each new anchor y from the input and fill from the previous value x. -/
def fill : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, y :: w => gap x y ++ fill y w

private lemma path_step {x : ℕ} {w : List Edge} (h : follows x w = true) :
    follows x (w.flatMap expand) = true ∧
      (w.flatMap expand).map dst = fill x (w.map dst) := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons e w ih =>
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hw⟩ := h
    obtain ⟨good, eq⟩ := ih hw
    have chain : follows (src e) (expand e ++ w.flatMap expand) =
        follows (dst e) (w.flatMap expand) := by cases e <;> rfl
    rw [List.flatMap_cons, chain, List.map_append, List.map_cons, fill,
      (local_rule e).2.1, eq]
    exact ⟨good, rfl⟩

/-- Each stage extends the seed 123 by exactly the source's cyclic gap rule. -/
theorem anchors (k : ℕ) : (layers (k + 1)).map dst =
    [1, 2, 3] ++ fill 3 ((layers k).map dst) := by
  have good (j : ℕ) : follows 3 (layers j) = true := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [unfold_layers]
      exact (path_step ih).1
  rw [unfold_layers, List.map_append, (path_step (good k)).2]
  rfl

theorem length_first (n : ℕ) : (first n).length = n := by
  rw [first, List.length_take, List.length_append, List.length_map]
  exact min_eq_left (by have := enough n; omega)

theorem unique {c d : ℝ} (hc : Root c) (hd : Root d) : c = d :=
  tendsto_nhds_unique (mean hc) (mean hd)

end CyclicFill
