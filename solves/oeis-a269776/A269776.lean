import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal column recurrence for Hardin's repeated letters (A269776)

The word is unrestricted until two consecutive entries agree. Later, the
letters on equal pairs must form a chain for the given relation. Only its
constant outdegree matters if every letter is related to itself.

The fixed-length proofs for A269777–79 in Left to Solve also start by
counting continuations. Here we collapse all allowed differences into one
state and dispense with the group structure until the specialization.
-/

noncomputable section

namespace RepeatChain

open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Retain one symbol per adjacent equal pair, including overlapping pairs. -/
def repeats (p : α) : List α → List α
  | [] => []
  | x :: xs => if x = p then p :: repeats x xs else repeats x xs

def good (R : α → α → Prop) : List α → Prop
  | [] => True
  | p :: xs => (repeats p xs).IsChain R

def count (R : α → α → Prop) (n : ℕ) : ℕ :=
  #{w : Fin n → α | good R (List.ofFn w)}

variable (R : α → α → Prop)

/-- A suffix is tested with current symbol p and previous repeat r, if any. -/
def ways (r : Option α) (p : α) (n : ℕ) : ℚ :=
  ∑ w : Fin n → α, if (r.toList ++ repeats p (List.ofFn w)).IsChain R then 1 else 0

private theorem first (n : ℕ) :
    (count R (n + 1) : ℚ) = ∑ p, ways R none p n := by
  simp only [count, ways, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, Fin.consEquiv, good, -sum_boole]
  rfl

def allowed (r : Option α) (x : α) : Prop := ∀ y ∈ r, R y x

/-- Count all choices as if the current repeat were ignored, then correct just
the summand for the current letter. The old summand is on the left. -/
private theorem step (r : Option α) (p : α) (n : ℕ) :
    ways R r p (n + 1) + ways R r p n =
      (∑ x, ways R r x n) + if allowed R r p then ways R (some p) p n else 0 := by
  have split : ways R r p (n + 1) =
      ∑ x, (ways R r x n + if x = p then
        (if allowed R r p then ways R (some p) p n else 0) - ways R r p n else 0) := by
    unfold ways
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    by_cases h : x = p
    · subst x
      rw [if_pos rfl, add_sub_cancel]
      cases r with
      | none =>
        simp [allowed, Fin.consEquiv, List.ofFn_succ, -sum_boole, repeats]
        rfl
      | some y =>
        by_cases hy : R y p <;>
          simp [allowed, Fin.consEquiv, List.ofFn_succ, -sum_boole, repeats,
            List.isChain_cons_cons, hy]
        rfl
    · simp [List.ofFn_succ, Fin.consEquiv, repeats, h]
  rw [split, sum_add_distrib, Fintype.sum_ite_eq']
  ring

/-- Completion counts from the three possible states. -/
structure Values where
  fresh : ℚ
  free : ℚ
  blocked : ℚ

def vals (k d : ℚ) : ℕ → Values
  | 0 => ⟨1, 1, 1⟩
  | n + 1 =>
    let v := vals k d n
    let s := d * v.free + (k + 1 - d) * v.blocked
    ⟨k * v.fresh + v.free, s, s - v.blocked⟩

variable {k d : ℕ}

/-- `d` allowed repeat successors at every vertex, including the vertex itself. -/
structure Regular (k d : ℕ) : Prop where
  size : Fintype.card α = k + 1
  loop : ∀ x, R x x
  degree : ∀ x, #{y | R x y} = d

private theorem compress (h : Regular R k d) (n : ℕ) (r : Option α) (p : α) :
    ways R r p n = match r with
      | none => (vals k d n).fresh
      | some y => if R y p then (vals k d n).free else (vals k d n).blocked := by
  induction n generalizing r p with
  | zero => cases r <;> simp [ways, vals, repeats]
  | succ n ih =>
    have eq := step R r p n
    simp_rw [ih] at eq
    cases r with
    | none =>
      simp [allowed, h.size, h.loop, vals] at eq ⊢
      linear_combination eq
    | some y =>
      have hb : (#{x | ¬R y x} : ℚ) = (k : ℚ) + 1 - d := by
        have e := card_filter_add_card_filter_not (s := univ) (R y)
        rw [h.degree, card_univ, h.size] at e
        exact eq_sub_of_add_eq (by rw [add_comm]; exact_mod_cast e)
      simp [allowed, h.loop, sum_ite, h.degree, hb, vals] at eq ⊢
      split_ifs at * <;> linear_combination eq

theorem count_eq (h : Regular R k d) (n : ℕ) :
    (count R (n + 1) : ℚ) = (k + 1 : ℚ) * (vals k d n).fresh := by
  rw [first]
  simp [compress R h, h.size]

/-- The same cubic works for every reflexive relation of constant outdegree. -/
theorem recurrence (h : Regular R k d) (n : ℕ) :
    (count R (n + 4) : ℚ) =
      2 * k * count R (n + 3) - ((k : ℚ)^2 - d) * count R (n + 2)
      - k * (d : ℚ) * count R (n + 1) := by
  simp only [count_eq R h, vals]
  ring

/-- Consecutive Hankel determinant, starting at the first nonempty word. -/
def hankel (n : ℕ) : ℚ :=
  let a := fun i => (count R (n + i) : ℚ)
  a 1 * a 3 * a 5 + 2 * a 2 * a 3 * a 4 - a 3 ^ 3 - a 2 ^ 2 * a 5 - a 1 * a 4 ^ 2

theorem hankel_formula (h : Regular R k d) (n : ℕ) :
    hankel R n = -((k : ℚ) + 1)^3 * ((k : ℚ) + 1 - d)^2 * (-(k : ℚ) * d)^n := by
  induction n with
  | zero =>
    simp only [hankel, count_eq R h, vals]
    ring
  | succ n ih =>
    calc
      hankel R (n + 1) = hankel R n * (-(k : ℚ) * d) := by
        unfold hankel
        dsimp only
        rw [recurrence R h (n + 2), recurrence R h (n + 1), recurrence R h n]
        ring
      _ = _ := by rw [ih, pow_succ _ n, mul_assoc]

theorem minimal (h : Regular R k d) (hd : 0 < d) (hdk : d ≤ k)
    (u v : ℚ) (N : ℕ) :
    ¬ ∀ n ≥ N, (count R (n + 3) : ℚ) = u * count R (n + 2) + v * count R (n + 1) := by
  intro e
  have vanish : hankel R N = 0 := by
    unfold hankel
    dsimp only
    rw [e (N + 2) (by omega), e (N + 1) (by omega), e N le_rfl]
    ring
  have hk : 0 < (k : ℚ) := by exact_mod_cast hd.trans_le hdk
  have hb : 0 < (k : ℚ) + 1 - d := sub_pos.mpr (by exact_mod_cast Nat.lt_succ_of_le hdk)
  rw [hankel_formula R h] at vanish
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  refine absurd vanish (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact neg_ne_zero.mpr (pow_ne_zero _ (by positivity))
  · exact pow_ne_zero _ hb.ne'
  · exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hk.ne') hd'.ne')

/-- Any nonzero forbidden cyclic step gives the same parameters. -/
theorem shift_regular (t : Fin (k + 1)) (ht : t ≠ 0) :
    Regular (fun x y => y ≠ x + t) k k where
  size := Fintype.card_fin _
  loop x h := ht (add_left_cancel (show x + t = x + 0 by rw [← h, add_zero]))
  degree x := by
    trans (univ.erase (x + t)).card
    · apply congrArg Finset.card
      ext
      simp
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega

def hardin (k : ℕ) (x y : Fin (k + 1)) : Prop := y ≠ x + 1

theorem hardin_regular (hk : 0 < k) : Regular (hardin k) k k := by
  obtain _ | k := k
  · omega
  exact shift_regular 1 (Fin.ne_of_val_ne (by simp))

/-- A269776 with one-based lengths and column index. -/
theorem column (hk : 0 < k) (n : ℕ) :
    (count (hardin k) (n + 4) : ℚ) =
      2 * k * count (hardin k) (n + 3)
      - k * ((k : ℚ) - 1) * count (hardin k) (n + 2)
      - (k : ℚ)^2 * count (hardin k) (n + 1) := by
  rw [recurrence _ (hardin_regular hk)]
  ring

theorem column_minimal (hk : 0 < k) (u v : ℚ) (N : ℕ) :
    ¬ ∀ n ≥ N, (count (hardin k) (n + 3) : ℚ) =
      u * count (hardin k) (n + 2) + v * count (hardin k) (n + 1) :=
  minimal _ (hardin_regular hk) hk le_rfl u v N

end RepeatChain
