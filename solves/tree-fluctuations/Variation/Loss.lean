import Variation.Twice

/-!
# Missing a target in every branch

The events below are written as indicators. In `avoids z t u`,
we try the whole of the second tree against each child tree of
the first. No independence between these attempts is asserted.
-/

noncomputable section
namespace Variation
open Variation.Tree
open scoped Classical

def lost (z : ℝ) (t u : Tree) : ℝ := if R t u ≤ z then 1 else 0

def loss (z : ℝ) (n m : ℕ) := pair n m (lost z)

def avoids (z : ℝ) (t u : Tree) : ℝ :=
  if ∀ x a, Cut t x a → R x u ≤ z then 1 else 0

def dry (z : ℝ) (n m : ℕ) := pair n m (avoids z)

variable {z : ℝ} {t x a y b u : Tree} {n m s : ℕ}

theorem lost_bounds (z : ℝ) (t u : Tree) : 0 ≤ lost z t u ∧ lost z t u ≤ 1 := by
  unfold lost
  split <;> norm_num

theorem avoids_bounds (z : ℝ) (t u : Tree) : 0 ≤ avoids z t u ∧ avoids z t u ≤ 1 := by
  unfold avoids
  split <;> norm_num

theorem loss_nonneg (z : ℝ) (n m : ℕ) : 0 ≤ loss z n m :=
  pair.nonneg fun _ _ _ _ => (lost_bounds _ _ _).1

theorem dry_nonneg (z : ℝ) (n m : ℕ) : 0 ≤ dry z n m :=
  pair.nonneg fun _ _ _ _ => (avoids_bounds _ _ _).1

theorem dry_le (z : ℝ) (hn : 0 < n) (hm : 0 < m) : dry z n m ≤ 1 :=
  (pair.mono fun _ _ _ _ => (avoids_bounds _ _ _).2).trans (pair.const hn hm 1).le

theorem loss_eq (z : ℝ) (hn : 0 < n) (hm : 0 < m) : loss z n m = 1-success z n m := by
  rw [loss, success, ← pair.const hn hm 1, ← pair.sub]
  refine pair.cong fun t u _ _ => ?_
  by_cases h : z < R t u
  · simp [won,lost,h,not_le.mpr h]
  simp [won,lost,h,le_of_not_gt h]

theorem loss_le (z : ℝ) (hn : 0 < n) (hm : 0 < m) : loss z n m ≤ 1 := by
  rw [loss_eq z hn hm]
  exact sub_le_self _ (success_nonneg _ _ _)

theorem loss_mono (hs : 0 < s) (p : s ≤ n) (q : s ≤ m) (z : ℝ) :
    loss z n m ≤ loss z s s := by
  rw [loss_eq z (hs.trans_le p) (hs.trans_le q),loss_eq z hs hs]
  exact sub_le_sub_left (success_mono hs p q z) _

theorem avoids_small (h : Cut t x a) (z : ℝ) (u : Tree) :
    avoids z t u ≤ avoids z a u := by
  unfold avoids
  split
  · next p =>
      rw [if_pos (show ∀ y b, Cut a y b → R y u ≤ z from fun y b q => by
        obtain ⟨v,k,_⟩ := h.exchange q
        exact p _ _ k)]
  split <;> norm_num

theorem avoids_large (h : Cut t x a) (z : ℝ) (u : Tree) :
    avoids z t u ≤ lost z x u := by
  unfold avoids
  split
  · next p => simp [lost,p _ _ h]
  exact (lost_bounds _ _ _).1

theorem lost_small (h : Cut t x a) (z : ℝ) (u : Tree) :
    lost z t u ≤ lost z a u := by
  unfold lost
  split
  · next p => rw [if_pos (le_trans (R_add_left h _) p)]
  split <;> norm_num

/-- A large branch cannot be used against any partner if the whole pair fails. -/
theorem lost_large (h : Cut t x a) (z : ℝ) (u : Tree) :
    lost z t u ≤ avoids z u x := by
  unfold lost
  split
  · next p =>
      unfold avoids
      rw [if_pos (show ∀ y b, Cut u y b → R y x ≤ z from fun y b q => by
        rw [R_symm]
        exact (le_add_of_nonneg_right (R_nonneg a b)).trans ((R_join h q).trans p))]
  exact (avoids_bounds _ _ _).1

theorem lost_two (h : Cut t x a) (k : Cut u y b) (z : ℝ) :
    lost z t u ≤ lost z x y * lost z a b := by
  unfold lost
  split
  · next p =>
      have c := (R_join h k).trans p
      simp [show R x y ≤ z by linarith [R_nonneg a b],
        show R a b ≤ z by linarith [R_nonneg x y]]
  split_ifs <;> norm_num

end Variation
