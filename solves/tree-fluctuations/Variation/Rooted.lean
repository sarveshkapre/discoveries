import Variation.Remainder

/-!
# The root-preserving optimum

A witness starts with two roots or matches one branch on each side
and recurses on the two remaining roots. This is the usual unordered
rooted subtree recursion. No cost or reward is assigned to the birth
order of siblings.
-/

noncomputable section
namespace Variation
open Variation.Tree

/-- Match k vertices, including both original roots. -/
inductive Match : Tree → Tree → ℕ → Prop
  | root (t u) : Match t u 1
  | join {t u x y a b i j} : Cut t x a → Cut u y b →
      Match x y i → Match a b j → Match t u (i+j)

namespace Match
variable {t u x a : Tree} {k : ℕ}

theorem left (h : Match t u k) : k ≤ t.order := by
  induction h with
  | root t u => exact t.pos
  | join p _ _ _ hi hj => exact p.split ▸ Nat.add_le_add hi hj

theorem symm (h : Match t u k) : Match u t k := by
  induction h with
  | root => exact root _ _
  | join p q _ _ hi hj => exact join q p hi hj

theorem right (h : Match t u k) : k ≤ u.order := h.symm.left

theorem keep (h : Match a u k) (p : Cut t x a) : Match t u k := by
  induction h generalizing t with
  | root => exact root _ _
  | join q r h₁ _ _ ih =>
    obtain ⟨c,v,w⟩ := p.exchange q
    exact join v r h₁ (ih w)

end Match

open scoped Classical
def optimum (t u : Tree) : ℕ := Nat.findGreatest (Match t u) t.order

theorem optimal (t u : Tree) : Match t u (optimum t u) :=
  Nat.findGreatest_spec t.pos (.root t u)

theorem Match.le {t u : Tree} {k : ℕ} (h : Match t u k) : k ≤ optimum t u :=
  Nat.le_findGreatest h.left h

/-- The optimum as a real-valued statistic. -/
def R (t u : Tree) : ℝ := optimum t u

theorem R_symm (t u : Tree) : R t u = R u t := by
  exact congrArg Nat.cast (le_antisymm (optimal t u).symm.le (optimal u t).symm.le)

theorem R_one (t u : Tree) : 1 ≤ R t u := by
  unfold R
  exact_mod_cast (Match.root t u).le

theorem R_nonneg (t u : Tree) : 0 ≤ R t u := le_trans zero_le_one (R_one _ _)

theorem R_left (t u : Tree) : R t u ≤ t.order :=
  Nat.cast_le.mpr (optimal t u).left

theorem R_right (t u : Tree) : R t u ≤ u.order :=
  Nat.cast_le.mpr (optimal t u).right

/-- Joining a matched child pair and a matched remainder is feasible. -/
theorem R_join {t u x y a b : Tree} (p : Cut t x a) (q : Cut u y b) :
    R x y + R a b ≤ R t u := by
  simp only [R, ← Nat.cast_add, Nat.cast_le]
  exact (Match.join p q (optimal _ _) (optimal _ _)).le

theorem R_more {t u x y a b : Tree} (p : Cut t x a) (q : Cut u y b) :
    R a b ≤ R t u :=
  (le_add_of_nonneg_left (R_nonneg _ _)).trans (R_join p q)

theorem R_add_left {t x a : Tree} (p : Cut t x a) (u : Tree) : R a u ≤ R t u :=
  Nat.cast_le.mpr ((optimal _ _).keep p).le

/-- The average over ordered pairs of independent uniform attachment histories. -/
def r (n m : ℕ) : ℝ := pair n m R

theorem r_symm (n m : ℕ) : r n m = r m n := by
  rw [r,pair.swap]
  exact pair.cong fun _ _ _ _ => R_symm _ _

theorem r_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : 1 ≤ r n m :=
  (pair.const hn hm 1).symm.le.trans (pair.mono fun _ _ _ _ => R_one _ _)

theorem r_nonneg (n m : ℕ) : 0 ≤ r n m := pair.nonneg fun _ _ _ _ => R_nonneg _ _

end Variation
