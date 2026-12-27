import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The ordinary chronological rule in Thanh, Definition 1.1.
Indices start at zero here. A rule of width h + 1 has h initial
coefficients c 0, ..., c (h-1) and a separate last coefficient u.
-/
open Finset
namespace SignedGreedy

structure Rule where
  h : ℕ
  c : ℕ → ℤ
  u : ℤ
  width : 0 < h
  last : u ≠ 0

def Rule.total (r : Rule) := (∑ j ∈ range r.h, r.c j) + r.u

/-- The block starts at i. Its last entry is the proposed x. -/
def Rule.mark (r : Rule) (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :=
  (∑ j ∈ range r.h, r.c j * a (i+j)) + r.u * x

def Rule.old (r : Rule) (a : ℕ → ℤ) (i : ℕ) := r.mark a i (a (i+r.h))

/-- For a prefix ending at index n, test R1, R2 and R3. -/
def Rule.Allowed (r : Rule) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) : Prop :=
  (∀ i, i + r.h ≤ n → r.old a i ≠ x) ∧
  (r.h ≤ n+1 → r.mark a (n+1-r.h) x ≠ x ∧
    ∀ j, j ≤ n → r.mark a (n+1-r.h) x ≠ a j)

/-- An infinite run. There is no survival assumption beyond the existence of a. -/
structure Greedy (r : Rule) (a : ℕ → ℤ) : Prop where
  start : a 0 = 1
  mono : StrictMono a
  ok : ∀ n, r.Allowed a n (a (n+1))
  least : ∀ n x, a n < x → r.Allowed a n x → a (n+1) ≤ x

def gap (a : ℕ → ℤ) (n : ℕ) := a (n+1) - a n

def PeriodicGaps (a : ℕ → ℤ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → gap a (n+p) = gap a n

variable {r : Rule} {a : ℕ → ℤ}

theorem Greedy.step (g : Greedy r a) (n : ℕ) : a n < a (n+1) :=
  g.mono (Nat.lt_succ_self n)

theorem Greedy.rise (g : Greedy r a) {i j : ℕ} (h : i ≤ j) :
    a i + (j : ℤ) - i ≤ a j := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih => have := g.step j; omega

theorem Greedy.lower (g : Greedy r a) (n : ℕ) : (n : ℤ) + 1 ≤ a n := by
  have := g.rise (Nat.zero_le n)
  have := g.start
  omega

theorem upper_span {n : ℕ} {G : ℤ} (hg : ∀ i, i < n → gap a i ≤ G)
    (i k : ℕ) (hk : i+k ≤ n) : a (i+k) - a i ≤ (k : ℤ)*G := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hg (i+k) (by omega)
    unfold gap at h
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    specialize ih (by omega)
    omega

/-- Equal states at two steps are sufficient for periodic output. -/
theorem periodic_of_finite {β : Type} [Finite β] (state : ℕ → β)
    (next : ∀ i j, state i = state j →
      gap a i = gap a j ∧ state (i+1) = state (j+1)) : PeriodicGaps a := by
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  suffices ∀ u v : ℕ, u < v → state u = state v → PeriodicGaps a by
    rcases lt_or_gt_of_ne ne with h|h
    · exact this i j h eq
    · exact this j i h eq.symm
  intro u v lt initial
  refine ⟨u, v-u, by omega, ?_⟩
  have repeatState : ∀ n, u ≤ n → state (n+(v-u)) = state n := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => rw [show u+(v-u) = v by omega]; exact initial.symm
    | succ n _ ih =>
      rw [show n+1+(v-u) = n+(v-u)+1 by omega]
      exact (next _ _ ih).2
  exact fun n h => (next _ _ (repeatState n h)).1

end SignedGreedy
