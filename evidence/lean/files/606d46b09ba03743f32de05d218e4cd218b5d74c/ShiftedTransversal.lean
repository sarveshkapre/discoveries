import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! Algebra of the one-query PIR construction. The equivalence sends a
uniform seed to a uniform transmitted query, for every target. -/

namespace ShiftedTransversal

variable {Row Col Value : Type*} [AddCommGroup Row] [DecidableEq Col]

def query (target : Row) (column : Col) (seed : Col → Row) (i : Col) : Row :=
  if i = column then seed i else seed i + (target - seed column)

def seedOfQuery (target : Row) (column : Col) (sent : Col → Row) (i : Col) : Row :=
  if i = column then sent i else sent i - (target - sent column)

def queryEquiv (target : Row) (column : Col) : (Col → Row) ≃ (Col → Row) where
  toFun := query target column
  invFun := seedOfQuery target column
  left_inv seed := by
    funext i
    by_cases h : i = column
    · simp [query, seedOfQuery, h]
    · simp [query, seedOfQuery, h]
  right_inv sent := by
    funext i
    by_cases h : i = column
    · simp [query, seedOfQuery, h]
    · simp [query, seedOfQuery, h]

variable [Fintype Col] [AddCommGroup Value]

def shiftedSum (db : Col → Row → Value) (seed : Col → Row) (shift : Row) : Value :=
  ∑ i, db i (seed i + shift)

def reply (db : Col → Row → Value) (sent : Col → Row) : Value :=
  ∑ i, db i (sent i)

theorem correct (db : Col → Row → Value) (seed : Col → Row) (target : Row) (column : Col) :
    shiftedSum db seed (target - seed column) - reply db (query target column seed) +
      db column (seed column) = db column target := by
  classical
  let shift := target - seed column
  have single : (∑ i, (db i (seed i + shift) - db i (query target column seed i))) =
      db column target - db column (seed column) := by
    rw [Finset.sum_eq_single column]
    · have row : seed column + shift = target := by
        dsimp [shift]
        abel
      simp [query, row]
    · intro i _ different
      simp [query, different, shift]
    · simp
  rw [Finset.sum_sub_distrib] at single
  change shiftedSum db seed shift - reply db (query target column seed) +
    db column (seed column) = _
  change shiftedSum db seed shift - reply db (query target column seed) = _ at single
  rw [single, sub_add_cancel]

end ShiftedTransversal
