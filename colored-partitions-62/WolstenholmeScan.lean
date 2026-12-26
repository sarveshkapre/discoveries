module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace WolstenholmeScan

structure State where
  constant : ℕ
  linear : ℕ
  quadratic : ℕ
  cubic : ℕ
  deriving DecidableEq

def step (modulus a : ℕ) (s : State) : State where
  constant := (a*s.constant) % modulus
  linear := (s.constant+a*s.linear) % modulus
  quadratic := (s.linear+a*s.quadratic) % modulus
  cubic := (s.quadratic+a*s.cubic) % modulus

def runFrom (modulus : ℕ) (start : ℕ) : ℕ → State → State
  | 0, s => s
  | length+1, s => runFrom modulus (start+1) length (step modulus start s)

theorem run_add (modulus start a b : ℕ) (s : State) :
    runFrom modulus start (a+b) s =
      runFrom modulus (start+a) b (runFrom modulus start a s) := by
  induction a generalizing start s with
  | zero => simp [runFrom]
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega, runFrom, runFrom, ih]
    rw [show start+1+a = start+(a+1) by omega]

def value {n : ℕ} (s : State) (z : ZMod n) : ZMod n :=
  (s.constant : ZMod n) + (s.linear : ZMod n)*z +
    (s.quadratic : ZMod n)*z^2 + (s.cubic : ZMod n)*z^3

theorem value_step {n : ℕ} (a : ℕ) (s : State) (z : ZMod n) (hz : z^4 = 0) :
    value (step n a s) z = (a + z) * value s z := by
  simp only [value, step, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  linear_combination -(s.cubic : ZMod n) * hz

theorem run_value {n : ℕ} (start length : ℕ) (s : State) (z : ZMod n) (hz : z^4 = 0) :
    value (runFrom n start length s) z =
      (∏ i ∈ Finset.range length, (((start+i : ℕ) : ZMod n) + z)) * value s z := by
  induction length generalizing start s with
  | zero => simp [runFrom]
  | succ length ih =>
    rw [runFrom, ih, value_step _ _ _ hz, Finset.prod_range_succ']
    simp only [Nat.add_zero]
    simp_rw [show ∀ i : ℕ, start + 1 + i = start + (i + 1) by intro; omega]
    ring

end WolstenholmeScan
