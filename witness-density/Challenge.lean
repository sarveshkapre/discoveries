module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace Strip
open Finset
open scoped Classical

def Walk (u : ℕ → ℤ) (n : ℕ) := ∀ i < n, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1
def Up (u : ℕ → ℤ) (i : ℕ) := u (i+1) = u i + 1
def Witness (u : ℕ → ℤ) (s t : ℕ) :=
  s < t ∧ u t = u s + 1 ∧ ∑ i ∈ Ico s t, (u i - u s) = -1
def Hit (u : ℕ → ℤ) (t : ℕ) := Up u t ∧ ∃ s, Witness u s t

def U (u : ℕ → ℤ) (n : ℕ) := ((range n).filter (Up u)).card
def W (u : ℕ → ℤ) (n : ℕ) := ((range n).filter (Hit u)).card
def E (u : ℕ → ℤ) (n : ℕ) := ((range n).filter fun i => Up u i ∧ ¬Hit u i).card
def D (u : ℕ → ℤ) (n : ℕ) := ((range n).filter fun i => u (i+1)=u i-1).card
def InBand (u : ℕ → ℤ) (n : ℕ) (b : ℤ) (H : ℕ) :=
  ∀ i ≤ n, b ≤ u i ∧ u i ≤ b+H


def Rates (closed : Bool) (minLength : ℕ → ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (b : ℤ) (u : ℕ → ℤ),
    Walk u n → InBand u n b (k+3) → minLength k < n →
    (closed = true → u 0=u n) → (U u n:ℝ) ≤ C * r^k * E u n}

variable {u : ℕ → ℤ} {n : ℕ}

/-- Every walk of width at most k + 3 leaves at least a fifth times (3/5)^k of its rises unwitnessed when it has any rises. -/
theorem strip_upper (h : Walk u n) {b : ℤ} {k : ℕ} (band : InBand u n b (k+3)) :
    (U u n:ℝ) ≤ 5*(5/3:ℝ)^k * E u n := by
  sorry

/-- Arbitrarily long closed walks attain the reciprocal comparison with a factor (m + 1)/m for any positive m. -/
theorem Build.realize (k m t : ℕ) :
    ∃ (n : ℕ) (u : ℕ → ℤ), t<n ∧ Walk u n ∧ InBand u n (- (k:ℤ)-1) (k+3) ∧
      u 0=0 ∧ u n=0 ∧ m*5^k*E u n ≤ (m+1)*3^k*U u n := by
  sorry

/-- The least admissible growth base is 5/3, even if the walk must close or exceed an arbitrary length threshold. -/
theorem sharp (closed : Bool) (t : ℕ → ℕ) : IsLeast (Rates closed t) (5/3:ℝ) := by
  sorry

end Strip
