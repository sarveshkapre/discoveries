module

public import Mathlib

@[expose] public section

namespace KurkovA290615

/-- Kurkov's recursion using the explicit odd decomposition of n>0.
Thus `2^s` is exactly the largest power of two dividing the argument n. -/
def Recurrence (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ b 1 = 1 ∧ ∀ s u : ℕ,
    let n := 2^s*(2*u+1)
    b (2*n+1) = b (n-2^s) ∧ b (2*n) = b n + b (2*n-2^s)

/-- A unique sequence satisfies the binary recurrence. Its values on the alternating strings are cubes of factorials. -/
theorem cube_with_unique_sequence :
    (∃! b : ℕ → ℕ, Recurrence b) ∧
      ∀ (b : ℕ → ℕ), Recurrence b → ∀ n : ℕ,
        b ((4^n-1)/3) = ((n+1)/2).factorial^3 := by
  sorry

open scoped BigOperators

section Algebra

variable {R : Type*} [CommRing R]

def common (geo : ℕ → R) (r : ℕ) : R :=
  ∏ i ∈ Finset.range r, geo (i+1)^2

def tailCommon (geo : ℕ → R) (r : ℕ) : R :=
  ∏ i ∈ Finset.range r, geo (i+2)^2

def evenBinary (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  (r.factorial : R) * x^(2*r) * common geo r * geo (r+1)

def evenEndpoint (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r) * common geo r * geo (r+1)

def oddBinary (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r+1) * tailCommon geo r * geo 1 * geo (r+2)

def oddEndpoint (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r+1) * common geo (r+1)

/-- The discrepancy in an odd block cancels with the discrepancy in the next even block. -/
theorem adjacent_cancellation (x : R) (geo : ℕ → R)
    (hgeo : ∀ h : ℕ, (1-(h:R)*x)*geo h = 1) (r : ℕ) :
    oddBinary x geo r + evenBinary x geo (r+1) =
      oddEndpoint x geo r + evenEndpoint x geo (r+1) := by
  sorry

/-- All finite sums of the paired blocks agree. -/
theorem finite_total_cancellation (x : R) (geo : ℕ → R)
    (hgeo : ∀ h : ℕ, (1-(h:R)*x)*geo h = 1) (n : ℕ) :
    evenBinary x geo 0 +
       (∑ r ∈ Finset.range n, (oddBinary x geo r + evenBinary x geo (r+1))) =
      evenEndpoint x geo 0 +
       (∑ r ∈ Finset.range n, (oddEndpoint x geo r + evenEndpoint x geo (r+1))) := by
  sorry

end Algebra

def geoSeries (h : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (h : ℚ)^n

/-- The paired finite sums agree as rational formal power series. -/
theorem formal_series_equality (n : ℕ) :
    evenBinary PowerSeries.X geoSeries 0 +
       (∑ r ∈ Finset.range n, (oddBinary PowerSeries.X geoSeries r +
          evenBinary PowerSeries.X geoSeries (r+1))) =
    evenEndpoint PowerSeries.X geoSeries 0 +
       (∑ r ∈ Finset.range n, (oddEndpoint PowerSeries.X geoSeries r +
          evenEndpoint PowerSeries.X geoSeries (r+1))) := by
  sorry

end KurkovA290615
