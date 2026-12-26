module

public import Mathlib

@[expose] public section

namespace KurkovA290615

open scoped BigOperators

section Algebra

variable {R : Type*} [CommRing R]

def common (geo : ℕ → R) (r : ℕ) : R :=
  ∏ i ∈ Finset.range r, geo (i+1)^2

def tailCommon (geo : ℕ → R) (r : ℕ) : R :=
  ∏ i ∈ Finset.range r, geo (i+2)^2

theorem common_succ (geo : ℕ → R) (r : ℕ) :
    common geo (r+1) = geo 1^2 * tailCommon geo r := by
  unfold common tailCommon
  rw [Finset.prod_range_succ']
  simp [mul_comm, Nat.add_assoc]

def evenBinary (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  (r.factorial : R) * x^(2*r) * common geo r * geo (r+1)

def evenEndpoint (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r) * common geo r * geo (r+1)

def oddBinary (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r+1) * tailCommon geo r * geo 1 * geo (r+2)

def oddEndpoint (x : R) (geo : ℕ → R) (r : ℕ) : R :=
  ((r+1).factorial : R) * x^(2*r+1) * common geo (r+1)

theorem geometric_difference (x : R) (geo : ℕ → R)
    (hgeo : ∀ h : ℕ, (1-(h:R)*x)*geo h = 1) (r : ℕ) :
    geo (r+2) - geo 1 = (((r+1:ℕ):R) * x) * geo (r+2) * geo 1 := by
  have h0 := hgeo 1
  have h1 := hgeo (r+2)
  calc
    _ = geo (r+2) * ((1-(1:ℕ)*x)*geo 1) -
        ((1-((r+2:ℕ):R)*x)*geo (r+2))*geo 1 := by
      rw [h0,h1]
      ring
    _ = _ := by push_cast; ring

theorem adjacent_cancellation (x : R) (geo : ℕ → R)
    (hgeo : ∀ h : ℕ, (1-(h:R)*x)*geo h = 1) (r : ℕ) :
    oddBinary x geo r + evenBinary x geo (r+1) =
      oddEndpoint x geo r + evenEndpoint x geo (r+1) := by
  have hd := geometric_difference x geo hgeo r
  have herr := congrArg (fun a => ((r+1).factorial : R) * x^(2*r+1)
      * tailCommon geo r * geo 1 * a) hd
  unfold oddBinary evenBinary oddEndpoint evenEndpoint
  rw [common_succ, show 2*(r+1)=2*r+1+1 by omega, pow_succ,
      show r+1+1=r+2 by omega, Nat.factorial_succ r.succ]
  push_cast at herr ⊢
  linear_combination herr

theorem zero_even (x : R) (geo : ℕ → R) :
    evenBinary x geo 0 = evenEndpoint x geo 0 := by
  simp [evenBinary,evenEndpoint]

theorem finite_total_cancellation (x : R) (geo : ℕ → R)
    (hgeo : ∀ h : ℕ, (1-(h:R)*x)*geo h = 1) (n : ℕ) :
    evenBinary x geo 0 +
       (∑ r ∈ Finset.range n, (oddBinary x geo r + evenBinary x geo (r+1))) =
      evenEndpoint x geo 0 +
       (∑ r ∈ Finset.range n, (oddEndpoint x geo r + evenEndpoint x geo (r+1))) := by
  rw [zero_even]
  congr 1
  exact Finset.sum_congr rfl fun r _ => adjacent_cancellation x geo hgeo r

end Algebra

def geoSeries (h : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (h : ℚ)^n

theorem geoSeries_geometric (h : ℕ) :
    (1-(h:PowerSeries ℚ)*PowerSeries.X)*geoSeries h = 1 := by
  rw [show (h:PowerSeries ℚ) = PowerSeries.C (h:ℚ) by simp, sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp [geoSeries]
  | succ d =>
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [geoSeries, pow_succ, mul_comm]

theorem formal_series_equality (n : ℕ) :
    evenBinary PowerSeries.X geoSeries 0 +
       (∑ r ∈ Finset.range n, (oddBinary PowerSeries.X geoSeries r +
          evenBinary PowerSeries.X geoSeries (r+1))) =
    evenEndpoint PowerSeries.X geoSeries 0 +
       (∑ r ∈ Finset.range n, (oddEndpoint PowerSeries.X geoSeries r +
          evenEndpoint PowerSeries.X geoSeries (r+1))) :=
  finite_total_cancellation PowerSeries.X geoSeries geoSeries_geometric n

end KurkovA290615

#print axioms KurkovA290615.formal_series_equality
