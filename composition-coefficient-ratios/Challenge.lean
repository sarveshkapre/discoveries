module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

namespace CompositionRatios

open Filter PowerSeries
open scoped Topology

/-- Real power series. -/
abbrev Series := PowerSeries ℝ

/-- Substitution by a polynomial with terms of degrees two and three. -/
def steps (p q : ℝ) : ℝ⟦X⟧ :=
  monomial 2 p + monomial 3 q

/-- The normalized composition equation determines a unique real power series. -/
theorem existsUnique_original_series (α β : ℝ) :
    ∃! A : Series, constantCoeff A = 1 ∧ (1-X)*A = A.subst (steps α β) := by
  sorry

/-- With positive weights and a root r in (0,1) of the normalized equation, consecutive coefficient ratios converge to the reciprocal of r. -/
theorem ratio_limit {A : Series} {r α β : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α*r+β*r^2=1)
    (h0 : constantCoeff A = 1) (hA : (1-X)*A=A.subst (steps α β)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 r⁻¹) := by
  sorry

/-- The limit for OEIS A251572 is the golden ratio. -/
theorem ratio_a251572 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop
      (𝓝 ((Real.sqrt 5+1)/2)) := by
  sorry

/-- The limit for OEIS A251581 is two. -/
theorem ratio_a251581 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 1 2)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 2) := by
  sorry

/-- The limit for OEIS A251582 is one plus the square root of two. -/
theorem ratio_a251582 {A : Series} (h0 : constantCoeff A = 1)
    (hA : (1-X)*A=A.subst (steps 2 1)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 (Real.sqrt 2+1)) := by
  sorry

end CompositionRatios
