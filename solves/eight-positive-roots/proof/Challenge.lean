module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic

namespace SparseRootBound

/-- If each factor has at most three terms and `1 + f*g` is nonzero,
it has at most eight distinct positive roots, in every degree. -/
public theorem eight_positive_roots (f g : Polynomial ℝ)
    (hf : f.support.card ≤ 3) (hg : g.support.card ≤ 3) (hn : 1 + f * g ≠ 0) :
    (((1 + f * g).roots.toFinset).filter (fun x => 0 < x)).card ≤ 8 := by
  sorry

end SparseRootBound
