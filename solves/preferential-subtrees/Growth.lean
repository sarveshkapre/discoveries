import Growth.DegreeRate
import Growth.Uniform

/-!
# Growth and moments of common subtrees

* `PA.Degree.independent_moment_gap` uses the finite slot model with
  no additional hypothesis about its distribution.
* `PA.Growth.rate` uses the continuous-time representation. Its three
  input types state the structural laws still needed to apply it.
* `PA.BirthRate.canonical_root` and `PA.BirthRate.finite_exchange` are
  about the explicit scalar reference equation and the clock integrals.
  `PA.Frontier.beats_rank` requires the endpoint accounting of that rule.

See ExamplesGrowth for callers, including a concrete seed and a
deterministic comparison at a noninteger order.
-/
