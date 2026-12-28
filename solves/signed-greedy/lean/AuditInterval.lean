import DensityInterval
open Filter SignedGreedy SignedGreedy.Six

#print density
#check density_interval
#check density_subsequence
#print axioms density_interval
#print axioms density_subsequence

variable {a : ℕ → ℤ}
example (g : Greedy rule a) : MapClusterPt (3/8:ℝ) atTop (density a) :=
  (density_interval g _).mpr (by constructor <;> norm_num)

example (g : Greedy rule a) : MapClusterPt (15/32:ℝ) atTop (density a) :=
  (density_interval g _).mpr (by constructor <;> norm_num)

example (g : Greedy rule a) : MapClusterPt (7/16:ℝ) atTop (density a) :=
  (density_interval g _).mpr (by constructor <;> norm_num)

-- The rate in the six-position interior does not occur as a limiting density.
example (g : Greedy rule a) : ¬ MapClusterPt (1/2:ℝ) atTop (density a) := by
  rw [density_interval g]
  norm_num [Set.mem_Icc]
