import Corollaries

/-! Concrete use sites for both a prime base and a nontrivial extension. -/
open WeakPrivacy.Square

example :
    let K := GaloisField 3 1
    let _ : Fintype K := Fintype.ofFinite _
    IsGreatest (attainable K) (2/5) := by
  have h := exact_optimum 3 1 (by decide) (by decide)
  norm_num at h ⊢
  exact h

example :
    let K := GaloisField 3 2
    let _ : Fintype K := Fintype.ofFinite _
    IsGreatest (attainable K) (32/41) := by
  have h := exact_optimum 3 2 (by decide) (by decide)
  norm_num at h ⊢
  exact h

#print axioms WeakPrivacy.Square.variance_le_product
#print axioms WeakPrivacy.Square.sharp_reciprocal
#print axioms WeakPrivacy.Square.construction_bounds
#print axioms WeakPrivacy.Square.planar_square_sum
#print axioms WeakPrivacy.Square.excess_moments
#print axioms WeakPrivacy.Square.optimal_profile
#print axioms WeakPrivacy.Square.prob_eq
#print axioms WeakPrivacy.Square.private_iff
#print axioms WeakPrivacy.Square.table_energy
#print axioms WeakPrivacy.Square.table_limit
#print axioms WeakPrivacy.Square.eventually_visible
#print axioms WeakPrivacy.Square.limit_cap
#print axioms WeakPrivacy.Square.rigidity
#print axioms WeakPrivacy.Square.converse
#print axioms WeakPrivacy.Square.rank_formula
#print axioms WeakPrivacy.Square.strict_bounds
#print axioms WeakPrivacy.Square.sufficient
#print axioms WeakPrivacy.Square.plane_planar
#print axioms WeakPrivacy.Square.plane_quad
#print axioms WeakPrivacy.Square.plane_exists
#print axioms WeakPrivacy.Square.upper
#print axioms WeakPrivacy.Square.prime_power
#print axioms WeakPrivacy.Square.mass_perm
#print axioms WeakPrivacy.Square.normalized
#print axioms WeakPrivacy.Square.reconstruct
#print axioms WeakPrivacy.Square.event_prob
#print axioms WeakPrivacy.Square.secure_iff
#print axioms WeakPrivacy.Square.exact_optimum
#print axioms WeakPrivacy.Square.fixed_dealer
#print axioms WeakPrivacy.Square.Eigen.scale
#print axioms WeakPrivacy.Square.forced_eigen
#print axioms WeakPrivacy.Square.all_scalars
#print axioms WeakPrivacy.Square.orientation
#print axioms WeakPrivacy.Square.classify
#print axioms WeakPrivacy.Square.forced_split
#print axioms WeakPrivacy.Square.finite_improvement
