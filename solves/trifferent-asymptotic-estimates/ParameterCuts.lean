import Std

/-!
Kernel-checked arithmetic for the parameter refinement in PARAMETER_REFINEMENT.md.

Scope: rational identities and the combinatorial port-count inequalities used
to exclude cells. This file DOES NOT formalize the entropy estimate, random
construction, dyadic verifier, or the resulting asymptotic code theorem.
-/

namespace TrifferentRefinement

def alpha : Rat := 106 / 135
def delta : Rat := 5671 / 15120
def e : Rat := 299 / 810
def newBase : Rat := 1162583 / 1000000
def oldBase : Rat := 1162579 / 1000000

theorem period_ports (k : Nat) :
    2 * (609 * k) + 3 * (1484 * k) = 5670 * k := by omega

theorem period_constraints (k : Nat) :
    14 * (405 * k) = 5670 * k := by omega

theorem period_variables (k : Nat) :
    609 * k + 1484 * k = 2093 * k := by omega

theorem period_ternary_length (k : Nat) :
    4 * (2093 * k) = 8372 * k := by omega

theorem degree_three_port_fraction : (3 * 1484 : Rat) / 5670 = alpha := by decide +kernel
theorem degree_two_port_fraction : (2 * 609 : Rat) / 5670 = 1 - alpha := by decide +kernel
theorem variables_per_port : (2093 : Rat) / 5670 = e := by decide +kernel
theorem average_degree_identity : e = (3 - alpha) / 6 := by decide +kernel
theorem ternary_length_per_port : (8372 : Rat) / 5670 = 4 * e := by decide +kernel
theorem relative_distance_identity : 3 * delta / 4 = (5671 : Rat) / 20160 := by decide +kernel
theorem improved_base : oldBase < newBase := by decide +kernel
theorem improved_distance : (9 : Rat) / 32 < 3 * delta / 4 := by decide +kernel
theorem valid_parameters : 0 < alpha ∧ alpha < 1 ∧ 0 < delta ∧ delta < 1 ∧ 1 < newBase := by decide +kernel

-- Every chosen variable has degree two or three.
theorem ports_at_least_twice (u2 u3 : Nat) :
    2 * (u2 + u3) ≤ 2 * u2 + 3 * u3 := by omega

theorem ports_at_most_thrice (u2 u3 : Nat) :
    2 * u2 + 3 * u3 ≤ 3 * (u2 + u3) := by omega

theorem ports_lower_using_degree_two_budget (u2 u3 m2 : Nat) (h : u2 ≤ m2) :
    3 * (u2 + u3) ≤ (2 * u2 + 3 * u3) + m2 := by omega

theorem ports_upper_using_degree_three_budget (u2 u3 m3 : Nat) (h : u3 ≤ m3) :
    2 * u2 + 3 * u3 ≤ 2 * (u2 + u3) + m3 := by omega

-- For a pair at distance at least s, these are the two lower port cuts.
theorem pair_lower_cuts (u2 u3 m2 s : Nat)
    (h2 : u2 ≤ m2) (hs : s ≤ u2 + u3) :
    2 * s ≤ 2 * u2 + 3 * u3 ∧
    3 * s ≤ 2 * u2 + 3 * u3 + m2 := by omega

-- For a close pair at distance at most s, these are the upper port cuts.
theorem pair_upper_cuts (u2 u3 m3 s : Nat)
    (h3 : u3 ≤ m3) (hs : u2 + u3 ≤ s) :
    2 * u2 + 3 * u3 ≤ 3 * s ∧
    2 * u2 + 3 * u3 ≤ 2 * s + m3 := by omega

-- A non-all-equal state contributes two to the total of the three distances.
theorem non_all_equal_variables (b1 b2 b3 s : Nat)
    (h12 : s ≤ b1 + b2) (h13 : s ≤ b1 + b3) (h23 : s ≤ b2 + b3) :
    3 * s ≤ 2 * (b1 + b2 + b3) := by omega

theorem non_all_equal_port_cut (u2 u3 m2 s : Nat)
    (h2 : u2 ≤ m2) (hs : 3 * s ≤ 2 * (u2 + u3)) :
    9 * s ≤ 2 * (2 * u2 + 3 * u3) + 2 * m2 := by omega

-- Combining two pair-distance constraints yields the final asymmetric cut.
theorem two_distance_cut (a b c d m s : Nat)
    (hm : a + b + c + d = m) (h1 : s ≤ b + c) (h2 : s ≤ b + d) :
    a + 2 * s ≤ m + b := by omega

theorem asymmetric_port_cut (a2 a3 b2 b3 m s : Nat)
    (h : (a2 + a3) + 2 * s ≤ m + (b2 + b3)) :
    2 * (2 * a2 + 3 * a3) + 12 * s ≤
      6 * m + 3 * (2 * b2 + 3 * b3) := by omega

-- The same affine port inequalities over integers allow rational thresholds
-- after clearing a common denominator. No rounding assumption is needed.
theorem scaled_pair_lower_cuts (u2 u3 m2 s : Int)
    (_h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hm : u2 ≤ m2) (hs : s ≤ u2 + u3) :
    2 * s ≤ 2 * u2 + 3 * u3 ∧
    3 * s ≤ 2 * u2 + 3 * u3 + m2 := by omega

theorem scaled_non_all_equal_port_cut (u2 u3 m2 s : Int)
    (hm : u2 ≤ m2) (hs : 3 * s ≤ 2 * (u2 + u3)) :
    9 * s ≤ 2 * (2 * u2 + 3 * u3) + 2 * m2 := by omega

theorem scaled_asymmetric_port_cut (a2 a3 b2 b3 m s : Int)
    (ha2 : 0 ≤ a2) (hb3 : 0 ≤ b3)
    (h : (a2 + a3) + 2 * s ≤ m + (b2 + b3)) :
    2 * (2 * a2 + 3 * a3) + 12 * s ≤
      6 * m + 3 * (2 * b2 + 3 * b3) := by omega

end TrifferentRefinement

#print axioms TrifferentRefinement.period_ports
#print axioms TrifferentRefinement.period_constraints
#print axioms TrifferentRefinement.period_variables
#print axioms TrifferentRefinement.period_ternary_length
#print axioms TrifferentRefinement.degree_three_port_fraction
#print axioms TrifferentRefinement.degree_two_port_fraction
#print axioms TrifferentRefinement.variables_per_port
#print axioms TrifferentRefinement.average_degree_identity
#print axioms TrifferentRefinement.ternary_length_per_port
#print axioms TrifferentRefinement.relative_distance_identity
#print axioms TrifferentRefinement.improved_base
#print axioms TrifferentRefinement.improved_distance
#print axioms TrifferentRefinement.valid_parameters
#print axioms TrifferentRefinement.ports_at_least_twice
#print axioms TrifferentRefinement.ports_at_most_thrice
#print axioms TrifferentRefinement.ports_lower_using_degree_two_budget
#print axioms TrifferentRefinement.ports_upper_using_degree_three_budget
#print axioms TrifferentRefinement.pair_lower_cuts
#print axioms TrifferentRefinement.pair_upper_cuts
#print axioms TrifferentRefinement.non_all_equal_variables
#print axioms TrifferentRefinement.non_all_equal_port_cut
#print axioms TrifferentRefinement.two_distance_cut
#print axioms TrifferentRefinement.asymmetric_port_cut
#print axioms TrifferentRefinement.scaled_pair_lower_cuts
#print axioms TrifferentRefinement.scaled_non_all_equal_port_cut
#print axioms TrifferentRefinement.scaled_asymmetric_port_cut
