import Applications
import EvenList
import QuetPrecision

/-!
# Public theorem statements and their axiom dependencies
The first section concerns elections, the second concerns tilings,
and the remaining sections concern Quet's recurrence and its exact evaluation.
-/

/- Balanced elections -/

#check LastEven.feasible_iff
#print axioms LastEven.feasible_iff

#check LastEven.same_minimum
#print axioms LastEven.same_minimum

#check LastEven.envelope
#print axioms LastEven.envelope

#check LastEven.equality_iff
#print axioms LastEven.equality_iff

#check LastEven.upper
#print axioms LastEven.upper

#check LastEven.cost_limit
#print axioms LastEven.cost_limit

#check LastEven.maximum
#print axioms LastEven.maximum

#check LastEven.value_342
#print axioms LastEven.value_342

#check LastEven.value_343
#print axioms LastEven.value_343

#check LastEven.odd_optimum
#print axioms LastEven.odd_optimum

#check LastEven.all_product_minimum
#print axioms LastEven.all_product_minimum

#check LastEven.step_cost
#print axioms LastEven.step_cost

#check LastEven.price
#print axioms LastEven.price

#check LastEven.search_window
#print axioms LastEven.search_window

#check LastEven.count_near
#print axioms LastEven.count_near

#check LastEven.large_surplus
#print axioms LastEven.large_surplus

#check LastEven.sixth_root
#print axioms LastEven.sixth_root

#check LastEven.Search.straddle
#print axioms LastEven.Search.straddle

#check LastEven.Search.votes_eq
#print axioms LastEven.Search.votes_eq

#check LastEven.Search.votes_optimal
#print axioms LastEven.Search.votes_optimal

#check LastEven.Search.cutoff_votes
#print axioms LastEven.Search.cutoff_votes

#check LastEven.Search.initial
#print axioms LastEven.Search.initial

#check LastEven.Fixed.necessary
#print axioms LastEven.Fixed.necessary

#check LastEven.Fixed.minimum
#print axioms LastEven.Fixed.minimum

#check LastEven.Fixed.best_exists
#print axioms LastEven.Fixed.best_exists

#check LastEven.Fixed.computed
#print axioms LastEven.Fixed.computed

#check LastEven.Fixed.hasEven_iff
#print axioms LastEven.Fixed.hasEven_iff

#check LastEven.Fixed.classification
#print axioms LastEven.Fixed.classification

#check LastEven.Fixed.count_even
#print axioms LastEven.Fixed.count_even

/- Square lists -/

#check SquareLists.unrestricted
#print axioms SquareLists.unrestricted

#check SquareLists.sharp
#print axioms SquareLists.sharp

#check SquareLists.triangle_edge
#print axioms SquareLists.triangle_edge

#check SquareLists.edge_jump
#print axioms SquareLists.edge_jump

#check SquareLists.parity_profile
#print axioms SquareLists.parity_profile

#check SquareLists.five_test
#print axioms SquareLists.five_test

#check SquareLists.ContinuousPacking.criterion
#print axioms SquareLists.ContinuousPacking.criterion

#check SquareLists.broad_row
#print axioms SquareLists.broad_row

#check SquareLists.broad_profile
#print axioms SquareLists.broad_profile

#check SquareLists.second_jump
#print axioms SquareLists.second_jump

#check SquareLists.early_profile
#print axioms SquareLists.early_profile

#check SquareLists.Grid.count_full
#print axioms SquareLists.Grid.count_full

#check SquareLists.Grid.tiling_stability
#print axioms SquareLists.Grid.tiling_stability

#check SquareLists.Grid.tiling_sharp
#print axioms SquareLists.Grid.tiling_sharp

#check SquareLists.Grid.tiling_jump
#print axioms SquareLists.Grid.tiling_jump

/- The expansion and its remainder -/

#check Quet.satisfies_rule
#print axioms Quet.satisfies_rule

#check Quet.FollowsRule.unique
#print axioms Quet.FollowsRule.unique

#check Quet.Block.transfer_identity
#print axioms Quet.Block.transfer_identity

#check Quet.expansion_of_rule
#print axioms Quet.expansion_of_rule

#check Quet.linear_drift
#print axioms Quet.linear_drift

#check Quet.series_of_rule
#print axioms Quet.series_of_rule

#check Quet.sharp_upper
#print axioms Quet.sharp_upper

#check Quet.sharp_lower
#print axioms Quet.sharp_lower

#check Quet.fine_of_rule
#print axioms Quet.fine_of_rule

#check Quet.extremes
#print axioms Quet.extremes

#check Quet.prefix_of_rule
#print axioms Quet.prefix_of_rule

#check Quet.complete
#print axioms Quet.complete

#check Quet.rate_of_rule
#print axioms Quet.rate_of_rule

#check Quet.table_correct
#print axioms Quet.table_correct

#check Quet.prefix_expansion
#print axioms Quet.prefix_expansion

/- Exact random access -/

#check Quet.Fast.jump_correct
#print axioms Quet.Fast.jump_correct

#check Quet.Fast.step_tower
#print axioms Quet.Fast.step_tower

#check Quet.Fast.jump_weight
#print axioms Quet.Fast.jump_weight

#check Quet.Fast.jump_polynomial
#print axioms Quet.Fast.jump_polynomial

#check Quet.Fast.extrapolate_eq
#print axioms Quet.Fast.extrapolate_eq

#check Quet.Fast.fastJump_eq
#print axioms Quet.Fast.fastJump_eq

#check Quet.Fast.descend_eq
#print axioms Quet.Fast.descend_eq

#check Quet.Fast.seek_eq
#print axioms Quet.Fast.seek_eq

#check Quet.Fast.value_eq
#print axioms Quet.Fast.value_eq

#check Quet.Fast.value_of_rule
#print axioms Quet.Fast.value_of_rule

#check Quet.Fast.worked_example
#print axioms Quet.Fast.worked_example

#check Quet.Fast.first_term
#print axioms Quet.Fast.first_term

#check Quet.Fast.depth_independent
#print axioms Quet.Fast.depth_independent

/- The finite cutoff and a sharp boundary example -/

#check Quet.Cut.amplitude_pos
#print axioms Quet.Cut.amplitude_pos

#check Quet.Cut.D_limit
#print axioms Quet.Cut.D_limit

#check Quet.Cut.uniform_tail
#print axioms Quet.Cut.uniform_tail

#check Quet.Cut.uniform_limit
#print axioms Quet.Cut.uniform_limit

#check Quet.Cut.criterion
#print axioms Quet.Cut.criterion

#check Quet.Cut.transition
#print axioms Quet.Cut.transition

#check Quet.Cut.budget_le_iff
#print axioms Quet.Cut.budget_le_iff

#check Quet.Cut.edge_budget
#print axioms Quet.Cut.edge_budget

#check Quet.Cut.edge_X
#print axioms Quet.Cut.edge_X

#check Quet.Cut.edge_limit
#print axioms Quet.Cut.edge_limit

#check Quet.Cut.budget_error
#print axioms Quet.Cut.budget_error

#check Quet.Cut.budget_size
#print axioms Quet.Cut.budget_size

#check Quet.Cut.finite_expansion
#print axioms Quet.Cut.finite_expansion

#check Quet.Cut.finite_rate
#print axioms Quet.Cut.finite_rate

#check Quet.Cut.five_terms
#print axioms Quet.Cut.five_terms

/- Removing one or two powers and the infinite product -/

#check Quet.Cut.locate
#print axioms Quet.Cut.locate

#check Quet.Cut.tune
#print axioms Quet.Cut.tune

#check Quet.Cut.one_fewer
#print axioms Quet.Cut.one_fewer

#check Quet.Cut.two_fewer
#print axioms Quet.Cut.two_fewer

#check Quet.Cut.product_limit
#print axioms Quet.Cut.product_limit

#check Quet.Cut.amplitude_product
#print axioms Quet.Cut.amplitude_product

#check Quet.Cut.residual_table
#print axioms Quet.Cut.residual_table

#check Quet.Cut.trichotomy
#print axioms Quet.Cut.trichotomy
