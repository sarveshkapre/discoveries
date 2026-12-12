import ReleasedInputs

namespace ReviewerAssignment.Released

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def panel : List Photo := selectPanel bank
def tieAssignment : Assignment := fromMoves panel.length tieMoves
def reversalAssignment : Assignment := fromMoves panel.length reversalMoves

private def binaryGrades : Option (Row Nat) → Bool
  | none => true
  | some row => row.all (fun g => g == 0 || g == 2)

theorem panel_dimensions :
    bank.length = 155 ∧ bank.all (fun p => binaryGrades p.resnetGrades && binaryGrades p.dinoGrades) = true ∧
    panel.length = 151 ∧ panel.map Photo.index = List.range 151 ∧
    stratumSize panel true = 85 ∧ stratumSize panel false = 66 ∧ panel.length * 5 = 755 := by
  decide +kernel

theorem moves_well_formed : ValidMoves panel.length tieMoves ∧ ValidMoves panel.length reversalMoves := by
  unfold ValidMoves
  decide +kernel

/-- Check every photo's five slots, every reviewer's workload in each stratum,
    and the actual slot total in each stratum. -/
def HasMargins (x : Assignment) : Prop :=
  (∀ p ∈ panel, sum5 (count x p) = 5) ∧
  (∀ j : Reviewer, workload panel x true j = 85) ∧
  (∀ j : Reviewer, workload panel x false j = 66) ∧
  stratumSlots panel x true = 425 ∧ stratumSlots panel x false = 330

theorem uniform_margins : HasMargins uniform := by unfold HasMargins; decide +kernel
theorem tie_margins : HasMargins tieAssignment := by unfold HasMargins; decide +kernel
theorem reversal_margins : HasMargins reversalAssignment := by unfold HasMargins; decide +kernel

private theorem feasible_of_margins (x : Assignment) (h : HasMargins x) : Feasible panel x := by
  refine ⟨h.1, ?_⟩
  intro agrees j
  obtain ⟨_, _, _, _, ha, hd, _⟩ := panel_dimensions
  cases agrees with
  | true =>
    rw [ha]
    exact (h.2.1 j).trans (by decide)
  | false =>
    rw [hd]
    exact (h.2.2.1 j).trans (by decide)

theorem uniform_result :
    Feasible panel uniform ∧ moved panel uniform = 0 ∧ score panel uniform = -31 :=
  ⟨feasible_of_margins _ uniform_margins, by decide +kernel⟩

theorem tie_attainment :
    Feasible panel tieAssignment ∧ moved panel tieAssignment = 27 ∧ score panel tieAssignment = 0 :=
  ⟨feasible_of_margins _ tie_margins, by decide +kernel⟩

theorem reversal_attainment :
    Feasible panel reversalAssignment ∧ moved panel reversalAssignment = 28 ∧
    score panel reversalAssignment = 1 :=
  ⟨feasible_of_margins _ reversal_margins, by decide +kernel⟩

/-- A row has price 1 exactly when it contains a loss and no win. -/
def rowPrice (p : Photo) : Int :=
  if p.contrast.any (· < 0) && !(p.contrast.any (· > 0)) then 1 else 0

def zeroReviewerPrice : ReviewerPrice := fun _ _ => 0

theorem certificate_admissible : DualFeasible panel 1 1 rowPrice zeroReviewerPrice := by
  unfold DualFeasible
  decide +kernel

theorem certificate_terms :
    rowTerm panel rowPrice = 120 ∧ reviewerTerm panel zeroReviewerPrice = 0 ∧
    correction panel rowPrice zeroReviewerPrice 1 = -93 := by decide +kernel

/-- The concrete dual has zero reviewer prices, so the row totals alone suffice. -/
theorem lower_bound (x : Assignment) (hrows : ∀ p ∈ panel, sum5 (count x p) = 5) :
    27 + score panel x ≤ moved panel x := by
  have hw : PricedWorkloads panel x zeroReviewerPrice := by
    intro g j
    simp [zeroReviewerPrice]
  have h := weak_duality_of_priced_workloads panel x 1 1 (score panel x) rowPrice zeroReviewerPrice
    hrows hw certificate_admissible (by decide) (Int.le_refl _)
  obtain ⟨hr, hv, hc⟩ := certificate_terms
  rw [hr, hv, hc] at h
  omega

/-- Even reaching or exceeding zero costs 27 slots. The released witness hits zero exactly. -/
theorem exact_tie :
    (Feasible panel tieAssignment ∧ moved panel tieAssignment = 27 ∧ score panel tieAssignment = 0) ∧
    (∀ x : Assignment, Feasible panel x → 0 ≤ score panel x → 27 ≤ moved panel x) := by
  refine ⟨tie_attainment, ?_⟩
  intro x hx hs
  have h := lower_bound x hx.perPhoto
  omega

/-- A strict win has integer score at least one. The released witness attains one. -/
theorem exact_reversal :
    (Feasible panel reversalAssignment ∧ moved panel reversalAssignment = 28 ∧
      score panel reversalAssignment = 1) ∧
    (∀ x : Assignment, Feasible panel x → 0 < score panel x → 28 ≤ moved panel x) := by
  refine ⟨reversal_attainment, ?_⟩
  intro x hx hs
  have h := lower_bound x hx.perPhoto
  omega

-- Photos 2 and 5 have zero contrast and lie in opposite strata. Exchange one
-- slot between reviewers 0 and 1 in opposite directions on these two photos.
private def swapped : Assignment := fromMoves panel.length (tieMoves ++
  [⟨2, 0, 1⟩, ⟨2, 1, -1⟩, ⟨5, 0, -1⟩, ⟨5, 1, 1⟩])

theorem global_balance_counterexample :
    ∃ x : Assignment, ((∀ p ∈ panel, sum5 (count x p) = 5) ∧
      (∀ j : Reviewer, workload panel x true j + workload panel x false j = 151) ∧
      score panel x = 0) ∧ ¬ Feasible panel x := by
  refine ⟨swapped, by decide +kernel, ?_⟩
  intro hx
  have observed : workload panel swapped true 0 = 86 := by decide +kernel
  have required := hx.perReviewer true 0
  have ha : stratumSize panel true = 85 := by decide +kernel
  omega

#check exact_tie
#check exact_reversal
#print axioms weak_duality_of_priced_workloads
#print axioms weak_duality
#print axioms panel_dimensions
#print axioms moves_well_formed
#print axioms uniform_result
#print axioms tie_margins
#print axioms reversal_margins
#print axioms tie_attainment
#print axioms reversal_attainment
#print axioms certificate_admissible
#print axioms certificate_terms
#print axioms lower_bound
#print axioms exact_tie
#print axioms exact_reversal
#print axioms global_balance_counterexample

end ReviewerAssignment.Released
