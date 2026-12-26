module

public import GraphBridge
public import Reduction
public import SlicedCertificates.Case0_0
public import SlicedCertificates.Case0_1
public import SlicedCertificates.Case0_2
public import SlicedCertificates.Case0_3
public import SlicedCertificates.Case0_4
public import SlicedCertificates.Case0_5
public import SlicedCertificates.Case0_6
public import SlicedCertificates.Case0_7
public import SlicedCertificates.Case0_8
public import SlicedCertificates.Case0_9
public import SlicedCertificates.Case0_10
public import SlicedCertificates.Case0_11
public import SlicedCertificates.Case0_12
public import SlicedCertificates.Case0_13
public import SlicedCertificates.Case0_14
public import SlicedCertificates.Case0_15
public import SlicedCertificates.Case0_16
public import SlicedCertificates.Case0_17
public import SlicedCertificates.Case0_18
public import SlicedCertificates.Case0_19
public import SlicedCertificates.Case0_20
public import SlicedCertificates.Case0_21
public import SlicedCertificates.Case0_22
public import SlicedCertificates.Case0_23
public import SlicedCertificates.Case0_24
public import SlicedCertificates.Case0_25
public import SlicedCertificates.Case0_26
public import SlicedCertificates.Case0_27
public import SlicedCertificates.Case0_28
public import SlicedCertificates.Case1_0
public import SlicedCertificates.Case1_1
public import SlicedCertificates.Case1_2
public import SlicedCertificates.Case1_3
public import SlicedCertificates.Case1_4
public import SlicedCertificates.Case1_5
public import SlicedCertificates.Case1_6
public import SlicedCertificates.Case1_7
public import SlicedCertificates.Case1_8
public import SlicedCertificates.Case1_9
public import SlicedCertificates.Case1_10
public import SlicedCertificates.Case1_11
public import SlicedCertificates.Case1_12

@[expose] public section

namespace RainbowTen

open Certified

private theorem cycle_cases (x : Edge → Value) :
    ∀ spec ∈ thirdCycleRepresentatives,
      ¬ ResidualCounterexample (Triple.normalized false spec) x := by
  simp only [thirdCycleRepresentatives, List.forall_mem_cons, List.not_mem_nil,
    false_implies, forall_const, and_true]
  exact ⟨case0_0 x, case0_1 x, case0_2 x, case0_3 x,
    case0_4 x, case0_5 x, case0_6 x, case0_7 x,
    case0_8 x, case0_9 x, case0_10 x, case0_11 x,
    case0_12 x, case0_13 x, case0_14 x, case0_15 x,
    case0_16 x, case0_17 x, case0_18 x, case0_19 x,
    case0_20 x, case0_21 x, case0_22 x, case0_23 x,
    case0_24 x, case0_25 x, case0_26 x, case0_27 x,
    case0_28 x⟩

private theorem split_cases (x : Edge → Value) :
    ∀ spec ∈ thirdSplitRepresentatives,
      ¬ ResidualCounterexample (Triple.normalized true spec) x := by
  simp only [thirdSplitRepresentatives, List.forall_mem_cons, List.not_mem_nil,
    false_implies, forall_const, and_true]
  exact ⟨case1_0 x, case1_1 x, case1_2 x, case1_3 x,
    case1_4 x, case1_5 x, case1_6 x, case1_7 x,
    case1_8 x, case1_9 x, case1_10 x, case1_11 x,
    case1_12 x⟩

theorem spanning_eight_has_rainbow (c : Coloring) (h : Spanning c) :
    HasRainbowPerfect c := by
  classical
  by_contra hf
  obtain ⟨family, spec, hspec, x, hx⟩ := normalized_counterexample c h hf
  cases family
  · exact cycle_cases x spec hspec hx
  · exact split_cases x spec hspec hx

/-- TheoremDB P2894, for arbitrary ten-vertex simple graphs and colorings
whose eight color classes are all spanning. -/
theorem rainbow_perfect_matching_of_eight_spanning_colors
    {V : Type*} [Fintype V] (size : Fintype.card V = 10)
    (G : SimpleGraph V) (c : G.edgeSet → Fin 8) (h : SpanningColors G c) :
    RainbowPerfect G c :=
  arbitrary_ten_vertex_graphs_of_model spanning_eight_has_rainbow size G c h

#print axioms rainbow_perfect_matching_of_eight_spanning_colors

end RainbowTen
