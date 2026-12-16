import RupDefinitions

namespace PigeonholeSixteen
open PEqualNP.ProofComplexity PEqualNP.Search

abbrev VV := Fin 5 × Fin 4

def c0 : Clause VV := {((1, 0), true), ((1, 2), true), ((2, 2), true), ((4, 3), false)}
def c1 : Clause VV := {((1, 0), true), ((4, 0), true), ((3, 2), false)}
def c2 : Clause VV := {((2, 0), true), ((2, 2), true), ((3, 0), true), ((4, 1), false)}
def c3 : Clause VV := {((2, 0), true), ((3, 0), true), ((4, 0), true), ((1, 2), false)}
def c4 : Clause VV := {((1, 0), true), ((1, 2), true), ((2, 0), true), ((3, 1), false)}
def c5 : Clause VV := {((0, 0), false)}
def c6 : Clause VV := {((2, 2), true), ((4, 2), true), ((1, 0), false)}
def c7 : Clause VV := {((1, 2), true), ((3, 2), true), ((4, 0), false)}
def c8 : Clause VV := {((0, 2), false)}
def c9 : Clause VV := {((1, 3), true), ((3, 2), false)}
def c10 : Clause VV := {((2, 1), false)}
def c11 : Clause VV := {((4, 1), false)}
def c12 : Clause VV := {((2, 3), false)}
def c13 : Clause VV := {((2, 2), false)}
def c14 : Clause VV := {((3, 3), false)}
def c15 : Clause VV := ∅

abbrev prev0 : List (Clause VV) := []
abbrev G0 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev0}
abbrev A0 : Set (Literal VV) := negLit '' (↑c0 : Set (Literal VV))
theorem rup0 : IsRUP G0 c0 := by
  show ∃ D ∈ G0, ∀ l ∈ D, UPForces G0 A0 (negLit l)
  have p5_f : UPForces G0 A0 ((1, 0), false) :=
    UPForces.hyp ⟨((1, 0), true), by decide, rfl⟩
  have p7_f : UPForces G0 A0 ((1, 2), false) :=
    UPForces.hyp ⟨((1, 2), true), by decide, rfl⟩
  have p11_f : UPForces G0 A0 ((2, 2), false) :=
    UPForces.hyp ⟨((2, 2), true), by decide, rfl⟩
  have p20_t : UPForces G0 A0 ((4, 3), true) :=
    UPForces.hyp ⟨((4, 3), false), by decide, rfl⟩
  have p4_f : UPForces G0 A0 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p8_f : UPForces G0 A0 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p12_f : UPForces G0 A0 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p16_f : UPForces G0 A0 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p6_t : UPForces G0 A0 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact (hne rfl).elim
    · exact p7_f
    · exact p8_f
  have p2_f : UPForces G0 A0 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6_t
  have p10_f : UPForces G0 A0 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p14_f : UPForces G0 A0 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p18_f : UPForces G0 A0 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p9_t : UPForces G0 A0 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10_f
    · exact p11_f
    · exact p12_f
  have p1_f : UPForces G0 A0 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9_t
  have p13_f : UPForces G0 A0 ((3, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p17_f : UPForces G0 A0 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p3_t : UPForces G0 A0 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact (hne rfl).elim
    · exact p4_f
  have p15_t : UPForces G0 A0 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact p14_f
    · exact (hne rfl).elim
    · exact p16_f
  refine ⟨({((0, 2), false), ((3, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p3_t
  · exact p15_t

abbrev prev1 : List (Clause VV) := [c0]
abbrev G1 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev1}
abbrev A1 : Set (Literal VV) := negLit '' (↑c1 : Set (Literal VV))
theorem rup1 : IsRUP G1 c1 := by
  show ∃ D ∈ G1, ∀ l ∈ D, UPForces G1 A1 (negLit l)
  have p5_f : UPForces G1 A1 ((1, 0), false) :=
    UPForces.hyp ⟨((1, 0), true), by decide, rfl⟩
  have p17_f : UPForces G1 A1 ((4, 0), false) :=
    UPForces.hyp ⟨((4, 0), true), by decide, rfl⟩
  have p15_t : UPForces G1 A1 ((3, 2), true) :=
    UPForces.hyp ⟨((3, 2), false), by decide, rfl⟩
  have p3_f : UPForces G1 A1 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p7_f : UPForces G1 A1 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p11_f : UPForces G1 A1 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p19_f : UPForces G1 A1 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15_t
    · exact (hne rfl).elim
  have p20_f : UPForces G1 A1 ((4, 3), false) := by
    refine UPForces.unit (D := c0) (Or.inr (by change c0 ∈ prev1; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c0, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p7_f
    · exact p11_f
    · exact (hne rfl).elim
  have p18_t : UPForces G1 A1 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact (hne rfl).elim
    · exact p19_f
    · exact p20_f
  have p2_f : UPForces G1 A1 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p6_f : UPForces G1 A1 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p10_f : UPForces G1 A1 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p14_f : UPForces G1 A1 ((3, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p8_t : UPForces G1 A1 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact p7_f
    · exact (hne rfl).elim
  have p4_f : UPForces G1 A1 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p8_t
  have p12_f : UPForces G1 A1 ((2, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p16_f : UPForces G1 A1 ((3, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p1_t : UPForces G1 A1 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p2_f
    · exact p3_f
    · exact p4_f
  have p9_t : UPForces G1 A1 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10_f
    · exact p11_f
    · exact p12_f
  refine ⟨({((0, 0), false), ((2, 0), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 2, 0, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1_t
  · exact p9_t

abbrev prev2 : List (Clause VV) := [c1, c0]
abbrev G2 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev2}
abbrev A2 : Set (Literal VV) := negLit '' (↑c2 : Set (Literal VV))
theorem rup2 : IsRUP G2 c2 := by
  show ∃ D ∈ G2, ∀ l ∈ D, UPForces G2 A2 (negLit l)
  have p9_f : UPForces G2 A2 ((2, 0), false) :=
    UPForces.hyp ⟨((2, 0), true), by decide, rfl⟩
  have p11_f : UPForces G2 A2 ((2, 2), false) :=
    UPForces.hyp ⟨((2, 2), true), by decide, rfl⟩
  have p13_f : UPForces G2 A2 ((3, 0), false) :=
    UPForces.hyp ⟨((3, 0), true), by decide, rfl⟩
  have p18_t : UPForces G2 A2 ((4, 1), true) :=
    UPForces.hyp ⟨((4, 1), false), by decide, rfl⟩
  have p2_f : UPForces G2 A2 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p6_f : UPForces G2 A2 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p10_f : UPForces G2 A2 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p14_f : UPForces G2 A2 ((3, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p12_t : UPForces G2 A2 ((2, 3), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p10_f
    · exact p11_f
    · exact (hne rfl).elim
  have p4_f : UPForces G2 A2 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12_t
  have p8_f : UPForces G2 A2 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12_t
  have p16_f : UPForces G2 A2 ((3, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12_t
    · exact (hne rfl).elim
  have p20_f : UPForces G2 A2 ((4, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12_t
    · exact (hne rfl).elim
  have p15_t : UPForces G2 A2 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact p14_f
    · exact (hne rfl).elim
    · exact p16_f
  have p3_f : UPForces G2 A2 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p7_f : UPForces G2 A2 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p19_f : UPForces G2 A2 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15_t
    · exact (hne rfl).elim
  have p1_t : UPForces G2 A2 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p2_f
    · exact p3_f
    · exact p4_f
  have p5_t : UPForces G2 A2 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p6_f
    · exact p7_f
    · exact p8_f
  refine ⟨({((0, 0), false), ((1, 0), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 1, 0, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1_t
  · exact p5_t

abbrev prev3 : List (Clause VV) := [c2, c1, c0]
abbrev G3 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev3}
abbrev A3 : Set (Literal VV) := negLit '' (↑c3 : Set (Literal VV))
theorem rup3 : IsRUP G3 c3 := by
  show ∃ D ∈ G3, ∀ l ∈ D, UPForces G3 A3 (negLit l)
  have p9_f : UPForces G3 A3 ((2, 0), false) :=
    UPForces.hyp ⟨((2, 0), true), by decide, rfl⟩
  have p13_f : UPForces G3 A3 ((3, 0), false) :=
    UPForces.hyp ⟨((3, 0), true), by decide, rfl⟩
  have p17_f : UPForces G3 A3 ((4, 0), false) :=
    UPForces.hyp ⟨((4, 0), true), by decide, rfl⟩
  have p7_t : UPForces G3 A3 ((1, 2), true) :=
    UPForces.hyp ⟨((1, 2), false), by decide, rfl⟩
  have p3_f : UPForces G3 A3 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p7_t
  have p11_f : UPForces G3 A3 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7_t
    · exact (hne rfl).elim
  have p15_f : UPForces G3 A3 ((3, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7_t
    · exact (hne rfl).elim
  have p19_f : UPForces G3 A3 ((4, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7_t
    · exact (hne rfl).elim
  have p18_f : UPForces G3 A3 ((4, 1), false) := by
    refine UPForces.unit (D := c2) (Or.inr (by change c2 ∈ prev3; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c2, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p11_f
    · exact p13_f
    · exact (hne rfl).elim
  have p20_t : UPForces G3 A3 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact p19_f
    · exact (hne rfl).elim
  have p4_f : UPForces G3 A3 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p8_f : UPForces G3 A3 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p12_f : UPForces G3 A3 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p16_f : UPForces G3 A3 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p10_t : UPForces G3 A3 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact (hne rfl).elim
    · exact p11_f
    · exact p12_f
  have p14_t : UPForces G3 A3 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact (hne rfl).elim
    · exact p15_f
    · exact p16_f
  have p2_f : UPForces G3 A3 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  have p6_f : UPForces G3 A3 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  refine ⟨({((2, 1), false), ((3, 1), false)} : Clause VV), (Or.inl (Or.inr ⟨2, 3, 1, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p10_t
  · exact p14_t

abbrev prev4 : List (Clause VV) := [c3, c2, c1, c0]
abbrev G4 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev4}
abbrev A4 : Set (Literal VV) := negLit '' (↑c4 : Set (Literal VV))
theorem rup4 : IsRUP G4 c4 := by
  show ∃ D ∈ G4, ∀ l ∈ D, UPForces G4 A4 (negLit l)
  have p5_f : UPForces G4 A4 ((1, 0), false) :=
    UPForces.hyp ⟨((1, 0), true), by decide, rfl⟩
  have p7_f : UPForces G4 A4 ((1, 2), false) :=
    UPForces.hyp ⟨((1, 2), true), by decide, rfl⟩
  have p9_f : UPForces G4 A4 ((2, 0), false) :=
    UPForces.hyp ⟨((2, 0), true), by decide, rfl⟩
  have p14_t : UPForces G4 A4 ((3, 1), true) :=
    UPForces.hyp ⟨((3, 1), false), by decide, rfl⟩
  have p2_f : UPForces G4 A4 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14_t
  have p6_f : UPForces G4 A4 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14_t
  have p10_f : UPForces G4 A4 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14_t
  have p18_f : UPForces G4 A4 ((4, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p14_t
    · exact (hne rfl).elim
  have p8_t : UPForces G4 A4 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact p7_f
    · exact (hne rfl).elim
  have p4_f : UPForces G4 A4 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p8_t
  have p12_f : UPForces G4 A4 ((2, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p16_f : UPForces G4 A4 ((3, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p20_f : UPForces G4 A4 ((4, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p11_t : UPForces G4 A4 ((2, 2), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p10_f
    · exact (hne rfl).elim
    · exact p12_f
  have p3_f : UPForces G4 A4 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11_t
  have p15_f : UPForces G4 A4 ((3, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11_t
    · exact (hne rfl).elim
  have p19_f : UPForces G4 A4 ((4, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11_t
    · exact (hne rfl).elim
  have p1_t : UPForces G4 A4 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p2_f
    · exact p3_f
    · exact p4_f
  have p17_t : UPForces G4 A4 ((4, 0), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p18_f
    · exact p19_f
    · exact p20_f
  have p13_f : UPForces G4 A4 ((3, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1_t
    · exact (hne rfl).elim
  refine ⟨({((0, 0), false), ((4, 0), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 4, 0, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1_t
  · exact p17_t

abbrev prev5 : List (Clause VV) := [c4, c3, c2, c1, c0]
abbrev G5 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev5}
abbrev A5 : Set (Literal VV) := negLit '' (↑c5 : Set (Literal VV))
theorem rup5 : IsRUP G5 c5 := by
  show ∃ D ∈ G5, ∀ l ∈ D, UPForces G5 A5 (negLit l)
  have p1_t : UPForces G5 A5 ((0, 0), true) :=
    UPForces.hyp ⟨((0, 0), false), by decide, rfl⟩
  have p5_f : UPForces G5 A5 ((1, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1_t
    · exact (hne rfl).elim
  have p9_f : UPForces G5 A5 ((2, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1_t
    · exact (hne rfl).elim
  have p13_f : UPForces G5 A5 ((3, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1_t
    · exact (hne rfl).elim
  have p17_f : UPForces G5 A5 ((4, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1_t
    · exact (hne rfl).elim
  have p15_f : UPForces G5 A5 ((3, 2), false) := by
    refine UPForces.unit (D := c1) (Or.inr (by change c1 ∈ prev5; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p5_f
    · exact p17_f
    · exact (hne rfl).elim
  have p7_f : UPForces G5 A5 ((1, 2), false) := by
    refine UPForces.unit (D := c3) (Or.inr (by change c3 ∈ prev5; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c3, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p13_f
    · exact p17_f
    · exact (hne rfl).elim
  have p14_f : UPForces G5 A5 ((3, 1), false) := by
    refine UPForces.unit (D := c4) (Or.inr (by change c4 ∈ prev5; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c4, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p7_f
    · exact p9_f
    · exact (hne rfl).elim
  have p16_t : UPForces G5 A5 ((3, 3), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact p14_f
    · exact p15_f
    · exact (hne rfl).elim
  have p4_f : UPForces G5 A5 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p8_f : UPForces G5 A5 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p12_f : UPForces G5 A5 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p20_f : UPForces G5 A5 ((4, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p16_t
    · exact (hne rfl).elim
  have p6_t : UPForces G5 A5 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact (hne rfl).elim
    · exact p7_f
    · exact p8_f
  have p2_f : UPForces G5 A5 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6_t
  have p10_f : UPForces G5 A5 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p18_f : UPForces G5 A5 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p11_t : UPForces G5 A5 ((2, 2), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p10_f
    · exact (hne rfl).elim
    · exact p12_f
  have p19_t : UPForces G5 A5 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact (hne rfl).elim
    · exact p20_f
  have p3_f : UPForces G5 A5 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11_t
  refine ⟨({((2, 2), false), ((4, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨2, 4, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p11_t
  · exact p19_t

abbrev prev6 : List (Clause VV) := [c5, c4, c3, c2, c1, c0]
abbrev G6 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev6}
abbrev A6 : Set (Literal VV) := negLit '' (↑c6 : Set (Literal VV))
theorem rup6 : IsRUP G6 c6 := by
  show ∃ D ∈ G6, ∀ l ∈ D, UPForces G6 A6 (negLit l)
  have p11_f : UPForces G6 A6 ((2, 2), false) :=
    UPForces.hyp ⟨((2, 2), true), by decide, rfl⟩
  have p19_f : UPForces G6 A6 ((4, 2), false) :=
    UPForces.hyp ⟨((4, 2), true), by decide, rfl⟩
  have p5_t : UPForces G6 A6 ((1, 0), true) :=
    UPForces.hyp ⟨((1, 0), false), by decide, rfl⟩
  have p1_f : UPForces G6 A6 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p5_t
  have p9_f : UPForces G6 A6 ((2, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5_t
    · exact (hne rfl).elim
  have p13_f : UPForces G6 A6 ((3, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5_t
    · exact (hne rfl).elim
  have p17_f : UPForces G6 A6 ((4, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5_t
    · exact (hne rfl).elim
  have p18_f : UPForces G6 A6 ((4, 1), false) := by
    refine UPForces.unit (D := c2) (Or.inr (by change c2 ∈ prev6; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c2, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p11_f
    · exact p13_f
    · exact (hne rfl).elim
  have p7_f : UPForces G6 A6 ((1, 2), false) := by
    refine UPForces.unit (D := c3) (Or.inr (by change c3 ∈ prev6; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c3, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p13_f
    · exact p17_f
    · exact (hne rfl).elim
  have p20_t : UPForces G6 A6 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact p19_f
    · exact (hne rfl).elim
  have p4_f : UPForces G6 A6 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p8_f : UPForces G6 A6 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p12_f : UPForces G6 A6 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p16_f : UPForces G6 A6 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p10_t : UPForces G6 A6 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact (hne rfl).elim
    · exact p11_f
    · exact p12_f
  have p2_f : UPForces G6 A6 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  have p6_f : UPForces G6 A6 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  have p14_f : UPForces G6 A6 ((3, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10_t
    · exact (hne rfl).elim
  have p3_t : UPForces G6 A6 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact (hne rfl).elim
    · exact p4_f
  have p15_t : UPForces G6 A6 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact p14_f
    · exact (hne rfl).elim
    · exact p16_f
  refine ⟨({((0, 2), false), ((3, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p3_t
  · exact p15_t

abbrev prev7 : List (Clause VV) := [c6, c5, c4, c3, c2, c1, c0]
abbrev G7 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev7}
abbrev A7 : Set (Literal VV) := negLit '' (↑c7 : Set (Literal VV))
theorem rup7 : IsRUP G7 c7 := by
  show ∃ D ∈ G7, ∀ l ∈ D, UPForces G7 A7 (negLit l)
  have p7_f : UPForces G7 A7 ((1, 2), false) :=
    UPForces.hyp ⟨((1, 2), true), by decide, rfl⟩
  have p15_f : UPForces G7 A7 ((3, 2), false) :=
    UPForces.hyp ⟨((3, 2), true), by decide, rfl⟩
  have p17_t : UPForces G7 A7 ((4, 0), true) :=
    UPForces.hyp ⟨((4, 0), false), by decide, rfl⟩
  have p1_f : UPForces G7 A7 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  have p5_f : UPForces G7 A7 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  have p9_f : UPForces G7 A7 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  have p13_f : UPForces G7 A7 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  have p14_f : UPForces G7 A7 ((3, 1), false) := by
    refine UPForces.unit (D := c4) (Or.inr (by change c4 ∈ prev7; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c4, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p7_f
    · exact p9_f
    · exact (hne rfl).elim
  have p16_t : UPForces G7 A7 ((3, 3), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact p14_f
    · exact p15_f
    · exact (hne rfl).elim
  have p4_f : UPForces G7 A7 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p8_f : UPForces G7 A7 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p12_f : UPForces G7 A7 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p20_f : UPForces G7 A7 ((4, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p16_t
    · exact (hne rfl).elim
  have p6_t : UPForces G7 A7 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact (hne rfl).elim
    · exact p7_f
    · exact p8_f
  have p2_f : UPForces G7 A7 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6_t
  have p10_f : UPForces G7 A7 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p18_f : UPForces G7 A7 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p3_t : UPForces G7 A7 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact (hne rfl).elim
    · exact p4_f
  have p11_t : UPForces G7 A7 ((2, 2), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p10_f
    · exact (hne rfl).elim
    · exact p12_f
  refine ⟨({((0, 2), false), ((2, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨0, 2, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p3_t
  · exact p11_t

abbrev prev8 : List (Clause VV) := [c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G8 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev8}
abbrev A8 : Set (Literal VV) := negLit '' (↑c8 : Set (Literal VV))
theorem rup8 : IsRUP G8 c8 := by
  show ∃ D ∈ G8, ∀ l ∈ D, UPForces G8 A8 (negLit l)
  have p3_t : UPForces G8 A8 ((0, 2), true) :=
    UPForces.hyp ⟨((0, 2), false), by decide, rfl⟩
  have p7_f : UPForces G8 A8 ((1, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3_t
    · exact (hne rfl).elim
  have p11_f : UPForces G8 A8 ((2, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3_t
    · exact (hne rfl).elim
  have p15_f : UPForces G8 A8 ((3, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3_t
    · exact (hne rfl).elim
  have p19_f : UPForces G8 A8 ((4, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3_t
    · exact (hne rfl).elim
  have p1_f : UPForces G8 A8 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev8; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p5_f : UPForces G8 A8 ((1, 0), false) := by
    refine UPForces.unit (D := c6) (Or.inr (by change c6 ∈ prev8; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c6, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p11_f
    · exact p19_f
    · exact (hne rfl).elim
  have p17_f : UPForces G8 A8 ((4, 0), false) := by
    refine UPForces.unit (D := c7) (Or.inr (by change c7 ∈ prev8; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c7, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p7_f
    · exact p15_f
    · exact (hne rfl).elim
  have p20_f : UPForces G8 A8 ((4, 3), false) := by
    refine UPForces.unit (D := c0) (Or.inr (by change c0 ∈ prev8; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c0, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p7_f
    · exact p11_f
    · exact (hne rfl).elim
  have p18_t : UPForces G8 A8 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact (hne rfl).elim
    · exact p19_f
    · exact p20_f
  have p2_f : UPForces G8 A8 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p6_f : UPForces G8 A8 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p10_f : UPForces G8 A8 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p14_f : UPForces G8 A8 ((3, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p8_t : UPForces G8 A8 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact p7_f
    · exact (hne rfl).elim
  have p4_f : UPForces G8 A8 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p8_t
  have p12_f : UPForces G8 A8 ((2, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p16_f : UPForces G8 A8 ((3, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_t
    · exact (hne rfl).elim
  have p9_t : UPForces G8 A8 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10_f
    · exact p11_f
    · exact p12_f
  have p13_t : UPForces G8 A8 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p14_f
    · exact p15_f
    · exact p16_f
  refine ⟨({((2, 0), false), ((3, 0), false)} : Clause VV), (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p9_t
  · exact p13_t

abbrev prev9 : List (Clause VV) := [c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G9 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev9}
abbrev A9 : Set (Literal VV) := negLit '' (↑c9 : Set (Literal VV))
theorem rup9 : IsRUP G9 c9 := by
  show ∃ D ∈ G9, ∀ l ∈ D, UPForces G9 A9 (negLit l)
  have p8_f : UPForces G9 A9 ((1, 3), false) :=
    UPForces.hyp ⟨((1, 3), true), by decide, rfl⟩
  have p15_t : UPForces G9 A9 ((3, 2), true) :=
    UPForces.hyp ⟨((3, 2), false), by decide, rfl⟩
  have p3_f : UPForces G9 A9 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p7_f : UPForces G9 A9 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p11_f : UPForces G9 A9 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15_t
  have p19_f : UPForces G9 A9 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15_t
    · exact (hne rfl).elim
  have p1_f : UPForces G9 A9 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev9; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p5_f : UPForces G9 A9 ((1, 0), false) := by
    refine UPForces.unit (D := c6) (Or.inr (by change c6 ∈ prev9; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c6, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p11_f
    · exact p19_f
    · exact (hne rfl).elim
  have p6_t : UPForces G9 A9 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact (hne rfl).elim
    · exact p7_f
    · exact p8_f
  have p2_f : UPForces G9 A9 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6_t
  have p10_f : UPForces G9 A9 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p14_f : UPForces G9 A9 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p18_f : UPForces G9 A9 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6_t
    · exact (hne rfl).elim
  have p20_f : UPForces G9 A9 ((4, 3), false) := by
    refine UPForces.unit (D := c0) (Or.inr (by change c0 ∈ prev9; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c0, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p7_f
    · exact p11_f
    · exact (hne rfl).elim
  have p17_t : UPForces G9 A9 ((4, 0), true) := by
    refine UPForces.unit (D := c1) (Or.inr (by change c1 ∈ prev9; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p5_f
    · exact (hne rfl).elim
    · exact p15_t
  have p4_t : UPForces G9 A9 ((0, 3), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact p3_f
    · exact (hne rfl).elim
  have p12_f : UPForces G9 A9 ((2, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p16_f : UPForces G9 A9 ((3, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p9_f : UPForces G9 A9 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  have p13_f : UPForces G9 A9 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17_t
  refine ⟨({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV), (Or.inl (Or.inl ⟨2, by decide +kernel⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact p9_f
  · exact p10_f
  · exact p11_f
  · exact p12_f

abbrev prev10 : List (Clause VV) := [c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G10 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev10}
abbrev A10 : Set (Literal VV) := negLit '' (↑c10 : Set (Literal VV))
theorem rup10 : IsRUP G10 c10 := by
  show ∃ D ∈ G10, ∀ l ∈ D, UPForces G10 A10 (negLit l)
  have p10_t : UPForces G10 A10 ((2, 1), true) :=
    UPForces.hyp ⟨((2, 1), false), by decide, rfl⟩
  have p2_f : UPForces G10 A10 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  have p6_f : UPForces G10 A10 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10_t
  have p14_f : UPForces G10 A10 ((3, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10_t
    · exact (hne rfl).elim
  have p18_f : UPForces G10 A10 ((4, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10_t
    · exact (hne rfl).elim
  have p1_f : UPForces G10 A10 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev10; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p3_f : UPForces G10 A10 ((0, 2), false) := by
    refine UPForces.unit (D := c8) (Or.inr (by change c8 ∈ prev10; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c8, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p4_t : UPForces G10 A10 ((0, 3), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact p3_f
    · exact (hne rfl).elim
  have p8_f : UPForces G10 A10 ((1, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p12_f : UPForces G10 A10 ((2, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p16_f : UPForces G10 A10 ((3, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p20_f : UPForces G10 A10 ((4, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p15_f : UPForces G10 A10 ((3, 2), false) := by
    refine UPForces.unit (D := c9) (Or.inr (by change c9 ∈ prev10; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c9, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_f
    · exact (hne rfl).elim
  have p13_t : UPForces G10 A10 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p14_f
    · exact p15_f
    · exact p16_f
  have p5_f : UPForces G10 A10 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p9_f : UPForces G10 A10 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p17_f : UPForces G10 A10 ((4, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p13_t
    · exact (hne rfl).elim
  have p7_t : UPForces G10 A10 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact (hne rfl).elim
    · exact p8_f
  have p19_t : UPForces G10 A10 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact (hne rfl).elim
    · exact p20_f
  have p11_f : UPForces G10 A10 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7_t
    · exact (hne rfl).elim
  refine ⟨({((1, 2), false), ((4, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 4, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p7_t
  · exact p19_t

abbrev prev11 : List (Clause VV) := [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G11 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev11}
abbrev A11 : Set (Literal VV) := negLit '' (↑c11 : Set (Literal VV))
theorem rup11 : IsRUP G11 c11 := by
  show ∃ D ∈ G11, ∀ l ∈ D, UPForces G11 A11 (negLit l)
  have p18_t : UPForces G11 A11 ((4, 1), true) :=
    UPForces.hyp ⟨((4, 1), false), by decide, rfl⟩
  have p2_f : UPForces G11 A11 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p6_f : UPForces G11 A11 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p10_f : UPForces G11 A11 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p14_f : UPForces G11 A11 ((3, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18_t
  have p1_f : UPForces G11 A11 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev11; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p3_f : UPForces G11 A11 ((0, 2), false) := by
    refine UPForces.unit (D := c8) (Or.inr (by change c8 ∈ prev11; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c8, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p4_t : UPForces G11 A11 ((0, 3), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact p3_f
    · exact (hne rfl).elim
  have p8_f : UPForces G11 A11 ((1, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p12_f : UPForces G11 A11 ((2, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p16_f : UPForces G11 A11 ((3, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p20_f : UPForces G11 A11 ((4, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p15_f : UPForces G11 A11 ((3, 2), false) := by
    refine UPForces.unit (D := c9) (Or.inr (by change c9 ∈ prev11; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c9, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_f
    · exact (hne rfl).elim
  have p13_t : UPForces G11 A11 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p14_f
    · exact p15_f
    · exact p16_f
  have p5_f : UPForces G11 A11 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p9_f : UPForces G11 A11 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p17_f : UPForces G11 A11 ((4, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p13_t
    · exact (hne rfl).elim
  have p7_t : UPForces G11 A11 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact (hne rfl).elim
    · exact p8_f
  have p11_t : UPForces G11 A11 ((2, 2), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p9_f
    · exact p10_f
    · exact (hne rfl).elim
    · exact p12_f
  refine ⟨({((1, 2), false), ((2, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 2, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p7_t
  · exact p11_t

abbrev prev12 : List (Clause VV) := [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G12 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev12}
abbrev A12 : Set (Literal VV) := negLit '' (↑c12 : Set (Literal VV))
theorem rup12 : IsRUP G12 c12 := by
  show ∃ D ∈ G12, ∀ l ∈ D, UPForces G12 A12 (negLit l)
  have p12_t : UPForces G12 A12 ((2, 3), true) :=
    UPForces.hyp ⟨((2, 3), false), by decide, rfl⟩
  have p4_f : UPForces G12 A12 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12_t
  have p8_f : UPForces G12 A12 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12_t
  have p16_f : UPForces G12 A12 ((3, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12_t
    · exact (hne rfl).elim
  have p20_f : UPForces G12 A12 ((4, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12_t
    · exact (hne rfl).elim
  have p1_f : UPForces G12 A12 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev12; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p3_f : UPForces G12 A12 ((0, 2), false) := by
    refine UPForces.unit (D := c8) (Or.inr (by change c8 ∈ prev12; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c8, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p15_f : UPForces G12 A12 ((3, 2), false) := by
    refine UPForces.unit (D := c9) (Or.inr (by change c9 ∈ prev12; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c9, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_f
    · exact (hne rfl).elim
  have p10_f : UPForces G12 A12 ((2, 1), false) := by
    refine UPForces.unit (D := c10) (Or.inr (by change c10 ∈ prev12; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c10, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p18_f : UPForces G12 A12 ((4, 1), false) := by
    refine UPForces.unit (D := c11) (Or.inr (by change c11 ∈ prev12; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c11, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p2_t : UPForces G12 A12 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact (hne rfl).elim
    · exact p3_f
    · exact p4_f
  have p6_f : UPForces G12 A12 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p14_f : UPForces G12 A12 ((3, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p13_t : UPForces G12 A12 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p14_f
    · exact p15_f
    · exact p16_f
  have p5_f : UPForces G12 A12 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p9_f : UPForces G12 A12 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13_t
  have p17_f : UPForces G12 A12 ((4, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p13_t
    · exact (hne rfl).elim
  have p7_t : UPForces G12 A12 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact (hne rfl).elim
    · exact p8_f
  have p19_t : UPForces G12 A12 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact (hne rfl).elim
    · exact p20_f
  have p11_f : UPForces G12 A12 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7_t
    · exact (hne rfl).elim
  refine ⟨({((1, 2), false), ((4, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 4, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p7_t
  · exact p19_t

abbrev prev13 : List (Clause VV) := [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G13 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev13}
abbrev A13 : Set (Literal VV) := negLit '' (↑c13 : Set (Literal VV))
theorem rup13 : IsRUP G13 c13 := by
  show ∃ D ∈ G13, ∀ l ∈ D, UPForces G13 A13 (negLit l)
  have p11_t : UPForces G13 A13 ((2, 2), true) :=
    UPForces.hyp ⟨((2, 2), false), by decide, rfl⟩
  have p3_f : UPForces G13 A13 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11_t
  have p7_f : UPForces G13 A13 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11_t
  have p15_f : UPForces G13 A13 ((3, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11_t
    · exact (hne rfl).elim
  have p19_f : UPForces G13 A13 ((4, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((4, 2), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 2, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11_t
    · exact (hne rfl).elim
  have p1_f : UPForces G13 A13 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev13; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p17_f : UPForces G13 A13 ((4, 0), false) := by
    refine UPForces.unit (D := c7) (Or.inr (by change c7 ∈ prev13; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c7, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p7_f
    · exact p15_f
    · exact (hne rfl).elim
  have p10_f : UPForces G13 A13 ((2, 1), false) := by
    refine UPForces.unit (D := c10) (Or.inr (by change c10 ∈ prev13; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c10, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p18_f : UPForces G13 A13 ((4, 1), false) := by
    refine UPForces.unit (D := c11) (Or.inr (by change c11 ∈ prev13; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c11, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p12_f : UPForces G13 A13 ((2, 3), false) := by
    refine UPForces.unit (D := c12) (Or.inr (by change c12 ∈ prev13; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c12, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p20_t : UPForces G13 A13 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact p19_f
    · exact (hne rfl).elim
  have p4_f : UPForces G13 A13 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p8_f : UPForces G13 A13 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p16_f : UPForces G13 A13 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20_t
  have p2_t : UPForces G13 A13 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact (hne rfl).elim
    · exact p3_f
    · exact p4_f
  have p6_f : UPForces G13 A13 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p14_f : UPForces G13 A13 ((3, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p5_t : UPForces G13 A13 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p6_f
    · exact p7_f
    · exact p8_f
  have p13_t : UPForces G13 A13 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p14_f
    · exact p15_f
    · exact p16_f
  have p9_f : UPForces G13 A13 ((2, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5_t
    · exact (hne rfl).elim
  refine ⟨({((1, 0), false), ((3, 0), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 3, 0, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p5_t
  · exact p13_t

abbrev prev14 : List (Clause VV) := [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G14 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev14}
abbrev A14 : Set (Literal VV) := negLit '' (↑c14 : Set (Literal VV))
theorem rup14 : IsRUP G14 c14 := by
  show ∃ D ∈ G14, ∀ l ∈ D, UPForces G14 A14 (negLit l)
  have p16_t : UPForces G14 A14 ((3, 3), true) :=
    UPForces.hyp ⟨((3, 3), false), by decide, rfl⟩
  have p4_f : UPForces G14 A14 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p8_f : UPForces G14 A14 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p12_f : UPForces G14 A14 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16_t
  have p20_f : UPForces G14 A14 ((4, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨3, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p16_t
    · exact (hne rfl).elim
  have p1_f : UPForces G14 A14 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p3_f : UPForces G14 A14 ((0, 2), false) := by
    refine UPForces.unit (D := c8) (Or.inr (by change c8 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c8, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p15_f : UPForces G14 A14 ((3, 2), false) := by
    refine UPForces.unit (D := c9) (Or.inr (by change c9 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c9, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8_f
    · exact (hne rfl).elim
  have p10_f : UPForces G14 A14 ((2, 1), false) := by
    refine UPForces.unit (D := c10) (Or.inr (by change c10 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c10, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p18_f : UPForces G14 A14 ((4, 1), false) := by
    refine UPForces.unit (D := c11) (Or.inr (by change c11 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c11, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p11_f : UPForces G14 A14 ((2, 2), false) := by
    refine UPForces.unit (D := c13) (Or.inr (by change c13 ∈ prev14; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c13, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p2_t : UPForces G14 A14 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact (hne rfl).elim
    · exact p3_f
    · exact p4_f
  have p9_t : UPForces G14 A14 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10_f
    · exact p11_f
    · exact p12_f
  have p6_f : UPForces G14 A14 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p14_f : UPForces G14 A14 ((3, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2_t
    · exact (hne rfl).elim
  have p5_f : UPForces G14 A14 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9_t
  have p13_f : UPForces G14 A14 ((3, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p17_f : UPForces G14 A14 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p7_t : UPForces G14 A14 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact (hne rfl).elim
    · exact p8_f
  have p19_t : UPForces G14 A14 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact (hne rfl).elim
    · exact p20_f
  refine ⟨({((1, 2), false), ((4, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 4, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p7_t
  · exact p19_t

abbrev prev15 : List (Clause VV) := [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
abbrev G15 : Set (Clause VV) := PHP 5 4 ∪ {D | D ∈ prev15}
abbrev A15 : Set (Literal VV) := negLit '' (↑c15 : Set (Literal VV))
theorem rup15 : IsRUP G15 c15 := by
  show ∃ D ∈ G15, ∀ l ∈ D, UPForces G15 A15 (negLit l)
  have p1_f : UPForces G15 A15 ((0, 0), false) := by
    refine UPForces.unit (D := c5) (Or.inr (by change c5 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c5, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p3_f : UPForces G15 A15 ((0, 2), false) := by
    refine UPForces.unit (D := c8) (Or.inr (by change c8 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c8, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p10_f : UPForces G15 A15 ((2, 1), false) := by
    refine UPForces.unit (D := c10) (Or.inr (by change c10 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c10, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p18_f : UPForces G15 A15 ((4, 1), false) := by
    refine UPForces.unit (D := c11) (Or.inr (by change c11 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c11, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p12_f : UPForces G15 A15 ((2, 3), false) := by
    refine UPForces.unit (D := c12) (Or.inr (by change c12 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c12, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p11_f : UPForces G15 A15 ((2, 2), false) := by
    refine UPForces.unit (D := c13) (Or.inr (by change c13 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c13, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p16_f : UPForces G15 A15 ((3, 3), false) := by
    refine UPForces.unit (D := c14) (Or.inr (by change c14 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c14, Finset.mem_singleton] at hl
    rcases hl with rfl
    · exact (hne rfl).elim
  have p9_t : UPForces G15 A15 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨2, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10_f
    · exact p11_f
    · exact p12_f
  have p5_f : UPForces G15 A15 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 2, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9_t
  have p13_f : UPForces G15 A15 ((3, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 3, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p17_f : UPForces G15 A15 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause VV)) (Or.inl (Or.inr ⟨2, 4, 0, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9_t
    · exact (hne rfl).elim
  have p15_f : UPForces G15 A15 ((3, 2), false) := by
    refine UPForces.unit (D := c1) (Or.inr (by change c1 ∈ prev15; decide +kernel)) (by decide) ?_
    intro l hl hne
    simp only [c1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact p5_f
    · exact p17_f
    · exact (hne rfl).elim
  have p14_t : UPForces G15 A15 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨3, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p13_f
    · exact (hne rfl).elim
    · exact p15_f
    · exact p16_f
  have p2_f : UPForces G15 A15 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14_t
  have p6_f : UPForces G15 A15 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause VV)) (Or.inl (Or.inr ⟨1, 3, 1, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14_t
  have p4_t : UPForces G15 A15 ((0, 3), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨0, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p1_f
    · exact p2_f
    · exact p3_f
    · exact (hne rfl).elim
  have p8_f : UPForces G15 A15 ((1, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 1, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p20_f : UPForces G15 A15 ((4, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause VV)) (Or.inl (Or.inr ⟨0, 4, 3, by decide, by decide⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4_t
    · exact (hne rfl).elim
  have p7_t : UPForces G15 A15 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨1, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p5_f
    · exact p6_f
    · exact (hne rfl).elim
    · exact p8_f
  have p19_t : UPForces G15 A15 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause VV)) (Or.inl (Or.inl ⟨4, by decide +kernel⟩)) (by decide) ?_
    intro l hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact p17_f
    · exact p18_f
    · exact (hne rfl).elim
    · exact p20_f
  refine ⟨({((1, 2), false), ((4, 2), false)} : Clause VV), (Or.inl (Or.inr ⟨1, 4, 2, by decide, by decide⟩)), ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p7_t
  · exact p19_t

theorem witness :
    ∃ ρ : List (Clause VV), IsRUPRun (PHP 5 4) ρ ∧ (∅ : Clause VV) ∈ ρ ∧
      ρ.length = 16 := by
  exact ⟨[c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0], IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.learn (IsRUPRun.nil) rup0) rup1) rup2) rup3) rup4) rup5) rup6) rup7) rup8) rup9) rup10) rup11) rup12) rup13) rup14) rup15, by decide, by decide⟩

#print axioms witness
end PigeonholeSixteen
