module

public import Mathlib

@[expose] public section

-- Adapted for Lean modules. The parent statement is a proposition, with no proof assumed.

/-!
# A well-covered extension preserving Shannon capacity

Source: https://mathoverflow.net/questions/109489
Credit: @sjortiz

The question concerns finite simple graphs, with Shannon capacity defined via
the strong graph powers as in the author's linked question 108851.
The supremum of the positive-power roots equals the limit in that question
by supermultiplicativity of the independence numbers of strong powers.
-/

namespace OMA.S_mo_109489

/-- Two distinct vertex tuples are adjacent if all coordinates are equal or adjacent. -/
def strongPower {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, fun i => ?_⟩
    exact (h.2 i).imp Eq.symm SimpleGraph.Adj.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The supremum of the independence roots over positive strong powers. -/
noncomputable def shannonCapacity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
  ⨆ n : ℕ, let k := n + 1
    ((strongPower G k).indepNum : ℝ) ^ (1 / (k : ℝ))

/-- Every inclusion-maximal independent set has maximum cardinality. -/
def WellCovered {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, Maximal G.IsIndepSet s → s.ncard = G.indepNum

abbrev RegistryClaim : Prop := ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (G ↪g H) ∧
      WellCovered H ∧
      H.indepNum = G.indepNum ∧
      shannonCapacity H = shannonCapacity G

end OMA.S_mo_109489

/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Licensing of this repository
----------------------------
- Source code of the site, the desk and the tools, and every Lean file in proofs/,
  reductions/ and statements/: Apache License 2.0 (see LICENSE). Each Lean proof
  remains credited to the GitHub account named in its header.
- Problem texts and metadata in data/ and content/ that are taken from the OEIS,
  MathOverflow or Mathematics Stack Exchange: Creative Commons Attribution-ShareAlike
  4.0 International (CC BY-SA 4.0), the licence of those sources. Each problem keeps a
  link to its source page.
- Formal statements imported from google-deepmind/formal-conjectures: Apache License 2.0,
  Copyright The Formal Conjectures Authors.
- Problem descriptions from erdosproblems.com, the Open Problem Garden, arXiv papers and
  other sources remain the property of their authors; this repository quotes them with a
  link to the source.
- Sponsor names and logos in public/sponsor-logos/ are trademarks of their owners and are
  not covered by these licences.

Earlier contributions
---------------------
Proofs and other files merged before 29 November 2026 were submitted without an explicit licence line. They are
published here under the same terms as above; any author who disagrees can ask for their file to be removed by
opening an issue.
-/

namespace OMA.R_mo_109489_R1

open OMA.S_mo_109489
variable {V W : Type*}

/-- Complete a finite graph to a well-covered graph without increasing its
independence number, using only vertices simplicial in the complement. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (e : G ↪g K),
      WellCovered K ∧ K.indepNum = G.indepNum ∧
      ∀ v ∉ Set.range e, K.IsIndepSet (Kᶜ.neighborSet v)

/-- Adding a single symbol with pairwise distinguishable zero-error neighbors,
at unchanged independence number, does not increase repeated-use capacity. -/
def H2 : Prop := ∀ (m : ℕ) (K : SimpleGraph (Fin m)) (s : Set (Fin m)) (v : Fin m),
    v ∉ s → K.IsIndepSet (Kᶜ.neighborSet v ∩ s) →
    (K.induce (insert v s)).indepNum = (K.induce s).indepNum →
    shannonCapacity (K.induce (insert v s)) ≤ shannonCapacity (K.induce s)

/-- A homomorphism of complements implies monotonicity of the Shannon capacity. -/
theorem capacity_mono [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ →g Hᶜ) : shannonCapacity G ≤ shannonCapacity H := by
  sorry

end OMA.R_mo_109489_R1

/-- A finite graph has an induced well-covered extension, preserving independence number and satisfying the added-vertex condition. -/
theorem Completion.construction : OMA.R_mo_109489_R1.H1 := by
  sorry

/-- Equality of capacities follows from the additional single-vertex hypothesis H2. -/
theorem CoveredComparison.remaining : OMA.R_mo_109489_R1.H2 → OMA.S_mo_109489.RegistryClaim := by
  sorry
