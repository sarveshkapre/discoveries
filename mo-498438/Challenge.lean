module

public import Mathlib

@[expose] public section

-- Statement adapted from https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/44428/mo-498438.lean
-- The target is represented by the explicit proposition RegistryClaim.

/-!
# Extremal regular bipartite directed graph

Source: https://mathoverflow.net/questions/498438

The original question first asks whether the edge-count bound is always
attained. Its answers include a disjoint counterexample to that first
assertion. This statement is the explicit follow-up about a regular
bipartite graph with the two part sizes both equal to `2^(d-1)`.
Requiring the graph to be the hypercube itself is a separate question.
The range for the positive threshold is `1 ≤ k ≤ d`.
-/

namespace OMA.S_mo_498438

open Finset

/-- An orientation gives each edge exactly one direction and uses no nonedge. -/
structure IsOrientationFor {V : Type} (G : SimpleGraph V) (arc : V → V → Bool) : Prop where
  support : ∀ {u v}, arc u v = true → G.Adj u v
  alternate : ∀ {u v}, G.Adj u v → arc u v = !arc v u

def orientationInDegree {V : Type} [Fintype V] (arc : V → V → Bool) (v : V) : ℕ :=
  (univ.filter (fun u => arc u v = true)).card

abbrev RegistryClaim : Prop :=
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ),
      1 ≤ k → k ≤ d → (∀ v, G.degree v = d) →
      ∀ color : V → Bool,
        (∀ ⦃u v⦄, G.Adj u v → color u ≠ color v) →
        (∀ c : Bool, (univ.filter (fun v => color v = c)).card = 2 ^ (d - 1)) →
        ∃ arc : V → V → Bool, IsOrientationFor G arc ∧
          (univ.filter (fun v => k ≤ orientationInDegree arc v)).card =
            min (G.edgeFinset.card / k) (Fintype.card V)

end OMA.S_mo_498438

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

/-- The part sizes of the hypercube do not guarantee attainment of the orientation bound. -/
theorem OMA.disproof : ¬ OMA.S_mo_498438.RegistryClaim := by
  sorry

namespace MO498438

open Finset OMA.S_mo_498438

abbrev Block := Fin 16
abbrev Slot := Fin 8
abbrev Vertex := Block × (Slot ⊕ Slot)
abbrev Edge := Block × Slot × Slot

def left (e : Edge) : Vertex := (e.1, .inl e.2.1)

def right (e : Edge) : Vertex :=
  (if e.2.1 = 0 ∧ e.2.2 = 0 then e.1 + 1 else e.1, .inr e.2.2)

def graph : SimpleGraph Vertex where
  Adj u v := ∃ e : Edge, (left e = u ∧ right e = v) ∨ (right e = u ∧ left e = v)
  symm := by
    constructor
    rintro u v ⟨e, h | h⟩
    · exact ⟨e, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    rintro v ⟨e, h | h⟩
    · have he := congrArg Prod.snd (h.1.trans h.2.symm)
      cases he
    · have he := congrArg Prod.snd (h.1.trans h.2.symm)
      cases he

instance : DecidableRel graph.Adj := by
  intro u v
  change Decidable (∃ e : Edge, (left e = u ∧ right e = v) ∨ (right e = u ∧ left e = v))
  infer_instance

def side (v : Vertex) : Bool := v.2.elim (fun _ => false) (fun _ => true)

def destination (orient : Edge → Bool) (e : Edge) : Vertex :=
  if orient e then right e else left e

def indegree (orient : Edge → Bool) (v : Vertex) : ℕ :=
  (univ.filter (fun e => destination orient e = v)).card

def heavy (orient : Edge → Bool) : Finset Vertex :=
  univ.filter fun v => 7 ≤ indegree orient v

abbrev IsOrientation := IsOrientationFor graph

/-- At most 144 vertices have indegree at least seven in any edge orientation of the example. -/
theorem strong_upper_bound (orient : Edge → Bool) : (heavy orient).card ≤ 144 := by
  sorry

/-- The connected degree-eight graph has 128 vertices of each color and the stated obstruction for every orientation. -/
theorem connected_counterexample :
    graph.Connected ∧ (∀ v, graph.degree v = 8) ∧
    (∀ {u v}, graph.Adj u v → side u ≠ side v) ∧
    (∀ which : Bool, (univ.filter (fun v : Vertex => side v = which)).card = 2 ^ 7) ∧
    (∀ arc, IsOrientation arc →
      (univ.filter (fun v => 7 ≤ orientationInDegree arc v)).card <
        min (graph.edgeFinset.card / 7) (Fintype.card Vertex)) := by
  sorry

end MO498438
