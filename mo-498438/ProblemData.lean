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
