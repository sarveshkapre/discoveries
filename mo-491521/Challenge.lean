module

public import Mathlib

@[expose] public section

-- Adapted for Lean modules. The parent statement is a proposition, with no proof assumed.

/-!
# Volume Inequality in Hamming Ball with Total Variation Constraint

Source: https://mathoverflow.net/questions/491521
Credit: @sarrazola

For every binary vector `y ∈ {0,1}^n`, every `0 ≤ k ≤ n - 1` and every `0 ≤ d < n / 2`,

  #{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, y) ≤ d} ≤ #{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, 1) ≤ d},

where `∇x = (x₂ - x₁, x₃ - x₂, …, xₙ - xₙ₋₁)` is the first-order difference, `‖·‖₀` counts the
nonzero entries, `H` is the Hamming distance and `1` is the all-ones vector.

Binary vectors are functions `Fin n → Fin 2` (coordinate `i` is `x i`, indices start at `0`).
`‖∇x‖₀` is the number of indices `i` with `i + 1 < n` and `x i ≠ x (i + 1)` (`jumps x` below).
Since `d` is a natural number, `d < n / 2` is written `2 * d < n`.
-/

namespace OMA.S_mo_491521

/-- `‖∇x‖₀`: the number of positions `i` (with `i + 1 < n`) where `x (i + 1) - x i ≠ 0`. -/
def jumps {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card

/-- `#{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, y) ≤ d}`. -/
def volume (n k d : ℕ) (y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)).card

abbrev RegistryClaim : Prop := ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n - 1 → 2 * d < n →
    volume n k d y ≤ volume n k d (fun _ => 1)

end OMA.S_mo_491521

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

namespace OMA.R_mo_491521_R4
open OMA.S_mo_491521 (jumps volume)
open scoped Classical

/-- The boundary radius and the case of two marked coordinates have explicit injections. -/
def H1 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), 2*d < n →
    (n=2*d+1 ∨ hammingDist y (fun _ => 1) = 2) →
    volume n k d y ≤ volume n k d (fun _ => 1)

/-- Homogeneous assignments on the marked positions supply a nonnegative surplus. -/
def H2 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d+1 < n → hammingDist y (fun _ => 1) ≠ 2 →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    (lost.filter uniform).card ≤ (gained.filter uniform).card

/-- Bound any mixed deficit by the number of homogeneous gains left after matching homogeneous losses. -/
def H3 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d+1 < n → hammingDist y (fun _ => 1) ≠ 2 →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    let mixedLoss := (lost.filter fun x => ¬ uniform x).card
    let mixedGain := (gained.filter fun x => ¬ uniform x).card
    mixedGain < mixedLoss →
      mixedLoss - mixedGain ≤ (gained.filter uniform).card - (lost.filter uniform).card

end OMA.R_mo_491521_R4

/-- The comparison holds for two marked positions, and at the middle radius in odd length. -/
theorem Boundary.twoMarks : OMA.R_mo_491521_R4.H1 := by
  sorry

namespace HammingPins

open OMA.S_mo_491521

/-- At the odd middle radius, the comparison holds between any two centers. -/
theorem middle_le {n d : ℕ} (h : n=2*d+1) (k : ℕ) (y z : Fin n → Fin 2) :
    volume n k d y ≤ volume n k d z := by
  sorry

end HammingPins

namespace UniformPins

open OMA.S_mo_491521
open scoped Classical

def sameMarks {n : ℕ} (y x : Fin n → Fin 2) : Prop :=
  ∀ i j, y i=0 → y j=0 → x i=x j

/-- The gain from switching to the constant center dominates the loss among assignments constant on the marks. -/
theorem uniform_count {n k d : ℕ} (y : Fin n → Fin 2) (hd : 2*d < n) :
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    (lost.filter (sameMarks y)).card ≤ (gained.filter (sameMarks y)).card := by
  sorry

end UniformPins

/-- The inequality for all centers follows conditional on the displayed mixed-sector condition H3. -/
theorem HammingComparison.remaining : OMA.R_mo_491521_R4.H3 → OMA.S_mo_491521.RegistryClaim := by
  sorry
