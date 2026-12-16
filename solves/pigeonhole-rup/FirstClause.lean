import RupDefinitions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
Two stopping tests for any number of rows and holes, against the same
definitions used for the explicit traces. The shape classification and the
combinatorial enumeration in the paper are separate written arguments.
-/

namespace FirstClause
open PEqualNP.ProofComplexity PEqualNP.Search

variable {m n : ℕ}
abbrev Goal (m n : ℕ) := Clause (Fin m × Fin n)
abbrev Assumptions (C : Goal m n) := negLit '' (↑C : Set (Literal (Fin m × Fin n)))

/-- An assignment may have more than one true cell in a given row.
Every forced true cell excludes all other rows from its column.
For every cell not true, another cell in the row is still possible. -/
structure Stable (m n : ℕ) where
  T : Fin m → Fin n → Prop
  F : Fin m → Fin n → Prop
  consistent : ∀ i j, T i j → ¬ F i j
  collision : ∀ i k j, i ≠ k → T i j → F k j
  row : ∀ i j, T i j ∨ ∃ k, k ≠ j ∧ ¬ F i k

def Stable.holds (s : Stable m n) (l : Literal (Fin m × Fin n)) : Prop :=
  if l.2 then s.T l.1.1 l.1.2 else s.F l.1.1 l.1.2

theorem Stable.closed (s : Stable m n) (C : Goal m n)
    (init : ∀ l ∈ Assumptions C, s.holds l) {l}
    (p : UPForces (PHP m n) (Assumptions C) l) : s.holds l := by
  induction p with
  | hyp h => exact init _ h
  | @unit D l hD hl _ ih =>
    rcases hD with ⟨i, rfl⟩ | ⟨i, k, j, hne, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      change s.T i j
      rcases s.row i j with h | ⟨a, ha, hfa⟩
      · exact h
      · exact False.elim (hfa (ih ((i,a), true)
          (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
          (by simp [ha])))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact s.collision k i j hne.symm
          (ih ((k,j),false) (by simp) (by simp [Ne.symm hne]))
      · exact s.collision i k j hne
          (ih ((i,j),false) (by simp) (by simp [hne]))

theorem Stable.excludes (s : Stable m n) (hn : 0 < n) (C : Goal m n)
    (init : ∀ l ∈ Assumptions C, s.holds l) : ¬ IsRUP (PHP m n) C := by
  rintro ⟨D, hD, bad⟩
  have bad' := fun l hl => s.closed C init (bad l hl)
  rcases hD with ⟨i, rfl⟩ | ⟨i, k, j, hne, rfl⟩
  · have hf : ∀ j, s.F i j := fun j => bad' ((i,j),true)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    let j : Fin n := ⟨0, hn⟩
    rcases s.row i j with h | ⟨a, _, ha⟩
    · exact s.consistent i j h (hf j)
    · exact ha (hf a)
  · exact s.consistent k j (bad' ((k,j),false) (by simp))
      (s.collision i k j hne (bad' ((i,j),false) (by simp)))

/-- If every hole except possibly one has a forced occupant, a row
with no forced occupant must take that last hole. -/
theorem lastHole (C : Goal m n) (more : n < m) (last : Fin n)
    (full : ∀ j, j ≠ last → ∃ i, UPForces (PHP m n) (Assumptions C) ((i,j),true)) :
    IsRUP (PHP m n) C := by
  have each : ∀ i, ∃ j, UPForces (PHP m n) (Assumptions C) ((i,j),true) := by
    intro i
    by_cases hit : ∃ j, UPForces (PHP m n) (Assumptions C) ((i,j),true)
    · exact hit
    refine ⟨last, UPForces.unit
      (D := Finset.univ.image (fun j : Fin n => ((i,j),true)))
      (Or.inl ⟨i,rfl⟩) (Finset.mem_image.mpr ⟨last,Finset.mem_univ _,rfl⟩) ?_⟩
    intro l hl hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨k, hk⟩ := full j (by intro e; subst j; exact hn rfl)
    have diff : i ≠ k := by intro e; subst k; exact hit ⟨j,hk⟩
    change UPForces _ _ ((i,j),false)
    refine UPForces.unit (D := {((i,j),false), ((k,j),false)})
      (Or.inr ⟨i,k,j,diff,rfl⟩) (by simp) ?_
    intro l hl hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rw [hl.resolve_left hn]
    exact hk
  choose f hf using each
  obtain ⟨i,k,diff,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using more)
  refine ⟨{((i,f i),false), ((k,f i),false)}, Or.inr ⟨i,k,f i,diff,rfl⟩, ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact hf i
  · rw [eq]
    exact hf k

/-- Twice the deficit from triangular width in the forced-chain case. -/
theorem automaticWidth (n k q : ℕ) (hq : 1 ≤ q) (h : q + k = n) :
    2*k + q*(q-1) ≤ n*(n-1) := by
  have h1 : q*(q-1) + q = q*q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  have h2 : n*(n-1) + n = n*n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  subst n
  nlinarith [Nat.mul_le_mul_left k hq, Nat.le_mul_self k]

/-- The early case has d forced rows followed by a blocked row and u
unused holes. Its doubled width is 2k + d(d-1) + 2u(d+1). -/
theorem earlyWidth (n k q d u : ℕ) (hu : 3 ≤ u) (hq : d + u = q) (h : q + k = n) :
    2*k + d*d + 2*u*(d+1) ≤ n*(n-1) + d := by
  have h1 := automaticWidth n k q (by omega) h
  have h2 : q*(q-1) + q = q*q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  subst q
  nlinarith [Nat.mul_le_mul_left u hu]

#print axioms Stable.excludes
#print axioms lastHole
#print axioms automaticWidth
#print axioms earlyWidth

end FirstClause
