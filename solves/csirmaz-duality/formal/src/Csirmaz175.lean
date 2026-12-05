import DualGap
import Review
import FreeExpansion
import EmpiricalApprox

/-! The integer rank function for the exact 175-participant candidate.
Table 2 supplies 32 values on group subsets. The free-expansion formula
extends it to every coalition without enumerating 2^175 subsets. -/
namespace CsirmazAudit.Counterexample175
open CsirmazAudit

def mask (S : Finset (Fin 5)) : ℕ := ∑ i ∈ S, 2^i.val

def baseRank (S : Finset (Fin 5)) : ℕ := (table (mask S)).toNat

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem baseRank_mono : Monotone baseRank := by
  intro A B h
  have valid : ∀ A B : Finset (Fin 5), A ⊆ B → baseRank A ≤ baseRank B := by
    decide
  exact valid A B h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem baseRank_submod : ∀ A B, baseRank (A ∩ B) + baseRank (A ∪ B) ≤ baseRank A + baseRank B := by
  decide

theorem baseRank_zero : baseRank ∅ = 0 := by decide
theorem baseRank_full : baseRank Finset.univ = 89 := by decide
theorem group_nonempty : ∀ i : Fin 5, 0 < baseRank {i} := by decide

abbrev Person := Σ i : Fin 5, Fin (baseRank {i})

theorem person_count : Fintype.card Person = 175 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

noncomputable def rank : Finset Person → ℕ := expansionRank Sigma.fst baseRank

theorem rank_full : rank Finset.univ = 89 := by
  simpa [baseRank_full, rank] using expansionRank_complete baseRank baseRank_mono baseRank_submod Finset.univ

theorem rank_empty : rank ∅ = 0 := expansionRank_empty Sigma.fst baseRank baseRank_zero

theorem rank_atom (i : Person) : rank {i} = 1 :=
  expansionRank_singleton Sigma.fst baseRank baseRank_zero baseRank_mono group_nonempty i

theorem rank_mono : Monotone rank := expansionRank_mono Sigma.fst baseRank

theorem rank_unit (S : Finset Person) (i : Person) :
    rank (insert i S) = rank S ∨ rank (insert i S) = rank S + 1 :=
  expansionRank_unit Sigma.fst baseRank S i

theorem rank_dr (A B : Finset Person) (i : Person) (incl : A ⊆ B) :
    rank (insert i B) + rank A ≤ rank (insert i A) + rank B :=
  expansionRank_dr Sigma.fst baseRank baseRank_submod A B i incl

theorem rank_full_basis : ∃ B, B.card = 89 ∧ rank B = 89 := by
  obtain ⟨B, _, count, r⟩ := rank_basis_exists rank rank_empty rank_unit rank_dr Finset.univ
  rw [rank_full] at count r
  exact ⟨B, count, r⟩

def groups (A : ℕ) : Finset (Fin 5) := Finset.univ.filter fun i ↦ A.testBit i.val
def blocks (A : ℕ) : Finset Person := Finset.univ.filter fun x ↦ x.1 ∈ groups A

theorem block_rank : ∀ A < 32, (rank (blocks A) : ℤ) = table A := by
  intro A lt
  have check : ∀ A : Fin 32, (baseRank (groups A) : ℤ) = table A := by decide
  rw [show rank (blocks A) = baseRank (groups A) from
    expansionRank_complete baseRank baseRank_mono baseRank_submod (groups A)]
  exact check ⟨A,lt⟩

/-- All matroid and numerical hypotheses in the abstract dual bound have
now been instantiated. The remaining hypotheses describe the normalized
entropy of a perfect scheme for the dual access structure. -/
theorem dual_bound (g gs : Finset Person → ℝ) (δ : ℝ)
    (gz : g ∅ = 0)
    (mon : Monotone g) (withSecret : ∀ A, g A ≤ gs A)
    (access : ∀ A, gs A = g A + if rank A = 89 then 0 else 1)
    (dg : ∀ A B i, A ⊆ B → g (insert i B) - g B ≤ g (insert i A) - g A)
    (ds : ∀ A B i, A ⊆ B → gs (insert i B) - gs B ≤ gs (insert i A) - gs A)
    (ms : Monotone gs) (share : ∀ A i, g (insert i A) ≤ g A + (1 + δ))
    (w : Fin 5 → ℝ) (offset : ℝ)
    (conditional_mmrv : 0 ≤ mmrv (fun A => g (blocks (31-A)) - offset + blockSum w A)) :
    1 + 1 / 1925 ≤ 1 + δ :=
  dual_lower_bound Person person_count rank g gs 89 δ rank_empty gz rank_atom
    rank_mono rank_full rank_unit rank_dr rank_full_basis
    mon withSecret access dg ds ms share blocks block_rank w offset conditional_mmrv

theorem rank_approximations (h : FiniteLawRankApproximable rank) :
    RankApproximable rank :=
  rank_approximation_of_laws rank h

#print axioms rank_full
#print axioms block_rank
#print axioms dual_bound
end CsirmazAudit.Counterexample175
