import RankStability
import Mathlib.Order.Lattice.Nat

/-! The finite rank axioms for the free expansion of an integer-valued
polymatroid. Counts are expressed as sums of membership indicators. -/
namespace CsirmazAudit
open Finset

variable {P G : Type} [Fintype P] [DecidableEq P] [DecidableEq G]

def outside (color : P → G) (A : Finset P) (J : Finset G) : ℕ :=
  ∑ x : P, if x ∈ A ∧ color x ∉ J then 1 else 0

noncomputable def expansionRank (color : P → G) (p : Finset G → ℕ) (A : Finset P) : ℕ :=
  sInf (Set.range fun J ↦ p J + outside color A J)

theorem expansionRank_le (color : P → G) (p : Finset G → ℕ) (A : Finset P) (J : Finset G) :
    expansionRank color p A ≤ p J + outside color A J :=
  Nat.sInf_le (Set.mem_range_self J)

theorem expansionRank_attained (color : P → G) (p : Finset G → ℕ) (A : Finset P) :
    ∃ J, p J + outside color A J = expansionRank color p A :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem expansionRank_mono (color : P → G) (p : Finset G → ℕ) :
    Monotone (expansionRank color p) := by
  intro A B hab
  obtain ⟨J, hj⟩ := expansionRank_attained color p B
  rw [← hj]
  apply (expansionRank_le color p A J).trans
  apply Nat.add_le_add_left
  unfold outside
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases hx : x ∈ A ∧ color x ∉ J
  · simp [hx, hab hx.1]
  · simp [hx]

theorem expansionRank_empty (color : P → G) (p : Finset G → ℕ) (zero : p ∅ = 0) :
    expansionRank color p ∅ = 0 := by
  have h := expansionRank_le color p ∅ ∅
  simpa [zero, outside] using h

theorem expansionRank_unit (color : P → G) (p : Finset G → ℕ) (A : Finset P) (x : P) :
    expansionRank color p (insert x A) = expansionRank color p A ∨
      expansionRank color p (insert x A) = expansionRank color p A + 1 := by
  have lo := expansionRank_mono color p (Finset.subset_insert x A)
  obtain ⟨J,hJ⟩ := expansionRank_attained color p A
  have hi := expansionRank_le color p (insert x A) J
  have ct : outside color (insert x A) J ≤ outside color A J + 1 := by
    unfold outside
    calc
      _ ≤ ∑ y : P, ((if y ∈ A ∧ color y ∉ J then 1 else 0) + (if y = x then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases e : y = x
        · subst y
          by_cases a : x ∈ A <;> by_cases b : color x ∈ J <;> simp [a,b]
        · by_cases a : y ∈ A <;> by_cases b : color y ∈ J <;> simp [e,a,b]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  omega

theorem expansionRank_submodular (color : P → G) (p : Finset G → ℕ)
    (submod : ∀ J K, p (J ∩ K) + p (J ∪ K) ≤ p J + p K)
    (A B : Finset P) :
    expansionRank color p (A ∩ B) + expansionRank color p (A ∪ B) ≤
      expansionRank color p A + expansionRank color p B := by
  classical
  obtain ⟨J, hJ⟩ := expansionRank_attained color p A
  obtain ⟨K, hK⟩ := expansionRank_attained color p B
  have h₁ := expansionRank_le color p (A ∩ B) (J ∩ K)
  have h₂ := expansionRank_le color p (A ∪ B) (J ∪ K)
  have h₃ := submod J K
  have outside_sub : outside color (A ∩ B) (J ∩ K) + outside color (A ∪ B) (J ∪ K) ≤
      outside color A J + outside color B K := by
    unfold outside
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;>
      by_cases j : color x ∈ J <;> by_cases k : color x ∈ K <;> simp [a,b,j,k]
  omega

theorem expansionRank_singleton (color : P → G) (p : Finset G → ℕ)
    (zero : p ∅ = 0) (mon : Monotone p) (positive : ∀ g, 0 < p {g}) (x : P) :
    expansionRank color p {x} = 1 := by
  have upp := expansionRank_unit color p ∅ x
  rw [expansionRank_empty color p zero] at upp
  obtain ⟨J,hJ⟩ := expansionRank_attained color p {x}
  have lop : 1 ≤ p J + outside color ({x} : Finset P) J := by
    by_cases h : color x ∈ J
    · exact (positive (color x)).trans_le ((mon (Finset.singleton_subset_iff.mpr h)).trans (Nat.le_add_right _ _))
    · have count : outside color ({x} : Finset P) J = 1 := by
        unfold outside
        rw [Finset.sum_eq_single x]
        · simp [h]
        · intro y _ ne
          simp [ne]
        · simp
      omega
  simp at upp
  omega

theorem expansionRank_dr (color : P → G) (p : Finset G → ℕ)
    (submod : ∀ J K, p (J ∩ K) + p (J ∪ K) ≤ p J + p K)
    (A B : Finset P) (x : P) (incl : A ⊆ B) :
    expansionRank color p (insert x B) + expansionRank color p A ≤
      expansionRank color p (insert x A) + expansionRank color p B := by
  by_cases hx : x ∈ B
  · rw [Finset.insert_eq_of_mem hx]
    have step := expansionRank_mono color p (Finset.subset_insert x A)
    omega
  · have intersect : insert x A ∩ B = A := by
      ext y
      by_cases h : y = x
      · subst y
        simpa [hx] using (show x ∉ A from fun h ↦ hx (incl h))
      · simp [h]
        exact fun z ↦ incl z
    have union : insert x A ∪ B = insert x B := by
      rw [Finset.insert_union, Finset.union_eq_right.mpr incl]
    have sub := expansionRank_submodular color p submod (insert x A) B
    rw [intersect, union] at sub
    omega

omit [Fintype P] in
theorem rank_basis_exists (r : Finset P → ℕ)
    (zero : r ∅ = 0)
    (unit : ∀ A i, r (insert i A) = r A ∨ r (insert i A) = r A + 1)
    (dr : ∀ A B i, A ⊆ B → r (insert i B) + r A ≤ r (insert i A) + r B)
    (D : Finset P) :
    ∃ B, B ⊆ D ∧ B.card = r D ∧ r B = r D := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp [zero], rfl⟩
  | @insert i D hi ih =>
    obtain ⟨B, hB, hbc, hbr⟩ := ih
    rcases unit D i with stay | gain
    · exact ⟨B, hB.trans (Finset.subset_insert _ _), stay.symm ▸ hbc, stay.symm ▸ hbr⟩
    · have ib : i ∉ B := fun ib ↦ hi (hB ib)
      have grow := dr B D i hB
      have inc := unit B i
      refine ⟨insert i B, ?_, ?_, by omega⟩
      · exact Finset.insert_subset (Finset.mem_insert_self _ _) (hB.trans (Finset.subset_insert _ _))
      · rw [Finset.card_insert_of_notMem ib, hbc, gain]

private theorem polymatroid_group_bound (p : Finset G → ℕ) (mon : Monotone p)
    (submod : ∀ J K, p (J ∩ K) + p (J ∪ K) ≤ p J + p K) (J K : Finset G) :
    p K ≤ p J + ∑ i ∈ K \ J, p {i} := by
  classical
  have h (D : Finset G) : p (J ∪ D) ≤ p J + ∑ i ∈ D, p {i} := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert x D hx ih =>
      have step := submod (J ∪ D) {x}
      rw [Finset.union_singleton] at step
      rw [Finset.union_insert, Finset.sum_insert hx]
      omega
  have incl : K ⊆ J ∪ (K \ J) := by
    intro i hi
    by_cases h : i ∈ J
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  exact (mon incl).trans (h _)

theorem expansionRank_complete {G : Type} [Fintype G] [DecidableEq G]
    (p : Finset G → ℕ) (mon : Monotone p)
    (submod : ∀ J K, p (J ∩ K) + p (J ∪ K) ≤ p J + p K) (S : Finset G) :
    expansionRank (P := Σ i : G, Fin (p {i})) Sigma.fst p
      (Finset.univ.filter (fun x ↦ x.1 ∈ S)) = p S := by
  classical
  let block : Finset (Σ i : G, Fin (p {i})) := Finset.univ.filter (fun x ↦ x.1 ∈ S)
  have count (J : Finset G) : outside Sigma.fst block J = ∑ i ∈ S \ J, p {i} := by
    unfold outside
    rw [Fintype.sum_sigma]
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    have filter : Finset.univ.filter (fun i ↦ i ∈ S ∧ i ∉ J) = S \ J := by
      ext i
      simp
    rw [← filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S ∧ i ∉ J <;> simp [h]
  apply le_antisymm
  · simpa [count] using expansionRank_le Sigma.fst p block S
  · obtain ⟨J, eq⟩ := expansionRank_attained Sigma.fst p block
    rw [← eq, count]
    exact polymatroid_group_bound p mon submod J S

#print axioms expansionRank_submodular
#print axioms expansionRank_singleton
#print axioms expansionRank_dr
#print axioms rank_basis_exists
#print axioms expansionRank_complete
end CsirmazAudit
