import Mathlib

/-! A sign-change certificate with disjoint, ordered open brackets.
    Multiplicity is controlled through the full multiset of roots. -/
namespace AlternatingGaps
open Polynomial Finset

structure Grid (P : ℝ[X]) (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  nonzero : P ≠ 0
  deg : P.natDegree = n
  nonneg : ∀ i, 0 ≤ lower i
  interval : ∀ i, lower i < upper i
  order : ∀ i j, i < j → upper i ≤ lower j
  signs : ∀ i, P.eval (lower i) * P.eval (upper i) < 0

def Accounts (P : ℝ[X]) {n : ℕ} (v : Fin n → ℝ) : Prop :=
  StrictMono v ∧ (∀ i, 0 < v i) ∧ P.roots.Nodup ∧
  P.roots.card = n ∧ (∀ t, P.IsRoot t ↔ ∃ i, v i = t)

theorem all_roots {P : ℝ[X]} {n : ℕ} (g : Grid P n) :
    ∃ v : Fin n → ℝ, Accounts P v ∧ ∀ i, g.lower i < v i ∧ v i < g.upper i := by
  classical
  have each (i : Fin n) : ∃ t, t ∈ Set.Ioo (g.lower i) (g.upper i) ∧ P.eval t = 0 := by
    rcases (mul_neg_iff.mp (g.signs i)) with ⟨h,k⟩|⟨h,k⟩
    · exact intermediate_value_Ioo' (g.interval i).le P.continuous.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (P.eval (g.upper i)) (P.eval (g.lower i)) from ⟨k,h⟩)
    · exact intermediate_value_Ioo (g.interval i).le P.continuous.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (P.eval (g.lower i)) (P.eval (g.upper i)) from ⟨h,k⟩)
  choose v hv ev using each
  have inc : StrictMono v := by
    intro i j ij
    exact (hv i).2.trans ((g.order i j ij).trans_lt (hv j).1)
  have lower : (univ.image v).card = n := by
    rw [card_image_of_injective univ inc.injective, card_univ, Fintype.card_fin]
  have sub : univ.image v ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots g.nonzero).mpr (ev i))
  have cnt : P.roots.card ≤ n := P.card_roots'.trans_eq g.deg
  have e : univ.image v = P.roots.toFinset := by
    exact eq_of_subset_of_card_le sub ((P.roots.toFinset_card_le.trans cnt).trans_eq lower.symm)
  rw [e] at lower
  have count : P.roots.card = n := le_antisymm cnt (lower.ge.trans P.roots.toFinset_card_le)
  have simple := Multiset.toFinset_card_eq_card_iff_nodup.mp (lower.trans count.symm)
  refine ⟨v,⟨inc,(fun i => (g.nonneg i).trans_lt (hv i).1),simple,count,?_⟩,hv⟩
  intro x
  rw [← Polynomial.mem_roots g.nonzero, ← Multiset.mem_toFinset, ← e]
  simp

theorem interlace {P Q : ℝ[X]} {n : ℕ} (p : Grid P n) (q : Grid Q (n+1))
    (between : ∀ i : Fin n, q.upper i.castSucc ≤ p.lower i ∧ p.upper i ≤ q.lower i.succ) :
    ∃ v : Fin n → ℝ, ∃ w : Fin (n+1) → ℝ, Accounts P v ∧ Accounts Q w ∧
    ∀ i : Fin n, w i.castSucc < v i ∧ v i < w i.succ := by
  obtain ⟨v,av,hv⟩ := all_roots p
  obtain ⟨w,aw,hw⟩ := all_roots q
  refine ⟨v,w,av,aw,fun i => ⟨?_,?_⟩⟩
  · exact (hw i.castSucc).2.trans ((between i).1.trans_lt (hv i).1)
  · exact (hv i).2.trans ((between i).2.trans_lt (hw i.succ).1)

#print axioms all_roots
#print axioms interlace
end AlternatingGaps
