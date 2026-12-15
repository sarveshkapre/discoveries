import Spikes
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


open Node Filter Topology
variable [Fintype α]

lemma unchanged_delta (k : α → α → α) (r : α) :
    (∑ z, signSum k r (fun a => modified a (.inl z))) =
      ∑ z, signSum k r (fun a => witness a z) := by
  apply sum_congr rfl
  intro z _
  have h : delta k (fun a => modified a (.inl z)) = delta k (fun a => witness a z) := by
    funext i j
    cases z with
    | inl l => rfl
    | inr S =>
      have hs : insert j ({i,k i j} : Finset α) = insert i {j,k i j} := Finset.insert_comm _ _ _
      have hg : Good (i,j,k i j) ↔ Good (j,i,k i j) := by simp [Good]; grind
      simp only [delta, modified, Sum.elim_inl, Sum.elim_inr, hs, witness]
      by_cases hu : Good (i,j,k i j)
      · simp [hu,hg.mp hu,extra,node,supp,hs]
        by_cases hs' : S = ({i,j,k i j} : Finset α) <;> simp [hs']
      · simp [hu,mt hg.mpr hu]
  simp only [signSum,h]

lemma threshold (n : ℝ) (hn : 0 ≤ n) :
    n * (n - 1) * (1+t)^2 / 2 + (-n^2/4 + 9*n/8) ≤
      (4+t) * (n^2/2) := by
  have he : (1+t)^2 = 3+2*t := by linarith [t_sq]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left t_le (sq_nonneg n),
    mul_le_mul_of_nonneg_left t_lo hn,hn]

theorem passes {k : α → α → α} (hk : validThird k) (r : α) :
    (∑ z, signSum k r (fun a => modified a z)) ≤ (4+t) * ((Fintype.card α : ℝ)^2 / 2) := by
  rw [Fintype.sum_sum_type,unchanged_delta k r,vector_sum hk r]
  exact (add_le_add le_rfl (total_charge k r)).trans (threshold _ (Nat.cast_nonneg _))

def constrained (α : Type) [DecidableEq α] [Fintype α] : Set ℝ :=
  {x | ∃ (β : Type) (_ : Fintype β) (v : Word α → β → ℝ) (L : ℝ),
    Feasible v L ∧ x = score v L ∧
    ∀ k, validThird k → ∀ r,
      (∑ z, signSum k r (fun a => v a z)) ≤ L * ((Fintype.card α : ℝ)^2/2)}

def stronger (n : ℕ) := sSup (constrained (Fin n))

theorem squeeze {n : ℕ} (hn : 4 ≤ n) :
    bound ≤ stronger n ∧ stronger n ≤ optimum n := by
  have hn' : 4 ≤ Fintype.card (Fin n) := by simpa
  have h : bound ∈ constrained (Fin n) :=
    ⟨_, inferInstanceAs (Fintype ((Fin n ⊕ Finset (Fin n)) ⊕ Word (Fin n))),
      modified,4+t,modified_feasible,(modified_score hn').symm,fun _ hk _ => passes hk _⟩
  have sub : constrained (Fin n) ⊆ values (Fin n) := by
    rintro _ ⟨β,i,v,L,hv,rfl,_⟩
    exact ⟨β,i,v,L,hv,rfl⟩
  have hb : BddAbove (values (Fin n)) := by
    refine ⟨bound + (2+s)^2 / (2 * R * ((n:ℝ) - 3)), ?_⟩
    rintro _ ⟨β,i,v,L,hv,rfl⟩
    simpa using finite_bound hn' hv
  exact ⟨le_csSup (hb.mono sub) h, csSup_le_csSup hb ⟨_,h⟩ sub⟩

theorem same_limit : Tendsto stronger atTop (𝓝 ((5 + 4 * Real.sqrt 2) / 14)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=bound)) asymptotic
    ((eventually_ge_atTop 4).mono fun _ h => (squeeze h).1)
    ((eventually_ge_atTop 4).mono fun _ h => (squeeze h).2)

#print axioms passes
#print axioms squeeze
#print axioms same_limit

end SDP

end
end NestedCut.Four
