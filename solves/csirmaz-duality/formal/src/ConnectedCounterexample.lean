import DiscreteCounterexample

/-! The access structures satisfy Csirmaz's convention that every
participant is important, meaning pivotal for some coalition. -/
namespace CsirmazAudit.Counterexample175
open Finset
open scoped Classical

def connectedAccess (auth : Finset Person → Prop) : Prop :=
  ∀ p : Person, ∃ S : Finset Person, ¬ auth S ∧ auth (insert p S)

theorem primal_connected : connectedAccess primalAccess := by
  intro p
  let contracted (A : Finset Person) := rank (insert p A) - 1
  have positive (A : Finset Person) : 1 ≤ rank (insert p A) := by
    rw [← rank_atom p]
    exact rank_mono (by simp)
  have zero : contracted ∅ = 0 := by simp [contracted, rank_atom]
  have unit (A : Finset Person) (j : Person) :
      contracted (insert j A) = contracted A ∨
        contracted (insert j A) = contracted A + 1 := by
    have h := rank_unit (insert p A) j
    rw [insert_comm j p] at h
    dsimp [contracted]
    have hA := positive A
    omega
  have dr (A B : Finset Person) (j : Person) (h : A ⊆ B) :
      contracted (insert j B) + contracted A ≤ contracted (insert j A) + contracted B := by
    have d := rank_dr (insert p A) (insert p B) j (insert_subset_insert p h)
    rw [insert_comm j p A, insert_comm j p B] at d
    change rank (insert p (insert j B)) - 1 + (rank (insert p A) - 1) ≤
      rank (insert p (insert j A)) - 1 + (rank (insert p B) - 1)
    have leftA := Nat.sub_add_cancel (positive A)
    have leftB := Nat.sub_add_cancel (positive (insert j B))
    have rightA := Nat.sub_add_cancel (positive (insert j A))
    have rightB := Nat.sub_add_cancel (positive B)
    omega
  have top : contracted univ = 88 := by simp [contracted, rank_full]
  obtain ⟨S, _, size, spans⟩ := rank_basis_exists contracted zero unit dr univ
  obtain ⟨B, incl, cardB, _⟩ := rank_basis_exists rank rank_empty rank_unit rank_dr S
  have bound := card_le_card incl
  rw [cardB, size, top] at bound
  rw [top] at spans
  change rank (insert p S) - 1 = 88 at spans
  exact ⟨S, by unfold primalAccess; omega, by unfold primalAccess; omega⟩

theorem dual_connected : connectedAccess dualAccess := by
  intro p
  obtain ⟨S, fail, pass⟩ := primal_connected p
  have absent : p ∉ S := by
    intro mem
    rw [insert_eq_of_mem mem] at pass
    exact fail pass
  refine ⟨(insert p S)ᶜ, ?_, ?_⟩
  · simpa [dualAccess, primalAccess] using pass
  · have complement : (insert p ((insert p S)ᶜ : Finset Person))ᶜ = S := by
      ext q
      by_cases equality : q = p
      · subst q
        simp [absent]
      · simp [equality]
    unfold dualAccess
    rw [complement]
    exact fail

theorem connected_counterexample :
    Fintype.card Person = 175 ∧ connectedAccess primalAccess ∧ connectedAccess dualAccess ∧
    IsGLB {c | discreteCost primalAccess c} 1 ∧
    (∀ c, discreteCost dualAccess c → 1926 / 1925 ≤ c) :=
  ⟨person_count, primal_connected, dual_connected, discrete_primal_glb,
    fun _ ↦ discrete_dual_lower⟩

#print axioms connected_counterexample
end CsirmazAudit.Counterexample175
