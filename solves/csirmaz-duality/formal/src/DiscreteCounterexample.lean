import DiscreteScheme
import FiniteCounterexample

/-! The same gap holds for arbitrary discrete laws of finite entropy.
Only the entropy inequalities are passed to the limit. Perfect recovery
and privacy are verified in the original law, without truncating them. -/
namespace CsirmazAudit.Counterexample175
open Finset Filter Topology
open scoped Classical

private theorem profile_empty (D : DiscreteObservations (Option Person))
    (fin : D.finiteEntropy) : D.profile ∅ = 0 := by
  have h := D.truncate_limit fin ∅
  have eq (F : Finset D.Row) : (D.truncate F).profile ∅ = 0 := (D.truncate F).profile_empty
  simp only [eq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem profile_mono (D : DiscreteObservations (Option Person))
    (fin : D.finiteEntropy) : Monotone D.profile := by
  intro A B sub
  exact le_of_tendsto_of_tendsto (D.truncate_limit fin A) (D.truncate_limit fin B)
    (Eventually.of_forall fun F ↦ (D.truncate F).profile_mono sub)

private theorem profile_submod (D : DiscreteObservations (Option Person))
    (fin : D.finiteEntropy) (A B : Finset (Option Person)) :
    D.profile (A ∪ B) + D.profile (A ∩ B) ≤ D.profile A + D.profile B := by
  exact le_of_tendsto_of_tendsto
    ((D.truncate_limit fin (A ∪ B)).add (D.truncate_limit fin (A ∩ B)))
    ((D.truncate_limit fin A).add (D.truncate_limit fin B))
    (Eventually.of_forall fun F ↦ (D.truncate F).profile_submod A B)

private theorem info_limit {T : Type} {l : Filter T} {h : T → ℕ → ℝ} {g : ℕ → ℝ}
    (lim : ∀ m, Tendsto (fun t ↦ h t m) l (𝓝 (g m))) (a b c : ℕ) :
    Tendsto (fun t ↦ info (h t) a b c) l (𝓝 (info g a b c)) :=
  (((lim (a ||| c)).add (lim (b ||| c))).sub (lim (a ||| b ||| c))).sub (lim c)

private theorem mmrv_limit {T : Type} {l : Filter T} {h : T → ℕ → ℝ} {g : ℕ → ℝ}
    (lim : ∀ m, Tendsto (fun t ↦ h t m) l (𝓝 (g m))) :
    Tendsto (fun t ↦ mmrv (h t)) l (𝓝 (mmrv g)) :=
  ((((((info_limit lim 1 2 4).add (info_limit lim 2 4 1)).add (info_limit lim 4 1 2)).add
    (info_limit lim 2 4 8)).add (info_limit lim 2 4 16)).add (info_limit lim 8 16 0)).sub
      (info_limit lim 2 4 0)

theorem discrete_mmrv_conditioned (D : DiscreteObservations (Option Person)) (fin : D.finiteEntropy) :
    0 ≤ mmrv (fun m ↦ D.profile (insert none (liftShares (blocks m))) - D.profile {none}) := by
  have ht (m : ℕ) := (D.truncate_limit fin (insert none (liftShares (blocks m)))).sub (D.truncate_limit fin {none})
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (mmrv_limit ht)
    (Eventually.of_forall fun F ↦ profile_mmrv_conditioned (D.truncate F))

def realizesEntropically (D : DiscreteObservations (Option Person))
    (auth : Finset Person → Prop) : Prop :=
  ∀ S, D.profile (insert none (liftShares S)) = D.profile (liftShares S) +
    if auth S then 0 else D.profile {none}

def discreteCost (auth : Finset Person → Prop) (cost : ℝ) : Prop :=
  ∃ D : DiscreteObservations (Option Person), D.finiteEntropy ∧ realizesEntropically D auth ∧
    0 < D.profile {none} ∧ ∀ p, D.profile {some p} ≤ cost * D.profile {none}

theorem discrete_dual_lower {cost : ℝ} (feasible : discreteCost dualAccess cost) :
    1926 / 1925 ≤ cost := by
  obtain ⟨D,fin,perfect,pos,bound⟩ := feasible
  let h (S : Finset (Option Person)) := D.profile S / D.profile {none}
  have zero : h ∅ = 0 := by simp [h,profile_empty D fin]
  have secret : h {none} = 1 := by simp [h,pos.ne']
  have mon : Monotone h := fun _ _ incl ↦ div_le_div_of_nonneg_right (profile_mono D fin incl) pos.le
  have sub (A B : Finset (Option Person)) : h (A ∪ B) + h (A ∩ B) ≤ h A + h B := by
    simp only [h, ← add_div]
    exact div_le_div_of_nonneg_right (profile_submod D fin A B) pos.le
  have access (A : Finset Person) : h (insert none (liftShares A)) = h (liftShares A) +
      if dualAccess A then 0 else 1 := by
    dsimp only [h]
    rw [perfect A]
    by_cases m : dualAccess A <;> simp [m,add_div,pos.ne']
  have limit (p : Person) : h {some p} ≤ 1 + (cost - 1) := by
    dsimp only [h]
    linarith [(div_le_iff₀ pos).mpr (bound p)]
  have mm : 0 ≤ mmrv (fun m ↦ h (insert none (liftShares (blocks m))) - h {none}) := by
    simp only [h, ← sub_div, mmrv_div]
    exact div_nonneg (discrete_mmrv_conditioned D fin) pos.le
  linarith [normalized_dual_bound h (cost - 1) zero secret mon sub access limit mm]

theorem discrete_primal_lower {cost : ℝ} (feasible : discreteCost primalAccess cost) : 1 ≤ cost := by
  obtain ⟨D,fin,perfect,pos,bound⟩ := feasible
  obtain ⟨A,p,fail,qual⟩ := pivotal
  let h := D.profile
  let A' := liftShares A
  have c₁ : h (insert none A') = h A' + h {none} := by
    have v := perfect A
    rwa [if_neg fail] at v
  have c₂ : h (insert none (insert (some p) A')) = h (insert (some p) A') := by
    have v := perfect (insert p A)
    rw [if_pos qual, add_zero] at v
    simpa only [A',liftShares_insert,h] using v
  have via : h (insert none A') ≤ h (insert none (insert (some p) A')) :=
    profile_mono D fin (insert_subset_insert _ (subset_insert _ _))
  rw [c₁,c₂] at via
  have dr := diminishingReturns (profile_mono D fin) (profile_submod D fin) ∅ A' (some p) (empty_subset _)
  change h (insert (some p) A') - h A' ≤ h {some p} - D.profile ∅ at dr
  rw [profile_empty D fin, sub_zero] at dr
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, mul_comm (D.profile {none}) cost]
  linarith [bound p]

theorem finite_cost_is_discrete {auth : Finset Person → Prop} {cost : ℝ}
    (h : finiteCost auth cost) : discreteCost auth cost := by
  obtain ⟨D,p,pos,bound⟩ := h
  refine ⟨D.observations.toDiscrete,D.observations.discrete_finiteEntropy,?_,?_,?_⟩
  · intro S
    simpa only [ObservationLaw.discrete_profile, D.observation_secret, liftShares] using D.observation_access p S
  · simpa only [ObservationLaw.discrete_profile, D.observation_secret] using pos
  · intro p
    simpa only [ObservationLaw.discrete_profile, D.observation_secret, D.observation_share] using bound p

theorem discrete_primal_glb : IsGLB {c | discreteCost primalAccess c} 1 := by
  constructor
  · exact fun _ h ↦ discrete_primal_lower h
  · intro b lower
    apply finite_primal_glb.2
    intro c feasible
    exact lower (finite_cost_is_discrete feasible)

theorem perfect_discrete_cost {auth : Finset Person → Prop} {cost : ℝ}
    (D : DiscreteObservations (Option Person)) (perfect : D.perfect auth)
    (finite : ∀ i, Summable (fun x ↦ Real.negMulLog (dmargin (D.coordinate i) D.law.mass x)))
    (pos : 0 < D.profile {none}) (bound : ∀ p, D.profile {some p} ≤ cost * D.profile {none}) :
    discreteCost auth cost :=
  ⟨D,D.finiteEntropy_of_coordinates finite,D.profile_access perfect finite,pos,bound⟩

theorem counterexample :
    Fintype.card Person = 175 ∧ IsGLB {c | discreteCost primalAccess c} 1 ∧
    (∀ c, discreteCost dualAccess c → 1926 / 1925 ≤ c) :=
  ⟨person_count,discrete_primal_glb,fun _ ↦ discrete_dual_lower⟩

theorem primal_access_monotone : Monotone primalAccess := by
  intro A B incl qualify
  have bound := rank_mono (subset_univ B)
  have lower := rank_mono incl
  rw [rank_full] at bound
  change rank A = 89 at qualify
  change rank B = 89
  omega

theorem dual_access_monotone : Monotone dualAccess := by
  intro A B incl notFull full
  change rank Aᶜ ≠ 89 at notFull
  change rank Bᶜ = 89 at full
  have subset : Bᶜ ⊆ Aᶜ := fun p hp ↦ mem_compl.mpr (fun h ↦ mem_compl.mp hp (incl h))
  have le := rank_mono subset
  have cap := rank_mono (subset_univ Aᶜ)
  rw [rank_full] at cap
  apply notFull
  omega

theorem proper_access_pair :
    ¬ primalAccess ∅ ∧ primalAccess univ ∧ ¬ dualAccess ∅ ∧ dualAccess univ := by
  simp [primalAccess, dualAccess, rank_empty, rank_full]

theorem complexity_differs :
    ¬ ∃ c : ℝ, IsGLB {x | discreteCost primalAccess x} c ∧
      IsGLB {x | discreteCost dualAccess x} c := by
  rintro ⟨c,primal,dual⟩
  have first := discrete_primal_glb.2 primal.1
  have lower : (1926 / 1925 : ℝ) ∈ lowerBounds {x | discreteCost dualAccess x} :=
    fun _ h ↦ discrete_dual_lower h
  have last := dual.2 lower
  norm_num at first last
  linarith

#print axioms counterexample
#print axioms complexity_differs
#print axioms perfect_discrete_cost
end CsirmazAudit.Counterexample175
