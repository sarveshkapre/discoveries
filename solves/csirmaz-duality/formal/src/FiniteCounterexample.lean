import PrimalCertificate
import SchemeProfiles
import DualEntropyBridge

/-! End-to-end comparison of the perfect finite scheme costs for the
explicit primal and dual access structures. -/
namespace CsirmazAudit.Counterexample175
open Finset

theorem mmrv_div (h : ℕ → ℝ) (a : ℝ) :
    mmrv (fun m ↦ h m / a) = mmrv h / a := by
  simp only [mmrv,info,add_div,sub_div]

theorem mmrv_average {I : Type} [Fintype I] (w : I → ℝ) (h : I → ℕ → ℝ) :
    mmrv (fun m ↦ ∑ c, w c * h c m) = ∑ c, w c * mmrv (h c) := by
  simp only [mmrv,info,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem profile_mmrv_conditioned (D : ObservationLaw (Option Person)) :
    0 ≤ mmrv (fun m ↦ D.profile (insert none (liftShares (blocks m))) -
      D.profile {none}) := by
  let Q (c : D.Alphabet none) := ((D.condition none c).reindex (some : Person → Option Person)).group
    (Sigma.fst : Person → Fin 5)
  have q (c : D.Alphabet none) (m : ℕ) : (Q c).profile (groups m) =
      (D.condition none c).profile (liftShares (blocks m)) := by
    dsimp only [Q]
    rw [ObservationLaw.profile_group, ObservationLaw.profile_reindex]
    rfl
  have f (m : ℕ) : D.profile (insert none (liftShares (blocks m))) -
      D.profile {none} = ∑ c : D.Alphabet none,
        margin (D.coordinate none) D.law.prob c * (Q c).profile (groups m) := by
    simp only [q, ObservationLaw.profile_chain]
  rw [show (fun m ↦ D.profile (insert none (liftShares (blocks m))) -
    D.profile {none}) = _ from funext f, mmrv_average]
  exact Finset.sum_nonneg (fun c _ ↦ mul_nonneg ((pushLaw (D.coordinate none) D.law).nonneg c)
    (mmrv_profile (Q c)))

theorem finite_dual_certificate (D : FiniteScheme Person) (perfect : D.perfect dualAccess)
    (pos : 0 < D.secretEntropy) (cost : ℝ) (share : ∀ p, D.shareEntropy p ≤ cost * D.secretEntropy) :
    1 + 1 / 1925 ≤ cost := by
  classical
  let h (S : Finset (Option Person)) := D.observations.profile S / D.secretEntropy
  have zero : h ∅ = 0 := by simp [h, ObservationLaw.profile_empty]
  have secret : h {none} = 1 := by simp [h, D.observation_secret, pos.ne']
  have mon : Monotone h := fun _ _ incl ↦
    div_le_div_of_nonneg_right (D.observations.profile_mono incl) pos.le
  have sub (A B : Finset (Option Person)) : h (A ∪ B) + h (A ∩ B) ≤ h A + h B := by
    simp only [h, ← add_div]
    exact div_le_div_of_nonneg_right (D.observations.profile_submod A B) pos.le
  have access (A : Finset Person) : h (insert none (liftShares A)) = h (liftShares A) +
      if dualAccess A then 0 else 1 := by
    simp only [h,liftShares,D.observation_access perfect]
    by_cases m : dualAccess A <;> simp [m,add_div,pos.ne']
  have limit (p : Person) : h {some p} ≤ 1 + (cost - 1) := by
    dsimp only [h]
    rw [D.observation_share]
    linarith [(div_le_iff₀ pos).mpr (share p)]
  have mm : 0 ≤ mmrv (fun m ↦ h (insert none (liftShares (blocks m))) - h {none}) := by
    simp only [h, ← sub_div, mmrv_div]
    exact div_nonneg (profile_mmrv_conditioned D.observations) pos.le
  linarith [normalized_dual_bound h (cost - 1) zero secret mon sub access limit mm]

def primalAccess (S : Finset Person) : Prop := rank S = 89

def finiteCost (auth : Finset Person → Prop) (cost : ℝ) : Prop :=
  ∃ D : FiniteScheme Person, D.perfect auth ∧
    0 < D.secretEntropy ∧ ∀ p, D.shareEntropy p ≤ cost * D.secretEntropy

theorem pivotal : ∃ (S : Finset Person) (p : Person), ¬ primalAccess S ∧ primalAccess (insert p S) := by
  have found (T : Finset Person) (auth : primalAccess T) :
      ∃ (S : Finset Person) (p : Person), ¬ primalAccess S ∧ primalAccess (insert p S) := by
    induction T using Finset.induction_on with
    | empty => simp [primalAccess, rank_empty] at auth
    | @insert p T _ ih =>
      by_cases h : primalAccess T
      · exact ih h
      · exact ⟨T,p,h,auth⟩
  exact found univ rank_full

theorem finite_primal_lower {cost : ℝ} (feasible : finiteCost primalAccess cost) : 1 ≤ cost := by
  classical
  obtain ⟨D,perfect,pos,bound⟩ := feasible
  obtain ⟨A,p,fail,qual⟩ := pivotal
  let h := D.observations.profile
  let A' := liftShares A
  have c₁ : h (insert none A') = h A' + D.secretEntropy := by
    have v := D.observation_access perfect A
    rwa [if_neg fail] at v
  have c₂ : h (insert none (insert (some p) A')) = h (insert (some p) A') := by
    have v := D.observation_access perfect (insert p A) 
    rw [if_pos qual, add_zero] at v
    simpa only [A', liftShares, Finset.image_insert, h] using v
  have via : h (insert none A') ≤ h (insert none (insert (some p) A')) :=
    D.observations.profile_mono (Finset.insert_subset_insert _ (subset_insert _ _))
  rw [c₁,c₂] at via
  have dr := diminishingReturns D.observations.profile_mono D.observations.profile_submod
    ∅ A' (some p) (empty_subset _)
  change h (insert (some p) A') - h A' ≤ h {some p} - h ∅ at dr
  have zero : h ∅ = 0 := D.observations.profile_empty
  have hp : h {some p} = D.shareEntropy p := D.observation_share p
  rw [zero, sub_zero, hp] at dr
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, mul_comm D.secretEntropy cost]
  linarith [bound p]

theorem finite_primal_glb : IsGLB {c | finiteCost primalAccess c} 1 := by
  constructor
  · exact fun _ feasible ↦ finite_primal_lower feasible
  · intro b lower
    by_contra! larger
    let η := (b - 1) / 2
    have pos : 0 < η := by dsimp [η]; linarith
    have estimate := lower (show 1 + η ∈ {c | finiteCost primalAccess c} from primal_certificate η pos)
    dsimp [η] at estimate
    linarith

theorem finite_counterexample :
    Fintype.card Person = 175 ∧ IsGLB {c | finiteCost primalAccess c} 1 ∧
    (∀ c, finiteCost dualAccess c → 1926 / 1925 ≤ c) := by
  refine ⟨person_count, finite_primal_glb, fun c ⟨D,p,s,b⟩ ↦ ?_⟩
  linarith [finite_dual_certificate D p s c b]

#print axioms finite_counterexample
end CsirmazAudit.Counterexample175
