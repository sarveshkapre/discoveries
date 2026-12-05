import ConnectedCounterexample

/- A separate referee check. Values are attained maxima of single-share entropy
ratios for operationally perfect discrete distributions. -/
namespace CsirmazAudit.Referee
open Finset Counterexample175
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

private def readView (D : FiniteScheme Person) (S : Finset Person)
    (v : (i : liftShares S) → D.observations.Alphabet i.val) (p : S) : D.Alphabet p.val :=
  v ⟨some p.val, (mem_liftShares S p.val).2 p.property⟩

private theorem readView_injective (D : FiniteScheme Person) (S : Finset Person) :
    Function.Injective (readView D S) := by
  intro v w h
  funext ⟨i, hi⟩
  cases i with
  | none => exact False.elim (none_notMem_liftShares S hi)
  | some p => exact congrFun h ⟨p, (mem_liftShares S p).1 hi⟩

private theorem sameEvent {R A B : Type} [Fintype R] [DecidableEq B]
    (w : R → ℝ) (f : R → A) (g : R → B) (a : A) (b : B)
    (h : ∀ r, f r = a ↔ g r = b) :
    dmargin f w a = margin g w b := by
  unfold dmargin margin
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  by_cases m : f r = a
  · rw [if_pos m, if_pos ((h r).1 m)]
  · rw [if_neg m, if_neg (fun n ↦ m ((h r).2 n))]

private theorem finite_operational (D : FiniteScheme Person) {auth : Finset Person → Prop}
    (h : D.perfect auth) : D.observations.toDiscrete.perfect auth := by
  constructor
  · intro S hS
    obtain ⟨dec, works⟩ := h.2.1 S hS
    exact ⟨dec ∘ readView D S, fun r hr ↦ works r hr⟩
  · intro S hS v s
    let X := D.observations.toDiscrete
    have view_eq (r : D.Outcome) :
        X.view (liftShares S) r = v ↔ D.observe S r = readView D S v :=
      (readView_injective D S).eq_iff.symm
    have joint : dmargin (fun r ↦ (X.view (liftShares S) r, X.coordinate none r))
        X.law.mass (v,s) = margin (fun r ↦ (D.secret r,D.observe S r)) D.law.prob (s,readView D S v) := by
      apply sameEvent D.law.prob
      intro r
      change (X.view (liftShares S) r, D.secret r) = (v,s) ↔
        (D.secret r, D.observe S r) = (s,readView D S v)
      exact ⟨fun e ↦ Prod.ext (congrArg Prod.snd e) ((view_eq r).1 (congrArg Prod.fst e)),
             fun e ↦ Prod.ext ((view_eq r).2 (congrArg Prod.snd e)) (congrArg Prod.fst e)⟩
    have view_m : dmargin (X.view (liftShares S)) X.law.mass v =
        margin (D.observe S) D.law.prob (readView D S v) :=
      sameEvent D.law.prob _ _ _ _ view_eq
    have sec_m : dmargin (X.coordinate none) X.law.mass s = margin D.secret D.law.prob s :=
      sameEvent D.law.prob D.secret D.secret s s (fun _ ↦ Iff.rfl)
    change _ = dmargin (X.view (liftShares S)) X.law.mass v * dmargin (X.coordinate none) X.law.mass s
    rw [joint, view_m, sec_m, h.2.2 S hS s (readView D S v), mul_comm]

private theorem people : (univ : Finset Person).Nonempty :=
  ⟨⟨0, ⟨0, group_nonempty 0⟩⟩, mem_univ _⟩

def maximumRatio (D : DiscreteObservations (Option Person)) : ℝ :=
  univ.sup' people (fun p ↦ D.profile {some p} / D.profile {none})

def actualCosts (auth : Finset Person → Prop) : Set ℝ :=
  {c | ∃ D : DiscreteObservations (Option Person), D.perfect auth ∧
    (∀ i, Summable (fun x ↦ Real.negMulLog (dmargin (D.coordinate i) D.law.mass x))) ∧
    0 < D.profile {none} ∧ c = maximumRatio D}

theorem actual_nonempty_of_finite (D : FiniteScheme Person) {auth : Finset Person → Prop}
    (perfect : D.perfect auth) (pos : 0 < D.secretEntropy) : (actualCosts auth).Nonempty := by
  let X := D.observations.toDiscrete
  refine ⟨maximumRatio X, X, finite_operational D perfect, ?_, ?_, rfl⟩
  · intro i
    let : Fintype (X.Alphabet i) := D.observations.finiteAlphabet i
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · change 0 < D.observations.toDiscrete.profile {none}
    rw [ObservationLaw.discrete_profile, D.observation_secret]
    exact pos

private theorem actual_implies_feasible {auth : Finset Person → Prop} {c : ℝ}
    (hc : c ∈ actualCosts auth) : discreteCost auth c := by
  rcases hc with ⟨D, perfect, finite, hp, rfl⟩
  apply perfect_discrete_cost D perfect finite hp
  intro p
  exact (div_le_iff₀ hp).mp (le_sup' (fun p ↦ D.profile {some p} / D.profile {none}) (mem_univ p))

private theorem near_one (η : ℝ) (posη : 0 < η) :
    ∃ q ∈ actualCosts primalAccess, q ≤ 1 + η := by
  obtain ⟨D, perfect, pos, bound⟩ := primal_certificate η posη
  let X := D.observations.toDiscrete
  have hs : X.profile {none} = D.secretEntropy := by
    rw [ObservationLaw.discrete_profile, D.observation_secret]
  have hshare (p : Person) : X.profile {some p} = D.shareEntropy p := by
    rw [ObservationLaw.discrete_profile, D.observation_share]
  refine ⟨maximumRatio X, ⟨X, finite_operational D perfect, ?_, hs.symm ▸ pos, rfl⟩, ?_⟩
  · intro i
    let : Fintype (X.Alphabet i) := D.observations.finiteAlphabet i
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · apply sup'_le
    intro p _
    rw [hs, hshare]
    exact (div_le_iff₀ pos).2 (bound p)

theorem actual_primal_glb : IsGLB (actualCosts primalAccess) 1 := by
  constructor
  · exact fun _ h ↦ discrete_primal_lower (actual_implies_feasible h)
  · intro b lower
    by_contra! lt
    obtain ⟨q, hq, hle⟩ := near_one ((b-1)/2) (by linarith)
    linarith [lower hq]

theorem every_actual_dual_cost {c : ℝ} (h : c ∈ actualCosts dualAccess) : 1926 / 1925 ≤ c :=
  discrete_dual_lower (actual_implies_feasible h)

theorem exact_infima_given_dual_scheme (dual_exists : (actualCosts dualAccess).Nonempty) :
    sInf (actualCosts primalAccess) = 1 ∧
    (1926 / 1925 : ℝ) ≤ sInf (actualCosts dualAccess) := by
  obtain ⟨q,hq,_⟩ := near_one 1 (by norm_num)
  exact ⟨actual_primal_glb.csInf_eq ⟨q,hq⟩, le_csInf dual_exists (fun _ h ↦ every_actual_dual_cost h)⟩

#print axioms actual_primal_glb
#print axioms every_actual_dual_cost
#print axioms exact_infima_given_dual_scheme
end
end CsirmazAudit.Referee

