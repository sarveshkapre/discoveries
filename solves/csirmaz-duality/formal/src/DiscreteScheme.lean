import DiscreteAccessLaws
import SchemeProfiles
import DualEntropyBridge

/-! Exact recovery and exact independence for discrete schemes imply the
corresponding entropy equalities used by the perfect-access theorem. -/
namespace CsirmazAudit
open Finset Real
open scoped Classical
noncomputable section

def DiscreteObservations.perfect {P : Type} [DecidableEq P]
    (D : DiscreteObservations (Option P)) (auth : Finset P → Prop) : Prop :=
  (∀ S, auth S → ∃ decoder :
    ((i : CsirmazAudit.Counterexample175.liftShares S) → D.Alphabet i.val) → D.Alphabet none,
    ∀ row, 0 < D.law.mass row →
      decoder (D.view (CsirmazAudit.Counterexample175.liftShares S) row) = D.coordinate none row) ∧
  (∀ S, ¬ auth S → ∀ v s,
    dmargin (fun row ↦ (D.view (CsirmazAudit.Counterexample175.liftShares S) row,
      D.coordinate none row)) D.law.mass (v,s) =
    dmargin (D.view (CsirmazAudit.Counterexample175.liftShares S)) D.law.mass v *
      dmargin (D.coordinate none) D.law.mass s)

theorem DiscreteObservations.profile_insert {P : Type} [DecidableEq P]
    (D : DiscreteObservations P) (S : Finset P) (p : P) :
    D.profile (insert p S) =
      discreteEntropy (dmargin (fun r ↦ (D.view S r, D.coordinate p r)) D.law.mass) := by
  let e : ((i : (insert p S : Finset P)) → D.Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × D.Alphabet p) :=
    ⟨fun z ↦ (fun i ↦ z ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
      z ⟨p, Finset.mem_insert_self p S⟩), fun x y eq ↦ by
      funext ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl | hin
      · exact congrArg Prod.snd eq
      · exact congrFun (congrArg Prod.fst eq) ⟨i,hin⟩⟩
  exact (discreteEntropy_embedding _ (D.view (insert p S)) e).symm

theorem DiscreteObservations.profile_singleton {P : Type} [DecidableEq P]
    (D : DiscreteObservations P) (p : P) :
    D.profile {p} = discreteEntropy (dmargin (D.coordinate p) D.law.mass) := by
  let e : D.Alphabet p ↪ ((i : ({p} : Finset P)) → D.Alphabet i.val) :=
    ⟨fun v i ↦ cast (congrArg D.Alphabet ((Finset.mem_singleton.mp i.property).symm)) v,
      fun x y eq ↦ congrFun eq ⟨p, Finset.mem_singleton_self p⟩⟩
  have same : D.view {p} = e ∘ D.coordinate p := by
    funext a ⟨i,hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  unfold DiscreteObservations.profile
  rw [same]
  exact discreteEntropy_embedding _ _ _

open Counterexample175 in
theorem DiscreteObservations.profile_access {P : Type} [DecidableEq P]
    (D : DiscreteObservations (Option P)) {auth : Finset P → Prop}
    (perfect : D.perfect auth)
    (finite : ∀ i, Summable (fun x ↦ negMulLog (dmargin (D.coordinate i) D.law.mass x)))
    (S : Finset P) :
    D.profile (insert none (liftShares S)) =
      D.profile (liftShares S) + if auth S then 0 else D.profile {none} := by
  rw [D.profile_insert, D.profile_singleton]
  by_cases authorized : auth S
  · obtain ⟨decode, works⟩ := perfect.1 S authorized
    let e : ((i : liftShares S) → D.Alphabet i.val) ↪
        (((i : liftShares S) → D.Alphabet i.val) × D.Alphabet none) :=
      ⟨fun v ↦ (v,decode v), fun _ _ eq ↦ congrArg Prod.fst eq⟩
    have same :
        dmargin (fun row ↦ (D.view (liftShares S) row,D.coordinate none row)) D.law.mass =
          dmargin (e ∘ D.view (liftShares S)) D.law.mass := by
      funext v
      unfold dmargin
      apply tsum_congr
      intro r
      rcases eq_or_lt_of_le (D.law.nonneg r) with q | q
      · simp [← q]
      · have er : (D.view (liftShares S) r,D.coordinate none r) = e (D.view (liftShares S) r) :=
          Prod.ext rfl (works r q).symm
        by_cases same : e (D.view (liftShares S) r) = v
        · simp only [Function.comp_apply, if_pos (er.trans same), if_pos same]
        · simp only [Function.comp_apply, if_neg (fun h ↦ same (er.symm.trans h)), if_neg same]
    rw [if_pos authorized, add_zero, same, discreteEntropy_embedding]
    rfl
  · have same : dmargin (fun row ↦ (D.view (liftShares S) row,D.coordinate none row)) D.law.mass =
      fun z ↦ dmargin (D.view (liftShares S)) D.law.mass z.1 *
        dmargin (D.coordinate none) D.law.mass z.2 :=
      funext fun ⟨v,s⟩ ↦ perfect.2 S authorized v s
    rw [if_neg authorized, same]
    exact discreteEntropy_prod (dmargin_push D.law (D.view (liftShares S)))
      (dmargin_push D.law (D.coordinate none)) (D.finiteEntropy_of_coordinates finite (liftShares S))
      (finite none)

noncomputable def FiniteLaw.toDiscrete {A : Type} [Fintype A] (D : FiniteLaw A) : DiscreteLaw A :=
  ⟨D.prob,D.nonneg,by
    have sum : HasSum D.prob (∑ a, D.prob a) := hasSum_fintype D.prob _
    rwa [D.total] at sum⟩

noncomputable abbrev ObservationLaw.toDiscrete {P : Type} (D : ObservationLaw P) : DiscreteObservations P :=
  ⟨D.Row,D.law.toDiscrete,D.Alphabet,D.coordinate⟩

theorem ObservationLaw.discrete_profile {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S : Finset P) : D.toDiscrete.profile S = D.profile S := by
  have m (v : (i : S) → D.Alphabet i.val) :
      dmargin (D.toDiscrete.view S) D.toDiscrete.law.mass v = margin (D.restrict S) D.law.prob v := by
    unfold dmargin margin
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : D.restrict S r = v
    · have h' : D.toDiscrete.view S r = v := h
      rw [if_pos h, if_pos h']
      rfl
    · have h' : D.toDiscrete.view S r ≠ v := h
      rw [if_neg h, if_neg h']
  unfold DiscreteObservations.profile discreteEntropy ObservationLaw.profile entropy
  letI : Fintype ((i : S) → D.toDiscrete.Alphabet i.val) := inferInstanceAs (Fintype ((i : S) → D.Alphabet i.val))
  rw [tsum_fintype]
  exact Finset.sum_congr rfl (fun v _ ↦ congrArg negMulLog (m v))

theorem ObservationLaw.discrete_finiteEntropy {P : Type} (D : ObservationLaw P) :
    D.toDiscrete.finiteEntropy := by
  intro S
  letI : Fintype ((i : S) → D.toDiscrete.Alphabet i.val) := inferInstanceAs (Fintype ((i : S) → D.Alphabet i.val))
  exact summable_of_hasFiniteSupport (Set.toFinite _)

#print axioms DiscreteObservations.profile_access
end
end CsirmazAudit
