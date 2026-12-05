import RefereeBridge

/- Independent referee witness for the nonemptiness of the dual scheme class.
There is one independent pad for each forbidden coalition. Everyone receives
the masked secret and the pads indexed by coalitions that omit them. -/
namespace CsirmazAudit.Referee
open Finset Counterexample175
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

private abbrev Bit := Fin 2
private abbrev Hidden := {U : Finset Person // ¬ dualAccess U}
private abbrev Pads := Hidden → Bit
private abbrev Encoded := Bit × Pads

private def enc (s : Bit) (r : Pads) : Encoded := (s + ∑ u, r u, r)

private def share (p : Person) (x : Encoded) : Bit × Pads :=
  (x.1, fun u ↦ if p ∈ u.val then 0 else x.2 u)

private def view (S : Finset Person) (x : Encoded) (p : S) : Bit × Pads := share p.val x

private def dealer (s : Bit) : Dealer Encoded where
  Seed := Pads
  finiteSeed := inferInstance
  weight := fun _ ↦ 1 / (Fintype.card Pads : ℝ)
  row := enc s
  nonneg := fun _ ↦ by positivity
  normalized := by simp

private def scheme : FiniteScheme Person where
  Outcome := Σ s : Fin 2, (dealer s).Seed
  finiteOutcome := inferInstance
  k := 2
  law := Dealer.joint dealer (by decide)
  secret := Sigma.fst
  Alphabet := fun _ ↦ Bit × Pads
  finiteAlphabet := fun _ ↦ inferInstance
  decidableAlphabet := fun _ ↦ inferInstance
  share := fun p x ↦ share p ((dealer x.1).row x.2)

private theorem outside (S : Finset Person) (hs : dualAccess S) (u : Hidden) :
    ∃ p : S, p.val ∉ u.val := by
  by_contra! all
  exact u.property (dual_access_monotone (fun p hp ↦ all ⟨p,hp⟩) hs)

private theorem recovers (S : Finset Person) (hs : dualAccess S) :
    ∃ dec : (S → Bit × Pads) → Bit, ∀ (s : Bit) (r : Pads), dec (view S (enc s r)) = s := by
  let pick (u : Hidden) : S := Classical.choose (outside S hs u)
  have hp (u : Hidden) : (pick u).val ∉ u.val := Classical.choose_spec (outside S hs u)
  let e : Hidden := ⟨∅, proper_access_pair.2.2.1⟩
  refine ⟨fun v ↦ (v (pick e)).1 - ∑ u, (v (pick u)).2 u, ?_⟩
  intro s r
  simp [view, enc, share, hp]

private def shift (u : Hidden) (b : Bit) : Pads ≃ Pads where
  toFun r j := r j + if j = u then b else 0
  invFun r j := r j - if j = u then b else 0
  left_inv _ := funext (fun _ ↦ add_sub_cancel_right _ _)
  right_inv _ := funext (fun _ ↦ sub_add_cancel _ _)

private theorem sum_shift (u : Hidden) (b : Bit) (r : Pads) :
    ∑ j, shift u b r j = (∑ j, r j) + b := by
  change (∑ j, (r j + if j = u then b else 0)) = _
  simp [Finset.sum_add_distrib]

private theorem invariant (S : Finset Person) (hs : ¬ dualAccess S) (s t : Bit)
    (r : Pads) : view S (enc t (shift ⟨S,hs⟩ (s-t) r)) = view S (enc s r) := by
  funext p
  apply Prod.ext
  · change t + (∑ j, shift ⟨S,hs⟩ (s-t) r j) = s + ∑ j, r j
    rw [sum_shift]
    abel
  · funext u
    change (if p.val ∈ u.val then 0 else shift ⟨S,hs⟩ (s-t) r u) =
      (if p.val ∈ u.val then 0 else r u)
    by_cases mem : p.val ∈ u.val
    · simp [mem]
    · have ne : u ≠ (⟨S,hs⟩ : Hidden) := by
        rintro rfl
        exact mem p.property
      simp [shift, mem, ne]

private theorem same_view (S : Finset Person) (hs : ¬ dualAccess S)
    (s t : Bit) (v : S → Bit × Pads) : (dealer s).mass (view S) v = (dealer t).mass (view S) v := by
  let e := shift ⟨S,hs⟩ (s-t)
  let f (r : Pads) : ℝ := if view S (enc t r) = v then 1 / (Fintype.card Pads : ℝ) else 0
  change (∑ r : Pads, if view S (enc s r) = v then 1 / (Fintype.card Pads : ℝ) else 0) = ∑ r, f r
  calc
    _ = ∑ r : Pads, f (e r) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [f,e,invariant]
    _ = _ := e.sum_comp f

set_option maxHeartbeats 2000000 in
private theorem scheme_perfect : scheme.perfect dualAccess := by
  refine ⟨by decide, ?_, ?_⟩
  · intro S hs
    obtain ⟨dec, proof⟩ := recovers S hs
    exact ⟨dec, fun x _ ↦ proof x.1 x.2⟩
  · intro S hs s v
    have h := Dealer.independence (k := 2) dealer (by decide) (view S) (same_view S hs) s v
    exact h

theorem dual_witness : (actualCosts dualAccess).Nonempty := by
  apply actual_nonempty_of_finite scheme scheme_perfect
  have eq : scheme.secretEntropy = Real.log 2 := Dealer.joint_secret_entropy dealer (by decide)
  rw [eq]
  exact Real.log_pos (by norm_num)

theorem csirmaz_exact_infima :
    sInf (actualCosts primalAccess) = 1 ∧
    (1926 / 1925 : ℝ) ≤ sInf (actualCosts dualAccess) :=
  exact_infima_given_dual_scheme dual_witness

theorem csirmaz_connected_strict_separation :
    Fintype.card Person = 175 ∧
    Monotone primalAccess ∧ Monotone dualAccess ∧
    (¬ primalAccess ∅ ∧ primalAccess univ ∧ ¬ dualAccess ∅ ∧ dualAccess univ) ∧
    (∀ A, dualAccess A ↔ ¬ primalAccess Aᶜ) ∧
    connectedAccess primalAccess ∧ connectedAccess dualAccess ∧
    sInf (actualCosts primalAccess) < sInf (actualCosts dualAccess) := by
  refine ⟨person_count, primal_access_monotone, dual_access_monotone,
    proper_access_pair, (fun _ ↦ Iff.rfl), primal_connected, dual_connected, ?_⟩
  obtain ⟨hp,hd⟩ := csirmaz_exact_infima
  rw [hp]
  linarith

#print axioms dual_witness
#print axioms csirmaz_exact_infima
#print axioms csirmaz_connected_strict_separation
end
end CsirmazAudit.Referee

