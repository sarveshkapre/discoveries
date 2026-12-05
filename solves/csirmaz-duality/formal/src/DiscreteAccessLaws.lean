import DiscreteEntropy

/-! Entropy invariance under deterministic recoding, the chain identities
for perfect access, and finite joint entropy for discrete observations
with finite individual entropies. -/
namespace CsirmazAudit
open Finset Real Filter Topology
open scoped Classical

theorem dmargin_comp {R A B : Type} (p : DiscreteLaw R) (f : R → A) (g : A → B) :
    dmargin g (dmargin f p.mass) = dmargin (g ∘ f) p.mass := by
  funext b
  have ht := (dmargin_summable p (g ∘ f) b).hasSum.tsum_fiberwise f
  have e (a : A) : (∑' r : ↑(f ⁻¹' {a} : Set R), if g (f r.val) = b then p.mass r.val else 0) =
      if g a = b then dmargin f p.mass a else 0 := by
    have cell (r : ↑(f ⁻¹' {a} : Set R)) : f r.val = a := r.property
    simp only [cell]
    split
    · have support : Function.support (fun r ↦ if f r = a then p.mass r else 0) ⊆
        Set.range (Subtype.val : (f ⁻¹' {a} : Set R) → R) := by
        intro r hr
        have eq : f r = a := by
          by_contra no
          exact hr (if_neg no)
        exact ⟨⟨r,eq⟩,rfl⟩
      unfold dmargin
      rw [← Subtype.val_injective.tsum_eq support]
      exact tsum_congr (fun r ↦ (if_pos (cell r)).symm)
    · simp
  have value := ht.tsum_eq
  simp only [Function.comp_apply, e] at value
  exact value

private theorem dmargin_embedding_atom {R A B : Type} (p : R → ℝ) (f : R → A) (e : A ↪ B)
    (a : A) : dmargin (e ∘ f) p (e a) = dmargin f p a := by
  simp only [dmargin,Function.comp_apply,e.injective.eq_iff]

private theorem dmargin_embedding_outside {R A B : Type} (p : R → ℝ) (f : R → A) (e : A ↪ B)
    (b : B) (hb : b ∉ Set.range e) : dmargin (e ∘ f) p b = 0 := by
  unfold dmargin
  rw [show (fun r ↦ if (e ∘ f) r = b then p r else 0) = fun _ ↦ 0 from
    funext (fun r ↦ if_neg (fun eq ↦ hb ⟨f r,eq⟩)), tsum_zero]

theorem discreteEntropy_embedding {R A B : Type} (p : R → ℝ) (f : R → A) (e : A ↪ B) :
    discreteEntropy (dmargin (e ∘ f) p) = discreteEntropy (dmargin f p) := by
  unfold discreteEntropy
  have s : Function.support (fun b ↦ negMulLog (dmargin (e ∘ f) p b)) ⊆ Set.range e := by
    intro b hb
    by_contra h
    exact hb (by simp [dmargin_embedding_outside p f e _ h])
  rw [← e.injective.tsum_eq s]
  simp only [dmargin_embedding_atom]

theorem discreteEntropy_summable_of_embedding {R A B : Type} (p : R → ℝ) (f : R → A) (e : A ↪ B)
    (h : Summable (fun b ↦ negMulLog (dmargin (e ∘ f) p b))) :
    Summable (fun a ↦ negMulLog (dmargin f p a)) := by
  have result := h.comp_injective e.injective
  change Summable (fun a ↦ negMulLog (dmargin (e ∘ f) p (e a))) at result
  simpa only [dmargin_embedding_atom] using result

theorem discreteEntropy_prod {A B : Type} (p : DiscreteLaw A) (q : DiscreteLaw B)
    (hp : Summable (fun a ↦ negMulLog (p.mass a))) (hq : Summable (fun b ↦ negMulLog (q.mass b))) :
    discreteEntropy (fun x : A × B ↦ p.mass x.1 * q.mass x.2) =
      discreteEntropy p.mass + discreteEntropy q.mass := by
  have pn (a : A) := Real.negMulLog_nonneg (p.nonneg a) (p.mass_le_one a)
  have qn (b : B) := Real.negMulLog_nonneg (q.nonneg b) (q.mass_le_one b)
  have first := hp.mul_of_nonneg q.total.summable pn q.nonneg
  have second := p.total.summable.mul_of_nonneg hq p.nonneg qn
  unfold discreteEntropy
  simp only [Real.negMulLog_mul, mul_comm (q.mass _) (negMulLog (p.mass _))]
  rw [first.tsum_add second, first.tsum_prod, second.tsum_prod]
  simp only [q.total.summable.tsum_mul_left, hq.tsum_mul_left, q.total.tsum_eq, mul_one,
    p.total.summable.tsum_mul_right, p.total.tsum_eq, one_mul]

set_option maxHeartbeats 1000000 in
private theorem weighted_log_summable {A B : Type} (p : DiscreteLaw (A × B))
    (u : DiscreteLaw A) (h : ∀ a, u.mass a = ∑' b, p.mass (a,b))
    (hp : Summable (fun a ↦ negMulLog (u.mass a))) :
    Summable (fun z : A × B ↦ p.mass z * (-log (u.mass z.1))) := by
  have nonneg (a : A) : 0 ≤ -log (u.mass a) := neg_nonneg.mpr (log_nonpos (u.nonneg a) (u.mass_le_one a))
  apply (summable_prod_of_nonneg (fun z ↦ mul_nonneg (p.nonneg z) (nonneg z.1))).mpr
  have sr (a : A) : Summable (fun b : B ↦ p.mass (a,b)) :=
    p.total.summable.comp_injective (fun _ _ eq ↦ congrArg Prod.snd eq)
  refine ⟨fun a ↦ ?_, ?_⟩
  · change Summable (fun b ↦ p.mass (a,b) * (-log (u.mass a)))
    exact (sr a).mul_right (-log (u.mass a))
  · have point (a : A) : (∑' b, p.mass (a,b) * (-log (u.mass a))) = negMulLog (u.mass a) := by
      rw [(sr a).tsum_mul_right, ← h]
      simp only [negMulLog, mul_neg, neg_mul]
    simpa only [point] using hp

theorem discrete_entropy_pair_summable {A B : Type} (p : DiscreteLaw (A × B))
    (hp : Summable (fun x ↦ negMulLog (dmargin Prod.fst p.mass x)))
    (hq : Summable (fun x ↦ negMulLog (dmargin Prod.snd p.mass x))) :
    Summable (fun z ↦ negMulLog (p.mass z)) := by
  let u := dmargin_push p Prod.fst
  let v := dmargin_push p Prod.snd
  let rev : DiscreteLaw (B × A) :=
    ⟨fun z ↦ p.mass z.swap, fun z ↦ p.nonneg z.swap, (Equiv.prodComm B A).hasSum_iff.mpr p.total⟩
  have wr (a : A) : u.mass a = ∑' b, p.mass (a,b) := by
    have support : Function.support (fun z : A × B ↦ if z.1 = a then p.mass z else 0) ⊆
        Set.range (fun b : B ↦ (a,b)) := by
      intro z hz
      by_cases e : z.1 = a
      · exact ⟨z.2,Prod.ext e.symm rfl⟩
      · exact False.elim (hz (if_neg e))
    have ev := (Function.Injective.tsum_eq (g := fun b : B ↦ (a,b))
      (fun _ _ e ↦ congrArg Prod.snd e) support)
    exact ev.symm.trans (tsum_congr (fun _ ↦ if_pos rfl))
  have wc (b : B) : v.mass b = ∑' a, rev.mass (b,a) := by
    have support : Function.support (fun z : A × B ↦ if z.2 = b then p.mass z else 0) ⊆
        Set.range (fun a : A ↦ (a,b)) := by
      intro z hz
      by_cases e : z.2 = b
      · exact ⟨z.1,Prod.ext rfl e.symm⟩
      · exact False.elim (hz (if_neg e))
    have ev := (Function.Injective.tsum_eq (g := fun a : A ↦ (a,b))
      (fun _ _ e ↦ congrArg Prod.fst e) support)
    exact ev.symm.trans (tsum_congr (fun _ ↦ if_pos rfl))
  have first := weighted_log_summable p u wr hp
  have second := (weighted_log_summable rev v wc hq).comp_injective (Equiv.prodComm A B).injective
  have back : Summable (fun z : A × B ↦ p.mass z * (-log (v.mass z.2))) := second
  have product := u.total.summable.mul_of_nonneg v.total.summable u.nonneg v.nonneg
  apply (first.add (back.add product)).of_nonneg_of_le
  · exact fun z ↦ negMulLog_nonneg (p.nonneg z) (p.mass_le_one z)
  · intro z
    by_cases zero : p.mass z = 0
    · rw [zero]
      simp [mul_nonneg (u.nonneg z.1) (v.nonneg z.2)]
    · have pos : 0 < p.mass z := lt_of_le_of_ne (p.nonneg z) (Ne.symm zero)
      have le₁ : p.mass z ≤ u.mass z.1 := by
        rw [wr]
        have ss : Summable (fun b : B ↦ p.mass (z.1,b)) :=
          p.total.summable.comp_injective (fun _ _ e ↦ congrArg Prod.snd e)
        simpa using ss.sum_le_tsum {z.2} (fun b _ ↦ p.nonneg (z.1,b))
      have le₂ : p.mass z ≤ v.mass z.2 := by
        rw [wc]
        have ss : Summable (fun a : A ↦ rev.mass (z.2,a)) :=
          rev.total.summable.comp_injective (fun _ _ e ↦ congrArg Prod.snd e)
        simpa [rev] using ss.sum_le_tsum {z.1} (fun a _ ↦ rev.nonneg (z.2,a))
      have u₀ := pos.trans_le le₁
      have v₀ := pos.trans_le le₂
      have est := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos u₀ v₀) pos)) pos.le
      rw [log_div (mul_pos u₀ v₀).ne' zero, log_mul u₀.ne' v₀.ne'] at est
      simp only [mul_sub, mul_one, mul_div_cancel₀ _ zero] at est
      simp only [negMulLog]
      linarith

theorem discreteEntropy_joint_summable {R A B : Type} (p : DiscreteLaw R) (f : R → A) (g : R → B)
    (hf : Summable (fun a ↦ negMulLog (dmargin f p.mass a)))
    (hg : Summable (fun b ↦ negMulLog (dmargin g p.mass b))) :
    Summable (fun z ↦ negMulLog (dmargin (fun r ↦ (f r,g r)) p.mass z)) := by
  let q := dmargin_push p (fun r ↦ (f r,g r))
  apply discrete_entropy_pair_summable q
  · simpa only [q,dmargin_push,dmargin_comp,Function.comp_def] using hf
  · simpa only [q,dmargin_push,dmargin_comp,Function.comp_def] using hg

theorem DiscreteObservations.finiteEntropy_of_coordinates {P : Type} [DecidableEq P]
    (D : DiscreteObservations P)
    (finite : ∀ i, Summable (fun x ↦ negMulLog (dmargin (D.coordinate i) D.law.mass x))) :
    D.finiteEntropy := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have : Unique ((i : (∅ : Finset P)) → D.Alphabet i.val) := Pi.uniqueOfIsEmpty _
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | @insert i S _ ih =>
    let e : ((j : (insert i S : Finset P)) → D.Alphabet j.val) ↪
        (((j : S) → D.Alphabet j.val) × D.Alphabet i) :=
      ⟨fun z ↦ (fun j ↦ z ⟨j.val, Finset.mem_insert_of_mem j.property⟩,
        z ⟨i, Finset.mem_insert_self i S⟩), fun x y eq ↦ by
        funext ⟨j,hj⟩
        rcases Finset.mem_insert.mp hj with rfl | inside
        · exact congrArg Prod.snd eq
        · exact congrFun (congrArg Prod.fst eq) ⟨j,inside⟩⟩
    exact discreteEntropy_summable_of_embedding _ _ e
      (discreteEntropy_joint_summable D.law (D.view S) (D.coordinate i) ih (finite i))

#print axioms DiscreteObservations.finiteEntropy_of_coordinates
end CsirmazAudit
