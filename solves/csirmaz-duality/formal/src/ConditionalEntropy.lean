import EntropyReindex

/-! Conditioning a finite family decomposes its conditional entropy profile
as a nonnegative average of finite entropy profiles. -/
namespace CsirmazAudit
open Finset Real

private theorem mass_nonneg {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) : 0 ≤ margin g X.prob b := by
  exact Finset.sum_nonneg (fun a _ ↦ by by_cases eq : g a = b <;> simp [eq, X.nonneg])

noncomputable def FiniteLaw.condition {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) : FiniteLaw A :=
  if h : margin g X.prob b = 0 then X else
    { prob := fun a ↦ (if g a = b then X.prob a else 0) / margin g X.prob b
      nonneg := fun a ↦ div_nonneg (by by_cases eq : g a = b <;> simp [eq, X.nonneg])
        (mass_nonneg X g b)
      total := by rw [← Finset.sum_div]; exact div_self h }

private theorem conditional_atom {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) (a : A) :
    margin g X.prob b * (X.condition g b).prob a =
      if g a = b then X.prob a else 0 := by
  unfold FiniteLaw.condition
  split
  · rename_i h
    rw [h, zero_mul]
    have le : (if g a = b then X.prob a else 0) ≤ margin g X.prob b :=
      Finset.single_le_sum (f := fun x ↦ if g x = b then X.prob x else 0)
        (fun x _ ↦ by by_cases eq : g x = b <;> simp [eq, X.nonneg]) (Finset.mem_univ a)
    rw [h] at le
    exact le_antisymm (by by_cases eq : g a = b <;> simp [eq, X.nonneg]) le
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem conditional_margin {A B C : Type} [Fintype A] [DecidableEq B] [DecidableEq C]
    (X : FiniteLaw A) (f : A → B) (g : A → C) (b : B) (c : C) :
    margin (fun a ↦ (f a, g a)) X.prob (b,c) =
      margin g X.prob c * margin f (X.condition g c).prob b := by
  unfold margin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (if (f a, g a) = (b,c) then X.prob a else 0) =
    margin g X.prob c * (if f a = b then (X.condition g c).prob a else 0)
  by_cases eq : f a = b
  · rw [if_pos eq, conditional_atom]
    simp [eq]
  · simp [eq]

theorem entropy_chain {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (X : FiniteLaw A) (f : A → B) (g : A → C) :
    entropy (margin (fun a ↦ (f a, g a)) X.prob) =
      entropy (margin g X.prob) +
        ∑ c : C, margin g X.prob c * entropy (margin f (X.condition g c).prob) := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [conditional_margin, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, margin_total, FiniteLaw.total, one_mul]

noncomputable def ObservationLaw.condition {P : Type} (D : ObservationLaw P) (p : P)
    (value : D.Alphabet p) : ObservationLaw P :=
  { D with law := D.law.condition (D.coordinate p) value }

theorem ObservationLaw.profile_singleton {P : Type} [DecidableEq P] (D : ObservationLaw P) (p : P) :
    D.profile {p} = entropy (margin (D.coordinate p) D.law.prob) := by
  let e : D.Alphabet p ↪ ((i : ({p} : Finset P)) → D.Alphabet i.val) :=
    ⟨fun v i ↦ cast (congrArg D.Alphabet ((Finset.mem_singleton.mp i.property).symm)) v,
      fun x y eq ↦ congrFun eq ⟨p, Finset.mem_singleton_self p⟩⟩
  have same : D.restrict {p} = e ∘ D.coordinate p := by
    funext a ⟨i,hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  unfold ObservationLaw.profile
  rw [same]
  exact entropy_margin_embedding _ _ _

theorem ObservationLaw.profile_insert {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S : Finset P) (p : P) :
    D.profile (insert p S) = entropy (margin (fun row ↦ (D.restrict S row, D.coordinate p row)) D.law.prob) := by
  let e : ((i : (insert p S : Finset P)) → D.Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × D.Alphabet p) :=
    ⟨fun z ↦ (fun i ↦ z ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
      z ⟨p, Finset.mem_insert_self p S⟩), fun x y eq ↦ by
      funext ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl | hin
      · exact congrArg Prod.snd eq
      · exact congrFun (congrArg Prod.fst eq) ⟨i,hin⟩⟩
  exact (entropy_margin_embedding (D.restrict (insert p S)) e D.law.prob).symm

theorem ObservationLaw.profile_chain {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S : Finset P) (p : P) :
    D.profile (insert p S) - D.profile {p} =
      ∑ c : D.Alphabet p, margin (D.coordinate p) D.law.prob c * (D.condition p c).profile S := by
  rw [D.profile_insert, D.profile_singleton, entropy_chain, add_sub_cancel_left]
  rfl

theorem EntropyApproximable.conditional {P : Type} [Fintype P] [DecidableEq P]
    {h : Finset P → ℝ} (good : EntropyApproximable h) (p : P) :
    EntropyApproximable (fun S ↦ h (insert p S) - h {p}) := by
  apply EntropyApproximable.of_near
  intro ε he
  obtain ⟨s,D,hs,near⟩ := good (ε / 2) (by positivity)
  let g (S : Finset P) := (D.profile (insert p S) - D.profile {p}) / s
  have con : EntropyApproximable (fun S ↦ D.profile (insert p S) - D.profile {p}) := by
    simpa only [D.profile_chain] using (EntropyApproximable.sum (Finset.univ : Finset (D.Alphabet p))
      (fun c S ↦ margin (D.coordinate p) D.law.prob c * (D.condition p c).profile S)
      (fun c _ ↦ (entropyApproximable_profile (D.condition p c)).mul_nonneg _
        (mass_nonneg D.law (D.coordinate p) c)))
  refine ⟨g, ?_, ?_⟩
  · simpa only [g, div_eq_inv_mul] using con.smul_pos s⁻¹ (inv_pos.mpr hs)
  · intro S
    have a := abs_lt.mp (near (insert p S))
    have b := abs_lt.mp (near {p})
    dsimp [g]
    rw [sub_div]
    exact abs_lt.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩

#print axioms entropy_chain
#print axioms EntropyApproximable.conditional
end CsirmazAudit
