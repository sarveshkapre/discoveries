import ObservationLaw

/-! Independent products add all marginal entropies. -/
namespace CsirmazAudit
open Real

noncomputable def FiniteLaw.prod {A B : Type} [Fintype A] [Fintype B]
    (X : FiniteLaw A) (Y : FiniteLaw B) : FiniteLaw (A × B) where
  prob x := X.prob x.1 * Y.prob x.2
  nonneg x := mul_nonneg (X.nonneg _) (Y.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Y.total, mul_one, X.total]

theorem margin_prod {A B U V : Type} [Fintype A] [Fintype B] [DecidableEq U] [DecidableEq V]
    (f : A → U) (g : B → V) (p : A → ℝ) (q : B → ℝ) (u : U) (v : V) :
    margin (Prod.map f g) (fun x ↦ p x.1 * q x.2) (u,v) = margin f p u * margin g q v := by
  classical
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases r : f a = u <;> by_cases s : g b = v <;> simp [Prod.map, r, s]

theorem entropy_prod {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (pt : ∑ a, p a = 1) (qt : ∑ b, q b = 1) :
    entropy (fun x : A × B ↦ p x.1 * q x.2) = entropy p + entropy q := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, qt, one_mul,
    ← Finset.mul_sum, pt]

noncomputable def ObservationLaw.prod {P : Type} (X Y : ObservationLaw P) : ObservationLaw P where
  Row := X.Row × Y.Row
  finiteRow := inferInstance
  law := X.law.prod Y.law
  Alphabet p := X.Alphabet p × Y.Alphabet p
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate p z := (X.coordinate p z.1, Y.coordinate p z.2)

theorem ObservationLaw.profile_prod {P : Type} [DecidableEq P]
    (X Y : ObservationLaw P) (S : Finset P) :
    (X.prod Y).profile S = X.profile S + Y.profile S := by
  let e : (((i : S) → X.Alphabet i.val) × ((i : S) → Y.Alphabet i.val)) ↪
      ((i : S) → (X.prod Y).Alphabet i.val) :=
    ⟨fun a i ↦ (a.1 i, a.2 i), fun _ _ eq ↦ Prod.ext
      (funext fun i ↦ congrArg Prod.fst (congrFun eq i))
      (funext fun i ↦ congrArg Prod.snd (congrFun eq i))⟩
  change entropy (margin (e ∘ Prod.map (X.restrict S) (Y.restrict S)) (X.law.prod Y.law).prob) = _
  refine (entropy_margin_embedding _ e _).trans ?_
  have pair : margin (Prod.map (X.restrict S) (Y.restrict S))
      (fun x ↦ X.law.prob x.1 * Y.law.prob x.2) =
        fun v ↦ margin (X.restrict S) X.law.prob v.1 * margin (Y.restrict S) Y.law.prob v.2 := by
    funext ⟨u,v⟩
    exact margin_prod (X.restrict S) (Y.restrict S) X.law.prob Y.law.prob u v
  change entropy (margin (Prod.map (X.restrict S) (Y.restrict S))
     (fun x ↦ X.law.prob x.1 * Y.law.prob x.2)) = _
  rw [pair]
  exact entropy_prod _ _ ((margin_total _ _).trans X.law.total) ((margin_total _ _).trans Y.law.total)

#print axioms ObservationLaw.profile_prod
end CsirmazAudit
