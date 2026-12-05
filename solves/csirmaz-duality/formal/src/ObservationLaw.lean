import EntropySupport

/-! Entropy of a finite family of observations and its representation by a
single joint probability law on a common finite alphabet. -/
namespace CsirmazAudit

theorem margin_comp {T A B : Type} [Fintype T] [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : T → A) (g : A → B) (mass : T → ℝ) :
    margin g (margin f mass) = margin (g ∘ f) mass := by
  classical
  funext b
  unfold margin
  have rearrange (a : A) :
      (if g a = b then ∑ t, if f t = a then mass t else 0 else 0) =
        ∑ t, if g a = b ∧ f t = a then mass t else 0 := by
    by_cases h : g a = b <;> simp [h]
  simp only [rearrange]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (f t)]
  · simp
  · intro a _ h
    simp [h.symm]
  · simp

structure ObservationLaw (P : Type) where
  Row : Type
  finiteRow : Fintype Row
  law : @FiniteLaw Row finiteRow
  Alphabet : P → Type
  finiteAlphabet : ∀ i, Fintype (Alphabet i)
  eqAlphabet : ∀ i, DecidableEq (Alphabet i)
  coordinate : (i : P) → Row → Alphabet i

attribute [instance] ObservationLaw.finiteRow ObservationLaw.finiteAlphabet ObservationLaw.eqAlphabet

def ObservationLaw.restrict {P : Type} (law : ObservationLaw P) (S : Finset P) (x : law.Row)
    (i : S) : law.Alphabet i.val := law.coordinate i.val x

noncomputable def ObservationLaw.profile {P : Type} [DecidableEq P] (law : ObservationLaw P) (S : Finset P) : ℝ :=
  entropy (margin (law.restrict S) law.law.prob)

theorem observation_jointLaw {P : Type} [Fintype P] [DecidableEq P] (D : ObservationLaw P) :
    ∃ (d : ℕ) (law : FiniteLaw (P → Fin d)), ∀ S : Finset P,
      entropy (margin (restrictRow S) law.prob) = D.profile S := by
  classical
  let d := ∑ i : P, Fintype.card (D.Alphabet i)
  let embed (i : P) : D.Alphabet i ↪ Fin d :=
    (Fintype.equivFin (D.Alphabet i)).toEmbedding.trans
      (Fin.castLEEmb (by
        change Fintype.card (D.Alphabet i) ≤ ∑ j : P, Fintype.card (D.Alphabet j)
        exact Finset.single_le_sum (f := fun j : P ↦ Fintype.card (D.Alphabet j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
  let tuple (x : D.Row) (i : P) : Fin d := embed i (D.coordinate i x)
  refine ⟨d, pushLaw tuple D.law, ?_⟩
  intro S
  let e : ((i : S) → D.Alphabet i.val) ↪ (S → Fin d) :=
    ⟨fun z i ↦ embed i.val (z i), fun _ _ h ↦ funext fun i ↦ (embed i.val).injective (congrFun h i)⟩
  change entropy (margin (restrictRow S) (margin tuple D.law.prob)) = _
  rw [margin_comp tuple (restrictRow S)]
  change entropy (margin (e ∘ D.restrict S) D.law.prob) = entropy (margin (D.restrict S) D.law.prob)
  exact entropy_margin_embedding (D.restrict S) e D.law.prob

theorem profile_of_jointLaw {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} (law : FiniteLaw (P → Fin d)) :
    ∃ D : ObservationLaw P, ∀ S : Finset P, D.profile S = entropy (margin (restrictRow S) law.prob) :=
  ⟨⟨_, inferInstance, law, fun _ ↦ Fin d, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i x ↦ x i⟩, fun _ ↦ rfl⟩

#print axioms margin_comp
#print axioms observation_jointLaw
end CsirmazAudit
