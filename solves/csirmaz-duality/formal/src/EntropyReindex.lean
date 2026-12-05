import EntropyCone

/-! A coordinate map restricts, duplicates, or relabels observations. Its
action on an entropy profile takes the image of every coalition. -/
namespace CsirmazAudit

noncomputable def ObservationLaw.reindex {P Q : Type} (D : ObservationLaw P) (f : Q → P) :
    ObservationLaw Q where
  Row := D.Row
  finiteRow := D.finiteRow
  law := D.law
  Alphabet i := D.Alphabet (f i)
  finiteAlphabet i := D.finiteAlphabet (f i)
  eqAlphabet i := D.eqAlphabet (f i)
  coordinate i := D.coordinate (f i)

set_option maxHeartbeats 900000 in
theorem ObservationLaw.profile_reindex {P Q : Type} [DecidableEq P] [DecidableEq Q]
    (D : ObservationLaw P) (f : Q → P) (S : Finset Q) :
    (D.reindex f).profile S = D.profile (S.image f) := by
  classical
  let e : ((i : S.image f) → D.Alphabet i.val) ↪ ((i : S) → (D.reindex f).Alphabet i.val) :=
    ⟨fun z i ↦ z ⟨f i.val, Finset.mem_image_of_mem f i.property⟩,
      fun x y eq ↦ by
        funext i
        obtain ⟨j, hj, hit⟩ := Finset.mem_image.mp i.property
        have same : (⟨f j, Finset.mem_image_of_mem f hj⟩ : S.image f) = i := Subtype.ext hit
        have value : x ⟨f j, Finset.mem_image_of_mem f hj⟩ =
            y ⟨f j, Finset.mem_image_of_mem f hj⟩ := congrFun eq (⟨j,hj⟩ : S)
        rwa [same] at value⟩
  change entropy (margin (e ∘ D.restrict (S.image f)) D.law.prob) = _
  exact entropy_margin_embedding _ e _

theorem EntropyApproximable.reindex {P Q : Type} [DecidableEq P] [DecidableEq Q]
    {h : Finset P → ℝ} (good : EntropyApproximable h) (f : Q → P) :
    EntropyApproximable (fun S ↦ h (S.image f)) := by
  intro ε he
  obtain ⟨s,D,hs,near⟩ := good ε he
  refine ⟨s,D.reindex f,hs,fun S ↦ ?_⟩
  rw [ObservationLaw.profile_reindex]
  exact near _

#print axioms ObservationLaw.profile_reindex
#print axioms EntropyApproximable.reindex
end CsirmazAudit
