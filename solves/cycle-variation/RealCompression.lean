import Sweep
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def pay (F G : RealRule) (p : Space) := (oneZero (A F p) (D G p) : ℝ)

lemma pay_int {F G : RealRule} (hf : BorelRule F) (hg : BorelRule G) :
    Integrable (pay F G) law :=
  (twoInt (mA hf) (mD hg) (fun a b => (oneZero a b : ℝ))
    (by intro a b; cases a <;> cases b <;> norm_num [oneZero])).int

lemma diag_prob {F : RealRule} (hf : BorelRule F) : mean (pay F F) = prob F := by
  rw [to_iterated (pay_int hf hf)]
  simp only [pay,A,D,prob, intervalIntegral.integral_of_le zero_le_one,unif]

lemma compare {F G P Q : RealRule} (hf : BorelRule F) (hg : BorelRule G)
    (hp : BorelRule P) (hq : BorelRule Q) {π : Space → Space}
    (hπ : MeasurePreserving π law law) (he : ∀ g, mean (fun p => g (π p)) = mean g)
    (h : ∀ p : Tri, gain (fun x => A F (π (x,p))) (fun x => D G (π (x,p))) ≤
                     gain (fun x => A P (π (x,p))) (fun x => D Q (π (x,p)))) :
    mean (pay F G) ≤ mean (pay P Q) := by
  have h₁ : Integrable (fun p => pay F G (π p)) law :=
    hπ.integrable_comp_of_integrable (pay_int hf hg)
  have h₂ : Integrable (fun p => pay P Q (π p)) law :=
    hπ.integrable_comp_of_integrable (pay_int hp hq)
  rw [← he (pay F G), ← he (pay P Q)]
  unfold mean
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  exact integral_mono h₁.integral_prod_right h₂.integral_prod_right h

lemma shift3 (g : Space → ℝ) : mean (fun p => g ((swapB ∘ swapA) p)) = mean g :=
  (lawA (fun p => g (swapB p))).trans (lawB g)

lemma shift4 (g : Space → ℝ) : mean (fun p => g ((swapC ∘ swapB ∘ swapA) p)) = mean g :=
  (shift3 (fun p => g (swapC p))).trans (lawC g)

theorem compression {F : RealRule} (hf : BorelRule F) : prob F ≤ prob (compress F) := by
  have h1 := borel1 hf
  have h2 := borel2 h1
  have h3 := borel3 h2
  rw [← diag_prob hf, ← diag_prob (compressed hf)]
  calc
    _ ≤ mean (pay (c1 F) F) := by
      apply compare hf hf h1 hf (MeasurePreserving.id law) (fun _ => rfl)
      rintro ⟨x,y,z⟩
      exact (first (sec1 hf x y) (F x y z)).le
    _ ≤ mean (pay (c2 (c1 F)) (c1 F)) := by
      apply compare h1 hf h2 h1 ma lawA
      rintro ⟨w,y,z⟩
      exact front_high (sec2 h1 w y) (sec1 hf y z)
    _ ≤ mean (pay (compress F) (c2 (c1 F))) := by
      apply compare h2 h1 h3 h2 (mb.comp ma) shift3
      rintro ⟨w,x,z⟩
      exact front_low (sec3 h2 w x) (sec2 h1 x z)
    _ ≤ _ := by
      apply compare h3 h2 h3 h3 (mc.comp (mb.comp ma)) shift4
      rintro ⟨w,x,y⟩
      exact (last (compress F w x y) (sec3 h2 x y)).le

#print axioms compression
#print axioms sorted

end
end NestedCut.Four.Rect
