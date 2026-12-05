import CircleInformation

namespace CircleInformation

variable {ι : Type*} [DecidableEq ι]

/-- The numerical identities of three auxiliary copies, with the original as
sample zero. This record separates the finite product-law verification from
the entropy calculation. -/
structure FourSampleFacts (h : Finset ι → ℝ)
    (a b c d e t x y z : Finset ι) : Prop where
  oneT : cond h x t = cond h b t
  twoT : cond h y t = cond h b t
  threeT : cond h z t = cond h b t
  oneA : cond h x (a ∪ t) = cond h b (a ∪ t)
  twoA : cond h y (a ∪ t) = cond h b (a ∪ t)
  threeA : cond h z (a ∪ t) = cond h b (a ∪ t)
  oneD : cond h x (d ∪ t) = cond h b (d ∪ t)
  twoD : cond h y (d ∪ t) = cond h b (d ∪ t)
  threeD : cond h z (d ∪ t) = cond h b (d ∪ t)
  totalAD : cond h (b ∪ x ∪ y ∪ z) (a ∪ d ∪ t) = 4 * cond h b (a ∪ d ∪ t)
  exchange2 : cmi h y (b ∪ x) t = cmi h (x ∪ y) b t
  exchange3 : cmi h z (b ∪ x ∪ y) t = cmi h (x ∪ y ∪ z) b t
  alpha1 : cmi h x (c ∪ e ∪ b) (a ∪ t) ≤ cmi h b d (a ∪ t)
  alpha2 : cmi h (x ∪ y) (c ∪ e ∪ b) (a ∪ t) ≤ 2 * cmi h b d (a ∪ t)
  alpha3 : cmi h (x ∪ y ∪ z) (c ∪ e ∪ b) (a ∪ t) ≤ 3 * cmi h b d (a ∪ t)
  beta1 : cmi h x a (d ∪ (c ∪ (e ∪ t))) ≤ cmi h b a (d ∪ t)
  beta2 : cmi h (x ∪ y) a (d ∪ (c ∪ (e ∪ t))) ≤ 2 * cmi h b a (d ∪ t)
  beta3 : cmi h (x ∪ y ∪ z) a (d ∪ (c ∪ (e ∪ t))) ≤ 3 * cmi h b a (d ∪ t)

private theorem cond_join (h : Finset ι → ℝ) (s u t : Finset ι) :
    cond h (s ∪ u) t = cond h s t + cond h u t - cmi h u s t := by
  simp only [cond, cmi, Finset.union_comm u s]
  ring

/-- The four-sample inequality before substituting the coalition masks. -/
theorem fourSamples (h : Finset ι → ℝ) (hh : IsShannon h)
    (a b c d e t x y z : Finset ι) (facts : FourSampleFacts h a b c d e t x y z) :
    4 * cmi h a b t ≤
      cmi h a d t + 3 * (cmi h a c t + cmi h b e (c ∪ t) +
        cmi h a d (c ∪ (e ∪ t))) + 6 * cmi h b d (a ∪ t) + 10 * cmi h b a (d ∪ t) := by
  let all := b ∪ x ∪ y ∪ z
  let information := cmi h all a t
  let ρ := cmi h a c t + cmi h b e (c ∪ t) + cmi h a d (c ∪ (e ∪ t))
  let α := cmi h b d (a ∪ t)
  let β := cmi h b a (d ∪ t)
  have c1 : cmi h x b t ≤ ρ + α + β :=
    copyCorrelation h hh a b c d e x t α β facts.alpha1 facts.beta1
  have c2 : cmi h (x ∪ y) b t ≤ ρ + 2 * α + 2 * β :=
    copyCorrelation h hh a b c d e (x ∪ y) t (2 * α) (2 * β) facts.alpha2 facts.beta2
  have c3 : cmi h (x ∪ y ∪ z) b t ≤ ρ + 3 * α + 3 * β :=
    copyCorrelation h hh a b c d e (x ∪ y ∪ z) t (3 * α) (3 * β) facts.alpha3 facts.beta3
  have hT : 4 * cond h b t - 3 * ρ - 6 * (α + β) ≤ cond h all t := by
    dsimp only [all]
    rw [cond_join h (b ∪ x ∪ y) z t, cond_join h (b ∪ x) y t, cond_join h b x t,
      facts.oneT, facts.twoT, facts.threeT, facts.exchange2, facts.exchange3]
    linarith
  have hA : cond h all (a ∪ t) ≤ 4 * cond h b (a ∪ t) := by
    have ha1 := cond_subadditive h hh b x (a ∪ t)
    have ha2 := cond_subadditive h hh (b ∪ x) y (a ∪ t)
    have ha3 := cond_subadditive h hh (b ∪ x ∪ y) z (a ∪ t)
    rw [facts.oneA] at ha1
    rw [facts.twoA] at ha2
    rw [facts.threeA] at ha3
    dsimp only [all]
    linarith
  have hD : cond h all (d ∪ t) ≤ 4 * cond h b (d ∪ t) := by
    have hd1 := cond_subadditive h hh b x (d ∪ t)
    have hd2 := cond_subadditive h hh (b ∪ x) y (d ∪ t)
    have hd3 := cond_subadditive h hh (b ∪ x ∪ y) z (d ∪ t)
    rw [facts.oneD] at hd1
    rw [facts.twoD] at hd2
    rw [facts.threeD] at hd3
    dsimp only [all]
    linarith
  have lower : 4 * cmi h b a t - 3 * ρ - 6 * (α + β) ≤ information := by
    simp only [information, mutual_cond]
    linarith
  have upper : information ≤ cmi h d a t + 4 * β := by
    have addD := mutual_add_left h hh a d all t
    have residual : cmi h all a (d ∪ t) ≤ 4 * β := by
      rw [mutual_cond, show a ∪ (d ∪ t) = a ∪ d ∪ t from (Finset.union_assoc a d t).symm]
      have independence : cond h all (a ∪ d ∪ t) = 4 * cond h b (a ∪ d ∪ t) := facts.totalAD
      rw [independence]
      simp only [β, mutual_cond, Finset.union_assoc]
      linarith
    dsimp only [information]
    linarith
  have result := fourSampleArithmetic (cmi h b a t) (cmi h d a t) ρ α β information lower upper
  rw [mutual_symm h b a t, mutual_symm h d a t] at result
  exact result

#print axioms fourSamples

end CircleInformation
