import CircleFourSampleChain
import CircleFiniteProbability

open scoped BigOperators

namespace CircleGap

/-- For one output symbol, independence of two draws from the same random
kernel says its second moment equals the square of its mean. -/
theorem kernel_constant_on_support {D : Type*} [Fintype D]
    (w q : D → ℝ) (hw : ∀ d, 0 ≤ w d) (norm : ∑ d, w d = 1)
    (p : ℝ) (mean : ∑ d, w d * q d = p)
    (diag : ∑ d, w d * (q d)^2 = p^2) (d : D) (hd : 0 < w d) :
    q d = p := by
  classical
  have variance : ∑ x, w x * (q x - p)^2 = 0 := calc
    _ = ∑ x, ((w x * (q x)^2 - (w x * q x) * (2*p)) + w x * p^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, norm, mean, diag]
      ring
  have le : w d * (q d - p)^2 ≤ ∑ x, w x * (q x - p)^2 :=
    Finset.single_le_sum (fun x _ => mul_nonneg (hw x) (sq_nonneg _)) (Finset.mem_univ d)
  rw [variance] at le
  have z : (q d - p)^2 ≤ 0 := by
    by_contra! positive
    exact (not_lt_of_ge le) (mul_pos hd positive)
  nlinarith [sq_nonneg (q d - p)]

open CircleInformation

/-- Retain both conditional total-correlation terms in the four-sample bound. -/
theorem four_samples_with_slack {ι : Type*} [DecidableEq ι]
    (h : Finset ι → ℝ) (hh : IsShannon h) (a b c d e t x y z : Finset ι)
    (f : FourSampleFacts h a b c d e t x y z) :
    let v := b ∪ x ∪ y ∪ z
    let ka := 4 * cond h b (a ∪ t) - cond h v (a ∪ t)
    let kd := 4 * cond h b (d ∪ t) - cond h v (d ∪ t)
    4 * cmi h a b t + ka + kd ≤ cmi h a d t +
      3 * (cmi h a c t + cmi h b e (c ∪ t) + cmi h a d (c ∪ (e ∪ t))) +
      6 * cmi h b d (a ∪ t) + 10 * cmi h b a (d ∪ t) := by
  let v := b ∪ x ∪ y ∪ z
  let ρ := cmi h a c t + cmi h b e (c ∪ t) + cmi h a d (c ∪ (e ∪ t))
  let α := cmi h b d (a ∪ t)
  let β := cmi h b a (d ∪ t)
  have c1 : cmi h x b t ≤ ρ + α + β :=
    copyCorrelation h hh a b c d e x t α β f.alpha1 f.beta1
  have c2 : cmi h (x ∪ y) b t ≤ ρ + 2*α + 2*β :=
    copyCorrelation h hh a b c d e (x ∪ y) t (2*α) (2*β) f.alpha2 f.beta2
  have c3 : cmi h (x ∪ y ∪ z) b t ≤ ρ + 3*α + 3*β :=
    copyCorrelation h hh a b c d e (x ∪ y ∪ z) t (3*α) (3*β) f.alpha3 f.beta3
  have join (s u : Finset ι) :
      cond h (s ∪ u) t = cond h s t + cond h u t - cmi h u s t := by
    simp only [CircleInformation.cond, cmi, Finset.union_comm u s]
    ring
  have sum : 4 * cond h b t - 3*ρ - 6*(α+β) ≤ cond h v t := by
    dsimp only [v]
    rw [join (b ∪ x ∪ y) z, join (b ∪ x) y, join b x,
      f.oneT, f.twoT, f.threeT, f.exchange2, f.exchange3]
    linarith
  have upper := mutual_add_left h hh a d v t
  rw [mutual_cond h v a t, mutual_cond h v a (d ∪ t),
      show a ∪ (d ∪ t) = a ∪ d ∪ t from (Finset.union_assoc a d t).symm] at upper
  have indep : cond h v (a ∪ d ∪ t) = 4 * cond h b (a ∪ d ∪ t) := f.totalAD
  rw [indep] at upper
  change 4 * cmi h a b t + (4 * cond h b (a ∪ t) - cond h v (a ∪ t)) +
      (4 * cond h b (d ∪ t) - cond h v (d ∪ t)) ≤ cmi h a d t + 3*ρ + 6*α + 10*β
  rw [mutual_symm h a b t, mutual_symm h a d t, mutual_cond h b a t]
  simp only [β, mutual_cond h b a (d ∪ t)] at sum ⊢
  rw [Finset.union_assoc a d t] at upper
  linarith

#print axioms kernel_constant_on_support
#print axioms four_samples_with_slack

end CircleGap
