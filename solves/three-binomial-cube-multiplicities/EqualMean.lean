import CubeMoments

/-! A seven-moment consequence of Aargau's centered mixture lemma in L-gct-234. -/
namespace EqualMean

open Polynomial PEqualNP.Outside.L_gct_234.SparseCubes
open scoped BigOperators

/-- The weighted cube moments of the normalized arms equal the polynomial moment. -/
private theorem normalized_total (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r t : ℝ)
    (hn : ∀ i, (g i).value r ≠ 0) (n : ℕ) :
    (∑ i, (s i * ((g i).value r)^3) *
      Chart.rawMoment ((g i).mean r - t) ((g i).variance r) ((g i).skew r) n) =
      moment (3*t) r n (total s g) := by
  rw [total, moment_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [moment_C_mul, arm_normalized _ _ _ _ (hn i)]
  simp only [Arm.value, mul_assoc]

/-- With a third centered arm of zero variance, degrees 2, 3 and 4
force the two remaining variances to vanish as well. -/
private theorem flat_pair {a b c u v σ τ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : a+b+c = 0) (h2 : a*u + b*v = 0) (h3 : a*u*σ + b*v*τ = 0)
    (h4 : a*u*(σ^2+7*u) + b*v*(τ^2+7*v) = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    by_contra hu
    have hprod := mul_ne_zero ha hu
    have skew : σ = τ := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_left hprod
      linear_combination h3 - τ*h2
    subst τ
    have eqv : u = v := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_left hprod
      linear_combination (h4 - σ^2*h2)/7 - v*h2
    rw [← eqv] at h2
    have hab : a+b ≠ 0 := fun h => hc (by linarith)
    exact (mul_ne_zero hab hu) (by linear_combination h2)
  exact ⟨hu, (mul_eq_zero.mp (by simpa [hu] using h2 : b*v = 0)).resolve_left hb⟩

private theorem zero_variance_chart (s : ℝ) (n : ℕ) : Chart.rawMoment 0 0 s n = 0^n := by
  simpa [cubeFour] using (normalized_cubeFour 1 0 s n).symm

private theorem flat_moments (m V S : Fin 3 → ℝ) (hm : ∀ i, m i ≠ 0)
    (flat : ∃ i, V i = 0)
    (H : ∀ n ≤ 6, ∑ i, m i * Chart.rawMoment 0 (V i) (S i) n = 0)
    (n : ℕ) : ∑ i, m i * Chart.rawMoment 0 (V i) (S i) n = 0 := by
  obtain ⟨i, hi⟩ := flat
  let e := Equiv.swap i (2 : Fin 3)
  have hz : V (e 2) = 0 := by simpa [e] using hi
  have reindex (k : ℕ) := Equiv.sum_comp e (fun j => m j * Chart.rawMoment 0 (V j) (S j) k)
  have E (k : ℕ) (hk : k ≤ 6) :
      m (e 0) * centeredCubeMoment k (S (e 0)) (V (e 0)) +
      m (e 1) * centeredCubeMoment k (S (e 1)) (V (e 1)) +
      m (e 2) * centeredCubeMoment k (S (e 2)) 0 = 0 := by
    simpa only [Fin.sum_univ_three, centered_raw _ _ k hk, hz] using (reindex k).trans (H k hk)
  have mass : m (e 0) + m (e 1) + m (e 2) = 0 := by simpa [centeredCubeMoment] using E 0 (by decide)
  have h2 := E 2 (by decide)
  have h3 := E 3 (by decide)
  have h4 := E 4 (by decide)
  norm_num [centeredCubeMoment] at h2 h3 h4
  obtain ⟨hz0,hz1⟩ := flat_pair (u := V (e 0)) (v := V (e 1))
    (σ := S (e 0)) (τ := S (e 1)) (hm _) (hm _) (hm _) mass
    (by linear_combination h2/3) (by linear_combination h3/3) (by linear_combination h4/3)
  rw [← reindex n, Fin.sum_univ_three, hz0, hz1, hz]
  simp only [zero_variance_chart, ← add_mul, mass, zero_mul]

/-- At the common normalized mean, moments zero through six suffice to force identity. -/
theorem zero_of_seven_equal_mean (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ) (hr : r ≠ 0)
    (hs : ∀ i, s i ≠ 0) (hn : ∀ i, (g i).value r ≠ 0)
    (he : ∀ i, (g i).mean r = (g 0).mean r)
    (hl : ∀ n ≤ 6, moment (3 * (g 0).mean r) r n (total s g) = 0) : total s g = 0 := by
  let m := fun i => s i * ((g i).value r)^3
  let V := fun i => (g i).variance r
  let S := fun i => (g i).skew r
  have hm (i) : m i ≠ 0 := mul_ne_zero (hs i) (pow_ne_zero _ (hn i))
  have raw (n : ℕ) :
      m 0 * Chart.rawMoment 0 (V 0) (S 0) n + m 1 * Chart.rawMoment 0 (V 1) (S 1) n +
      m 2 * Chart.rawMoment 0 (V 2) (S 2) n = moment (3 * (g 0).mean r) r n (total s g) := by
    simpa only [Fin.sum_univ_three, he, sub_self, m, V, S] using
      normalized_total s g r ((g 0).mean r) hn n
  have hm0 : m 0 + m 1 + m 2 = 0 := by
    simpa [Chart.rawMoment] using (raw 0).trans (hl 0 (by decide))
  by_cases hv : ∀ i, V i ≠ 0
  · obtain ⟨p, hp, hq, mix⟩ := mixtureWeights _ _ _ (hm 0) (hm 1) (hm 2) hm0
    obtain ⟨s0, s1, v0, v1⟩ := equalMean_mixture p (S 0) (S 1) (S 2) (V 0) (V 1) (V 2)
      hp hq (hv 0) (hv 1) (hv 2) (by
        intro n hn'
        apply mix
        simpa only [← centered_raw _ _ n hn'] using (raw n).trans (hl n hn'))
    apply eq_zero_of_moments (3 * (g 0).mean r) r hr
    intro n _
    rw [← raw n, s0, s1, v0, v1, ← add_mul, ← add_mul, hm0, zero_mul]
  · push Not at hv
    apply eq_zero_of_moments (3 * (g 0).mean r) r hr
    intro n _
    rw [← normalized_total s g r _ hn n]
    simp only [he, sub_self]
    apply flat_moments m V S hm hv _ n
    intro k hk
    simpa only [Fin.sum_univ_three] using (raw k).trans (hl k hk)

/-- Already a collision of two means bounds the root order of a nonzero total by six. -/
theorem order_le_six_of_mean_collision (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hs : ∀ i, s i ≠ 0)
    (hn : ∀ i, (g i).value r ≠ 0) (hP : total s g ≠ 0)
    (collision : ¬Function.Injective (fun i => (g i).mean r)) :
    (total s g).rootMultiplicity r ≤ 6 := by
  by_contra! high
  have vanish (t : ℝ) (n : ℕ) (h : n ≤ 6) : moment (3*t) r n (total s g) = 0 :=
    moment_eq_zero_of_lt_rootMultiplicity _ _ _ (by omega)
  let m := fun i => s i * ((g i).value r)^3
  let x := fun i => (g i).mean r
  have hm (i) : m i ≠ 0 := mul_ne_zero (hs i) (pow_ne_zero _ (hn i))
  have raw (n : ℕ) (h : n ≤ 6) := (normalized_total s g r 0 hn n).trans (vanish 0 n h)
  have h0 : m 0 + m 1 + m 2 = 0 := by
    simpa only [m, Fin.sum_univ_three, Chart.rawMoment, mul_one] using raw 0 (by decide)
  have h1 : m 0*x 0 + m 1*x 1 + m 2*x 2 = 0 := by
    have h := raw 1 (by decide)
    simp only [Fin.sum_univ_three, Chart.rawMoment, sub_zero] at h
    dsimp only [m, x]
    linarith only [h]
  rcases three_nodes m x hm h0 h1 with he | hinj
  · exact hP (zero_of_seven_equal_mean s g r hr hs hn he (vanish _))
  · exact collision hinj

#print axioms zero_of_seven_equal_mean
#print axioms order_le_six_of_mean_collision
end EqualMean
