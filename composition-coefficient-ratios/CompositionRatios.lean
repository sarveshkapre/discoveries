module

public import CompositionComparison
public import CompositionSeries

@[expose] public section

namespace CompositionRatios

open Finset Filter PowerSeries
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000 in
theorem normalized_ratio {r p q : ℝ} {b : ℕ → ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hb : Recurrence r p q b) :
    Tendsto (fun n => b (n+1)/b n) atTop (𝓝 1) := by
  obtain ⟨D,hD⟩ := polynomial_bounds hr hr' hp hq hpq hb
  have hb0 (n : ℕ) : 0 < b n := (div_pos hr (by positivity)).trans_le (hD n).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨rate,hRate0,hRate1,hnear⟩ :=
    eventual_draw_difference hr hr' hp hq hpq (fun n => (hb0 n).le)
      (fun n => (hD n).2) (show 0 < ε/2 by positivity)
  let error (n : ℕ) : ℝ := (2/(r*rate))*(((n:ℝ)+2)^(D+D+2)*rate^(n+2))
  have herr : Tendsto error atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (D+D+2)
      (show |rate| < 1 by rwa [abs_of_pos hRate0])).comp (tendsto_add_atTop_nat 2)
    simpa [error, Function.comp_def] using ht.const_mul (2/(r*rate))
  have hsmall : ∀ᶠ n in atTop, error n < ε/2 := herr.eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ), hnear, hsmall] with n hn hcompare herrn
  let L : ℕ := n+2
  let s := (range L).product (range L)
  have hSum0 : b n = ∑ jk ∈ s, draw r p q b n jk := sum_draw hb n L hn (by dsimp [L]; omega)
  have hSum1 : b (n+1) = ∑ jk ∈ s, draw r p q b (n+1) jk :=
    sum_draw hb (n+1) L (by omega) (by dsimp [L]; omega)
  have htot : |b (n+1)-b n| ≤ (ε/2)*b n +
      2*((n:ℝ)+2)^D*rate^(n+1)*((n:ℝ)+2)^2 := by
    calc
      _ = |∑ jk ∈ s, (draw r p q b (n+1) jk-draw r p q b n jk)| := by
        rw [sum_sub_distrib, ← hSum1, ← hSum0]
      _ ≤ ∑ jk ∈ s, |draw r p q b (n+1) jk-draw r p q b n jk| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le s
          (fun jk => draw r p q b (n+1) jk-draw r p q b n jk)
      _ ≤ ∑ jk ∈ s, ((ε/2)*draw r p q b n jk + 2*((n:ℝ)+2)^D*rate^(n+1)) := by
        apply sum_le_sum
        intro jk hjk
        have hmem := Finset.mem_product.mp hjk
        exact hcompare jk.1 (by have := mem_range.mp hmem.1; dsimp [L] at this; omega)
          jk.2 (by have := mem_range.mp hmem.2; dsimp [L] at this; omega)
      _ = _ := by
        rw [sum_add_distrib, ← Finset.mul_sum, ← hSum0, sum_const, nsmul_eq_mul]
        have hs : s.card = L*L := by
          change (range L ×ˢ range L).card = L*L
          rw [card_product, card_range]
        rw [hs]
        simp only [Nat.cast_mul, L, Nat.cast_add, Nat.cast_ofNat, pow_two]
        ring
  have hbase : r/((n:ℝ)+2)^D ≤ b n := by
    apply (div_le_div_of_nonneg_left hr.le (by positivity) ?_).trans (hD n).1
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have her0 : 0 ≤ error n := by dsimp [error]; positivity
  have hep : 2*((n:ℝ)+2)^D*rate^(n+1)*((n:ℝ)+2)^2 ≤ error n*b n := by
    have hf := mul_le_mul_of_nonneg_left hbase her0
    refine le_trans ?_ hf
    change _ ≤ (2/(r*rate))*(((n:ℝ)+2)^(D+D+2)*rate^(n+2))*(r/((n:ℝ)+2)^D)
    apply le_of_eq
    simp only [pow_add, pow_one]
    have hL0 : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp [hr.ne', hRate0.ne', hL0]
  change dist (b (n+1)/b n) 1 < ε
  rw [Real.dist_eq, show b (n+1)/b n-1 = (b (n+1)-b n)/b n by field_simp [(hb0 n).ne'],
    abs_div, abs_of_pos (hb0 n)]
  apply (div_lt_iff₀ (hb0 n)).mpr
  exact htot.trans_lt (by nlinarith [mul_lt_mul_of_pos_right herrn (hb0 n)])

theorem ratio_limit {A : Series} {r α β : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α*r+β*r^2=1)
    (h0 : constantCoeff A = 1) (hA : (1-X)*A=A.subst (steps α β)) :
    Tendsto (fun n => coeff (n+1) A / coeff n A) atTop (𝓝 r⁻¹) := by
  have hb : Recurrence r (α*r) (β*r^2) (fun n => r^n*coeff n A) := normalized_recurrence h0 hA
  have hlim := normalized_ratio hr hr' (by positivity) (by positivity) hsum hb
  have hscaled := hlim.const_mul r⁻¹
  rw [mul_one] at hscaled
  convert hscaled using 1
  ext n
  by_cases hn : coeff n A = 0
  · simp [hn]
  · rw [pow_succ]
    field_simp [hr.ne', hn]

#print axioms ratio_limit

end
end CompositionRatios
