module

public import CompositionBounds
public import CompositionNear

@[expose] public section

namespace CompositionRatios

open Finset Filter
open scoped Topology

noncomputable section

def draw (r p q : ℝ) (b : ℕ → ℝ) (n : ℕ) (jk : ℕ × ℕ) : ℝ :=
  if jk.1 ≤ n then r^jk.1 * b jk.2 * weight p q jk.2 (n-jk.1) else 0

theorem sum_draw {r p q : ℝ} {b : ℕ → ℝ} (hb : Recurrence r p q b)
    (n L : ℕ) (hn : 0 < n) (hL : n+1 ≤ L) :
    b n = ∑ jk ∈ (range L).product (range L), draw r p q b n jk := by
  change b n = ∑ jk ∈ range L ×ˢ range L, draw r p q b n jk
  rw [hb.equation n hn, Finset.sum_product]
  have houter :
      (∑ j ∈ range (n+1), ∑ k ∈ range L, draw r p q b n (j,k)) =
        ∑ j ∈ range L, ∑ k ∈ range L, draw r p q b n (j,k) := by
    apply sum_subset (range_mono hL)
    intro j _ hj
    have hj' : ¬j ≤ n := fun h => hj (mem_range.mpr (Nat.lt_succ_iff.mpr h))
    simp [draw,hj']
  rw [← houter]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Finset.mul_sum]
  simp only [draw, if_pos hj', mul_assoc]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have hkn : ¬ k < n/2+1 := fun h => hk (mem_range.mpr h)
  simp only [weight_zero_left (show n-j < 2*k by omega), mul_zero]

theorem eventual_draw_difference {r p q : ℝ} {b : ℕ → ℝ} {D : ℕ}
    (hr : 0 < r) (hr' : r < 1) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hb : ∀ n, 0 ≤ b n) (hbD : ∀ n : ℕ, b n ≤ ((n:ℝ)+1)^D) {ε : ℝ} (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1, ∀ k ≤ n+1,
        |draw r p q b (n+1) (j,k) - draw r p q b n (j,k)| ≤
          ε*draw r p q b n (j,k) + 2*((n:ℝ)+2)^D*rate^(n+1) := by
  let η : ℝ := min (1/8) (min (p/24) (min (q/24) (ε*p*q/16)))
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη8 : η ≤ 1/8 := min_le_left _ _
  have hηp : η ≤ p/24 := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ q/24 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η ≤ ε*p*q/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨tailRate, ht0, ht1, htail⟩ :=
    exponential_weights hp hq hpq (show 0 < η/2 by positivity) (show η/2 < 1 by linarith)
  let geometricRate := r^η
  have hg0 : 0 < geometricRate := Real.rpow_pos_of_pos hr _
  have hg1 : geometricRate < 1 := Real.rpow_lt_one hr.le hr' hη
  let rate := max geometricRate tailRate
  have hrt0 : 0 < rate := hg0.trans_le (le_max_left _ _)
  have hrt1 : rate < 1 := max_lt hg1 ht1
  refine ⟨rate,hrt0,hrt1,?_⟩
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ t : ℕ in atTop, 4 ≤ t ∧ 2 ≤ η*(t:ℝ) ∧ 16 ≤ ε*q*(t:ℝ) := by
    filter_upwards [eventually_ge_atTop (4:ℕ), hNat.eventually_ge_atTop (2/η),
      hNat.eventually_ge_atTop (16/(ε*q))] with t ht ht' ht''
    exact ⟨ht, by have := (div_le_iff₀ hη).mp ht'; linarith,
      by have := (div_le_iff₀ (mul_pos hε hq)).mp ht''; linarith⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hlarge,
    (tendsto_add_atTop_nat 1).eventually htail] with n hn hnTail j hj k hk
  let t : ℕ := n+1
  have ht4 : (4:ℝ) ≤ (t:ℝ) := by exact_mod_cast hn.1
  have htpos : 0 < (t:ℝ) := by linarith
  have hηt : η*(t:ℝ) ≤ (t:ℝ)/8 := by
    have := mul_le_mul_of_nonneg_right hη8 htpos.le
    linarith
  let M : ℝ := ((n:ℝ)+2)^D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbM : b k ≤ M := by
    apply (hbD k).trans
    dsimp [M]
    have hcast : (k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hk
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have draw_nonneg (m : ℕ) : 0 ≤ draw r p q b m (j,k) := by
    simp only [draw]
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg hr.le _) (hb k))
        (weight_nonneg hp.le hq.le _ _)
    · rfl
  have draw_le (m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hpow : r^j ≤ x) (hw : j ≤ m → weight p q k (m-j) ≤ y) :
      draw r p q b m (j,k) ≤ M*x*y := by
    unfold draw
    split
    · rename_i h
      change r^j*b k*weight p q k (m-j) ≤ M*x*y
      rw [mul_comm M x]
      exact mul_le_mul (mul_le_mul hpow hbM (hb k) hx) (hw h)
        (weight_nonneg hp.le hq.le _ _) (mul_nonneg hx hM)
    · positivity
  have bad (h₀ : draw r p q b n (j,k) ≤ M*rate^t)
      (h₁ : draw r p q b (n+1) (j,k) ≤ M*rate^t) :
      |draw r p q b (n+1) (j,k)-draw r p q b n (j,k)| ≤
        ε*draw r p q b n (j,k)+2*M*rate^t := by
    have ha := abs_sub_le (draw r p q b (n+1) (j,k)) 0 (draw r p q b n (j,k))
    simp only [sub_zero, zero_sub, abs_neg] at ha
    rw [abs_of_nonneg (draw_nonneg (n+1)), abs_of_nonneg (draw_nonneg n)] at ha
    linarith [mul_nonneg hε.le (draw_nonneg n)]
  change _ ≤ ε*draw r p q b n (j,k)+2*M*rate^t
  by_cases hlate : η*(t:ℝ) ≤ (j:ℝ)
  · have hgeo : r^j ≤ geometricRate^t := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      change r^(j:ℝ) ≤ (r^η)^(t:ℝ)
      rw [← Real.rpow_mul hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr'.le hlate
    have hpow : r^j ≤ rate^t :=
      hgeo.trans (pow_le_pow_left₀ hg0.le (le_max_left _ _) _)
    have bd (m : ℕ) : draw r p q b m (j,k) ≤ M*rate^t := by
      simpa only [mul_one] using draw_le m (rate^t) 1 (pow_nonneg hrt0.le _) zero_le_one hpow
        (fun _ => weight_le_one hp.le hq.le hpq _ _)
    exact bad (bd n) (bd (n+1))
  have hjn : j ≤ n := by
    by_contra! h
    have htj : j = t := by dsimp [t]; omega
    rw [htj] at hlate
    linarith
  let m := n-j
  have hm1 : n+1-j=m+1 := by dsimp [m]; omega
  by_cases hfar : η*(t:ℝ) ≤ |(m:ℝ)-(2+q)*k|
  · have hdist :
        |(m:ℝ)-(2+q)*k| ≤ |((m+1:ℕ):ℝ)-(2+q)*k|+1 := by
      have h := abs_sub_le (((m+1:ℕ):ℝ)-(2+q)*k) 0 (1:ℝ)
      simp only [sub_zero, zero_sub, abs_neg] at h
      rw [abs_one] at h
      rw [show ((m+1:ℕ):ℝ)-(2+q)*k-1=(m:ℝ)-(2+q)*k by push_cast; ring] at h
      exact h
    have hdist₀ : η/2*(t:ℝ) ≤ |(m:ℝ)-(2+q)*k| := by
      nlinarith [mul_nonneg hη.le htpos.le]
    have hdist₁ : η/2*(t:ℝ) ≤ |((m+1:ℕ):ℝ)-(2+q)*k| := by linarith [hn.2.1]
    have htw₀ : weight p q k m ≤ rate^t := (hnTail k hk m hdist₀).trans
      (pow_le_pow_left₀ ht0.le (le_max_right _ _) _)
    have htw₁ : weight p q k (m+1) ≤ rate^t := (hnTail k hk (m+1) hdist₁).trans
      (pow_le_pow_left₀ ht0.le (le_max_right _ _) _)
    have hrj : r^j ≤ 1 := pow_le_one₀ hr.le hr'.le
    apply bad
    · simpa only [mul_one] using draw_le n 1 (rate^t) zero_le_one
        (pow_nonneg hrt0.le _) hrj (fun _ => htw₀)
    · simpa only [mul_one] using draw_le (n+1) 1 (rate^t) zero_le_one
        (pow_nonneg hrt0.le _) hrj (fun _ => by rw [hm1]; exact htw₁)
  have hnear : |(m:ℝ)-(2+q)*k| ≤ η*(t:ℝ) := le_of_lt (lt_of_not_ge hfar)
  have hmk : (m:ℝ)+(j:ℝ) = (t:ℝ)-1 := by
    dsimp [m,t]
    rw [Nat.cast_sub hjn, Nat.cast_add, Nat.cast_one]
    ring
  have hq1 : q ≤ 1 := by linarith [hp.le]
  have hqk : q*(k:ℝ) ≤ (k:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hq1
  have hkl : (t:ℝ)/6 ≤ (k:ℝ) := by
    have hnear' := (abs_le.mp hnear).2
    linarith
  have hrel := near_adjacent hp hq hpq hε hηp hηq hηε
    (show 0 < t by dsimp [t]; omega) hkl hn.2.2 hnear
  simp only [draw, if_pos hjn, if_pos hj, hm1]
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (hb k))]
  calc
    _ ≤ (r^j*b k) * (ε * weight p q k m) :=
      mul_le_mul_of_nonneg_left hrel (mul_nonneg (pow_nonneg hr.le _) (hb k))
    _ = ε*(r^j*b k*weight p q k m) := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

end
end CompositionRatios
