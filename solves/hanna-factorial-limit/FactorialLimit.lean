import Convergence
import Source
import Weights

namespace HannaFactorial

open Filter Finset
open scoped Topology

noncomputable section

def normalized (a : ℕ → ℤ) (n : ℕ) : ℝ := 8 * (a n : ℝ) / scale n

private theorem source_real {a : ℕ → ℤ} (ha : Satisfies a) {n : ℕ} (hn : 2 ≤ n) :
    (a n : ℝ) = (4 * (n : ℝ) ^ 2 - 1) *
      ((a (n - 1) : ℝ) + ∑ j ∈ Icc 2 (n - 1), (a (n - j) : ℝ) * (a j : ℝ) * coefficientRatio j) := by
  have main := congrArg (Rat.castHom ℝ) (ha.2 n hn)
  simp only [map_mul, map_add, map_div₀, map_sum] at main
  simp only [Rat.coe_castHom, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat] at main
  have cast_factor {k : ℕ} (hk : 2 ≤ k) :
      ((4 * k ^ 2 - 1 : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 - 1 := by
    have hp : 0 < k ^ 2 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * k ^ 2)]
    push_cast
    rfl
  rw [cast_factor hn] at main
  rw [main]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [cast_factor (mem_Icc.mp hj).1]
  unfold coefficientRatio
  ring

private theorem normalized_nonneg {a : ℕ → ℤ} (ha : Satisfies a) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ normalized a n := by
  unfold normalized
  rw [source_eq_term ha hn]
  push_cast
  exact div_nonneg (by positivity) (scale_pos n).le

private theorem two_value {a : ℕ → ℤ} (ha : Satisfies a) : normalized a 2 = 5 / 8 := by
  have hterm : (term 2).1 = 15 := by decide +kernel
  unfold normalized scale
  rw [source_eq_term ha (by decide : 1 ≤ (2 : ℕ)), hterm]
  norm_num [Nat.factorial]

private theorem seed_bound {a : ℕ → ℤ} (ha : Satisfies a) : normalized a 64 ≤ 7 / 4 := by
  have h : 32 * ((term 64).1 : ℝ) ≤ 7 * (4 : ℝ)^64 * (64 : ℕ).factorial * (65 : ℕ).factorial := by
    exact_mod_cast seed_certificate
  unfold normalized
  rw [source_eq_term ha (by decide : 1 ≤ (64 : ℕ))]
  push_cast
  apply (div_le_iff₀ (scale_pos 64)).2
  change 8 * ((term 64).1 : ℝ) ≤ (7 / 4) *
    ((4 : ℝ)^64 * (64 : ℕ).factorial * (65 : ℕ).factorial)
  calc
    _ = (32 * ((term 64).1 : ℝ)) / 4 := by ring
    _ ≤ (7 * (4 : ℝ)^64 * (64 : ℕ).factorial * (65 : ℕ).factorial) / 4 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

private theorem endpoint {n : ℕ} (hn : 3 ≤ n) :
    (4 * (n : ℝ) ^ 2 - 1) * (1 + coefficientRatio (n - 1)) * scale (n - 1) / scale n = 1 + delta n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℝ) < n := by linarith
  have hs := scale_succ (n - 1)
  have hi : n - 1 + 1 = n := by omega
  rw [hi, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs
  have hs' : scale n = 4 * (n : ℝ) * (n + 1 : ℝ) * scale (n - 1) := by
    convert hs using 1
    ring
  rw [hs', coefficientRatio, delta, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpoly : 0 < 4 * ((n : ℝ) - 1) ^ 2 - 1 := by nlinarith
  have hlinear : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hlinear' : (-3 + (n : ℝ) * 2) ≠ 0 := by linarith
  field_simp [hpoly.ne', hlinear.ne', hlinear', (scale_pos (n - 1)).ne']
  ring_nf
  field_simp [hlinear', hlinear.ne']
  ring

private theorem normalized_step {a : ℕ → ℤ} (ha : Satisfies a) {n : ℕ} (hn : 3 ≤ n) :
    normalized a n = (1 + delta n) * normalized a (n - 1) +
      ∑ j ∈ Icc 2 (n - 2), weight n j * normalized a j * normalized a (n - j) := by
  have hset : Icc 2 (n - 1) = insert (n - 1) (Icc 2 (n - 2)) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hl : n - (n - 1) = 1 := by omega
  have hstep := source_real ha (show 2 ≤ n by omega)
  rw [hset, sum_insert (by simp; omega), hl, ha.1, Int.cast_one, one_mul] at hstep
  have a_recover (j : ℕ) : (a j : ℝ) = scale j * normalized a j / 8 := by
    unfold normalized
    field_simp [(scale_pos j).ne']
  have hleft : (8 : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / scale n *
      ((a (n - 1) : ℝ) + (a (n - 1) : ℝ) * coefficientRatio (n - 1)) =
      (1 + delta n) * normalized a (n - 1) := by
    rw [← endpoint hn]
    conv_lhs => rw [a_recover (n - 1)]
    ring
  have hinterior : (8 : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / scale n *
      (∑ j ∈ Icc 2 (n - 2), (a (n - j) : ℝ) * (a j : ℝ) * coefficientRatio j) =
      ∑ j ∈ Icc 2 (n - 2), weight n j * normalized a j * normalized a (n - j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := (mem_Icc.mp hj).2.trans (Nat.sub_le n 2)
    conv_lhs => rw [a_recover (n - j), a_recover j]
    calc
      _ = (4 * (n : ℝ) ^ 2 - 1) * coefficientRatio j * (scale j * scale (n - j) / scale n) / 8 *
          normalized a j * normalized a (n - j) := by ring
      _ = _ := by
        rw [scale_ratio hjn, weight]
        have hc : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
        field_simp
  unfold normalized at hleft hinterior ⊢
  rw [hstep, ← hleft, ← hinterior]
  ring

private theorem normalized_increases {a : ℕ → ℤ} (ha : Satisfies a) {n : ℕ} (hn : 2 ≤ n) :
    normalized a n ≤ normalized a (n + 1) := by
  rw [normalized_step ha (show 3 ≤ n + 1 by omega), Nat.add_sub_cancel]
  have hδ := (delta_bounds (show 3 ≤ n + 1 by omega)).1
  have hpos := normalized_nonneg ha (show 1 ≤ n by omega)
  have hs : 0 ≤ ∑ j ∈ Icc 2 (n + 1 - 2),
      weight (n + 1) j * normalized a j * normalized a (n + 1 - j) := by
    apply sum_nonneg
    intro j hj
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have hw := weight_nonneg hl (by omega : j ≤ n + 1)
    have hx := normalized_nonneg ha (by omega : 1 ≤ j)
    have hy := normalized_nonneg ha (by omega : 1 ≤ n + 1 - j)
    positivity
  nlinarith [mul_nonneg hδ hpos]

private theorem compare {a : ℕ → ℤ} (ha : Satisfies a) {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    normalized a k ≤ normalized a l := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih => exact ih.trans (normalized_increases ha (hk.trans hkl))

private theorem tail_step {a : ℕ → ℤ} (ha : Satisfies a) (n : ℕ) (hn : 65 ≤ n)
    (hind : ∀ k, 2 ≤ k → k < n → normalized a k ≤ 3) :
    normalized a n ≤ (1 + 25 / ((n : ℝ) * (n - 1 : ℕ))) * normalized a (n - 1) := by
  have hw := weight_sum_bound (show 32 ≤ n by omega)
  have hδ := (delta_bounds (show 3 ≤ n by omega)).2
  have hpos := normalized_nonneg ha (show 1 ≤ n - 1 by omega)
  have hsum : ∑ j ∈ Icc 2 (n - 2), weight n j * normalized a j * normalized a (n - j) ≤
      (∑ j ∈ Icc 2 (n - 2), weight n j) * (3 * normalized a (n - 1)) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have ha₁ := hind j hl (by omega)
    have ha₂ := compare ha (by omega : 2 ≤ n - j) (by omega : n - j ≤ n - 1)
    have hj₁ := normalized_nonneg ha (by omega : 1 ≤ j)
    have hj₂ := normalized_nonneg ha (by omega : 1 ≤ n - j)
    have hweight := weight_nonneg hl (by omega : j ≤ n)
    rw [mul_assoc]
    gcongr
  rw [normalized_step ha (show 3 ≤ n by omega)]
  have h₁ := mul_le_mul_of_nonneg_right (by linarith only [hδ] :
    1 + delta n ≤ 1 + 1 / ((n : ℝ) * (n - 1 : ℕ))) hpos
  have h₂ := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 3 * normalized a (n - 1))
  calc
    _ ≤ (1 + 1 / ((n : ℝ) * (n - 1 : ℕ))) * normalized a (n - 1) +
        8 / ((n : ℝ) * (n - 1 : ℕ)) * (3 * normalized a (n - 1)) :=
      add_le_add h₁ (hsum.trans h₂)
    _ = _ := by ring

/-- Hanna's factorial limit for the defining recurrence of OEIS A396846. -/
theorem hanna_factorial_limit (a : ℕ → ℤ) (ha : Satisfies a) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => (a n : ℝ) /
      (4 ^ n * n.factorial * (n + 1).factorial)) atTop (𝓝 L) := by
  obtain ⟨L, hL, h⟩ := converges_under_envelope (normalized a)
    (fun _ hn => normalized_nonneg ha hn) (fun _ hn => normalized_increases ha hn)
    (two_value ha).ge (seed_bound ha) (fun n hn hind => tail_step ha n hn hind)
  refine ⟨L / 8, by positivity, ?_⟩
  have h' := h.div_const (8 : ℝ)
  convert h' using 1
  ext n
  unfold normalized scale
  ring

#print axioms hanna_factorial_limit

end

end HannaFactorial
