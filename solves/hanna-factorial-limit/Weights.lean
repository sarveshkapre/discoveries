import Mathlib

namespace HannaFactorial

open Finset

noncomputable section

def scale (n : ℕ) : ℝ := 4 ^ n * n.factorial * (n + 1).factorial

def coefficientRatio (j : ℕ) : ℝ := 4 * j / (4 * (j : ℝ) ^ 2 - 1)

def weight (n j : ℕ) : ℝ :=
  (4 * (n : ℝ) ^ 2 - 1) * coefficientRatio j * ((j : ℝ) + 1) * ((n - j : ℕ) + 1) /
  (8 * ((n : ℝ) + 1) * (n.choose j : ℝ) ^ 2)

def delta (n : ℕ) : ℝ := (6 * (n : ℝ) - 1) / (4 * n * (n + 1 : ℝ) * (2 * n - 3))

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_succ (n : ℕ) : scale (n + 1) = 4 * (n + 1 : ℝ) * (n + 2 : ℝ) * scale n := by
  unfold scale
  rw [show n + 1 + 1 = n + 2 by omega, Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ]
  push_cast
  ring

theorem scale_ratio {n j : ℕ} (hj : j ≤ n) :
    scale j * scale (n - j) / scale n =
      ((j : ℝ) + 1) * ((n - j : ℕ) + 1) / (((n : ℝ) + 1) * (n.choose j : ℝ) ^ 2) := by
  have hfac : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hpow : (4 : ℝ) ^ j * 4 ^ (n - j) = 4 ^ n := by rw [← pow_add, Nat.add_sub_of_le hj]
  unfold scale
  rw [Nat.factorial_succ j, Nat.factorial_succ (n - j), Nat.factorial_succ n]
  push_cast
  rw [← hfac, ← hpow]
  field_simp

theorem coefficientRatio_pos {j : ℕ} (hj : 2 ≤ j) : 0 < coefficientRatio j := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  unfold coefficientRatio
  apply div_pos (by positivity)
  nlinarith

theorem weight_nonneg {n j : ℕ} (h₁ : 2 ≤ j) (h₂ : j ≤ n) : 0 ≤ weight n j := by
  have hc := (coefficientRatio_pos h₁).le
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h₁.trans h₂
  have hf : 0 ≤ 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  unfold weight
  positivity

theorem delta_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ delta n ∧ delta n ≤ 1 / ((n : ℝ) * (n - 1 : ℕ)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by positivity
  have h₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h₃ : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have hden : (0 : ℝ) < 4 * n * (n + 1 : ℝ) * (2 * n - 3) := by positivity
  unfold delta
  refine ⟨div_nonneg (by linarith) hden.le, ?_⟩
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  apply (div_le_div_iff₀ hden (mul_pos hN h₁)).2
  have hx : (6 * (n : ℝ) - 1) * ((n : ℝ) - 1) ≤ 4 * (n + 1 : ℝ) * (2 * n - 3) := by
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  convert mul_le_mul_of_nonneg_left hx hN.le using 1 <;> ring

private theorem coefficientRatio_bound {j : ℕ} (hj : 2 ≤ j) : coefficientRatio j * (j + 1 : ℝ) ≤ 8 / 5 := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hden : 0 < 4 * (j : ℝ) ^ 2 - 1 := by nlinarith
  unfold coefficientRatio
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg ((j : ℝ) - 2)]

theorem weight_le_choose_bound {n j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    weight n j ≤ (4 * (n : ℝ) ^ 2 / 5) / (n.choose j : ℝ) ^ 2 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hj.trans hjn
  have hc := (coefficientRatio_pos hj).le
  have hchoose : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
  have hf : 0 ≤ 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  have he : ((n - j : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show n - j + 1 ≤ n + 1 by omega)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hs : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) + 1 := by positivity
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hchoose)).2
  have hm : (4 * (n : ℝ) ^ 2 - 1) * (coefficientRatio j * (j + 1 : ℝ)) * ((n - j : ℕ) + 1) ≤
      (4 * (n : ℝ) ^ 2) * (8 / 5) * ((n : ℝ) + 1) := by
    gcongr
    · linarith
    · exact coefficientRatio_bound hj
  convert mul_le_mul_of_nonneg_right hm (sq_nonneg (n.choose j : ℝ)) using 1 <;> ring

private theorem choose_lower {n j q : ℕ} (h₁ : q ≤ j) (h₂ : j + q ≤ n) :
    n.choose q ≤ n.choose j := by
  have mono : MonotoneOn n.choose (Set.Iic (n / 2)) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro k _ _ hk
    change k + 1 ≤ n / 2 at hk
    exact Nat.choose_le_succ_of_lt_half_left (by omega)
  by_cases hj : j ≤ n / 2
  · exact mono (by simpa using h₁.trans hj) (by simpa using hj) h₁
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact mono (by simp; omega) (by simp; omega) (by omega)

private theorem choose_three_real (n : ℕ) (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) / 6 := by
  have h : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h
  linarith

private theorem weight_bound_two {n j : ℕ} (hn : 32 ≤ n) (h₁ : 2 ≤ j) (h₂ : j + 2 ≤ n) :
    weight n j ≤ 16 / (5 * ((n : ℝ) - 1) ^ 2) := by
  have hb : (n.choose 2 : ℝ) ≤ n.choose j := by exact_mod_cast choose_lower h₁ h₂
  have hbp : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
  have hbase : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he := weight_le_choose_bound h₁ (by omega : j ≤ n)
  calc
    _ ≤ (4 * (n : ℝ) ^ 2 / 5) / (n.choose j : ℝ) ^ 2 := he
    _ ≤ (4 * (n : ℝ) ^ 2 / 5) / (n.choose 2 : ℝ) ^ 2 := by
      gcongr
    _ = _ := by
      rw [Nat.cast_choose_two]
      field_simp [ne_of_gt (sub_pos.mpr hbase)]
      ring

private theorem weight_bound_three {n j : ℕ} (hn : 32 ≤ n) (h₁ : 3 ≤ j) (h₂ : j + 3 ≤ n) :
    weight n j ≤ 144 / (5 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ^ 2) := by
  have hb : (n.choose 3 : ℝ) ≤ n.choose j := by exact_mod_cast choose_lower h₁ h₂
  have hbp : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have hbase : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hbase' : (1 : ℝ) < n := by linarith
  have he := weight_le_choose_bound (by omega : 2 ≤ j) (by omega : j ≤ n)
  calc
    _ ≤ (4 * (n : ℝ) ^ 2 / 5) / (n.choose j : ℝ) ^ 2 := he
    _ ≤ (4 * (n : ℝ) ^ 2 / 5) / (n.choose 3 : ℝ) ^ 2 := by
      gcongr
    _ = _ := by
      rw [choose_three_real n (by omega)]
      field_simp [ne_of_gt (sub_pos.mpr hbase), ne_of_gt (sub_pos.mpr hbase')]
      ring

theorem weight_sum_bound {n : ℕ} (hn : 32 ≤ n) :
    ∑ j ∈ Icc 2 (n - 2), weight n j ≤ 8 / ((n : ℝ) * (n - 1 : ℕ)) := by
  have hset : Icc 2 (n - 2) = insert 2 (insert (n - 2) (Icc 3 (n - 3))) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [hset, sum_insert (by simp; omega), sum_insert (by simp; omega)]
  have h₁ := weight_bound_two hn (by omega : 2 ≤ (2 : ℕ)) (by omega : 2 + 2 ≤ n)
  have h₂ := weight_bound_two hn (by omega : 2 ≤ n - 2) (by omega : n - 2 + 2 ≤ n)
  have hsum : ∑ j ∈ Icc 3 (n - 3), weight n j ≤
      (n - 5 : ℕ) * (144 / (5 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ^ 2)) := by
    calc
      _ ≤ ∑ _j ∈ Icc 3 (n - 3), (144 / (5 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ^ 2)) := by
        apply sum_le_sum
        intro j hj
        exact weight_bound_three hn (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
      _ = _ := by simp [show n - 3 + 1 - 3 = n - 5 by omega]
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℝ) < n := by linarith
  have hp : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hrem_nonneg : (0 : ℝ) ≤ (n : ℝ) - 5 := by linarith
  have hdiv : (n : ℝ) / ((n : ℝ) - 1) ≤ 32 / 31 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hrem : ((n : ℝ) - 5) / ((n : ℝ) - 2) ^ 2 ≤ 1 / 30 := by
    apply (div_le_iff₀ (sq_pos_of_pos hq)).2
    nlinarith [sq_nonneg ((n : ℝ) - 32)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  apply (le_div_iff₀ (mul_pos h₀ hp)).2
  have hab : (16 / (5 * ((n : ℝ) - 1)^2) + 16 / (5 * ((n : ℝ) - 1)^2) +
      (n - 5 : ℕ) * (144 / (5 * ((n : ℝ) - 1)^2 * ((n : ℝ) - 2)^2))) *
      ((n : ℝ) * ((n : ℝ) - 1)) =
      ((n : ℝ) / ((n : ℝ) - 1)) * (32 / 5 + 144 / 5 *
        (((n : ℝ) - 5) / ((n : ℝ) - 2)^2)) := by
    rw [Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_ofNat]
    field_simp [hp.ne', hq.ne']
    ring
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h₁, h₂, hsum]) (le_of_lt (mul_pos h₀ hp))
    _ = _ := hab
    _ ≤ (32 / 31 : ℝ) * (32 / 5 + 144 / 5 * (1 / 30)) := by
      gcongr
    _ ≤ _ := by norm_num

end

end HannaFactorial
