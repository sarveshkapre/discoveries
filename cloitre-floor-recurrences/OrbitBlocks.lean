module

public import OrbitPoints

@[expose] public section

open scoped Zsqrtd

namespace Cloitre

open Set

private theorem sqrt_large {m : ℤ} (hm : 2 ≤ m) : 1 < Real.sqrt (m : ℝ) := by
  apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr
  exact_mod_cast (show (1 : ℤ) ^ 2 < m by omega)

noncomputable def band {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) : Set (ℤ√m) :=
  {z | Admissible z ∧ (m : ℝ) ≤ value hm z ∧ value hm z < (m : ℝ) * value hm (u : ℤ√m)}

theorem term_point {m n : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (hn : IsTerm m n) :
    ∃ z : ℤ√m, Admissible z ∧ (m : ℝ) ≤ value (show 0 ≤ m by omega) z ∧ z.re = center m n := by
  let hm0 : 0 ≤ m := by omega
  obtain ⟨y, hy, hK⟩ := (isTerm_iff_pell hm hns hn.1).mp hn
  let z : ℤ√m := ⟨center m n, y⟩
  have hEq : z.re + 1 = m * n := by change center m n + 1 = _; unfold center; omega
  have hA : Admissible z := by
    refine ⟨⟨n, hEq⟩, ?_⟩
    rw [norm_eq_gap]
    change -normGap m (center m n) y = _ ∨ -normGap m (center m n) y = _
    rcases hK with h | h <;> simp [h]
  have hV : 0 < value hm0 z := by
    rw [value_eq]
    change 0 < (center m n : ℝ) + (y : ℝ) * Real.sqrt m
    have hC : 0 < center m n := by
      have hn0 := hn.1
      unfold center
      nlinarith only [hm, mul_nonneg hm0 (show 0 ≤ n - 1 by omega)]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hC)
      (mul_nonneg (by exact_mod_cast hy.le) (Real.sqrt_nonneg _))
  exact ⟨z, hA, (positive_index_iff hm hA hEq hV).mp hn.1, rfl⟩

theorem lift_band {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m))
    {z : ℤ√m} (hz : z ∈ band (show 0 ≤ m by omega) u) (j : ℕ) :
    Admissible (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) ∧
      (m : ℝ) ≤ value (show 0 ≤ m by omega) (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
  refine ⟨admissible_pow_mul hu z hz.1 j, ?_⟩
  rw [value_pow_mul]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact hz.2.1.trans (le_mul_of_one_le_left (by linarith [hz.2.1]) (one_le_pow₀ hU.le))

/-- Every positive orbit point belongs to a translate of the first height band. -/
theorem normalize {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m))
    {z : ℤ√m} (hz : Admissible z) (hheight : (m : ℝ) ≤ value (show 0 ≤ m by omega) z) :
    ∃ (j : ℕ) (b : ℤ√m), b ∈ band (show 0 ≤ m by omega) u ∧
      (((u ^ j : Pell.Solution₁ m) : ℤ√m) * b) = z := by
  let hm0 : 0 ≤ m := by omega
  let U := value hm0 (u : ℤ√m)
  have hM : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hU0 : 0 < U := lt_trans zero_lt_one hU
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near
    ((le_div_iff₀ hM).mpr (by simpa only [one_mul] using hheight) : 1 ≤ value hm0 z / m) hU
  let b := (((u⁻¹ ^ j : Pell.Solution₁ m) : ℤ√m) * z)
  have hu' : m ∣ (u⁻¹).x - 1 := by simpa only [Pell.Solution₁.x_inv] using hu
  have hB : value hm0 b = value hm0 z / U ^ j := by
    dsimp only [b]
    rw [value_pow_mul, value_inv, inv_pow, div_eq_mul_inv, mul_comm]
  refine ⟨j, b, ⟨admissible_pow_mul hu' z hz j, ?_, ?_⟩, ?_⟩
  · rw [hB, le_div_iff₀ (pow_pos hU0 _), mul_comm]
    exact (le_div_iff₀ hM).mp hj₁
  · rw [hB, div_lt_iff₀ (pow_pos hU0 _)]
    change value hm0 z < (m : ℝ) * U * U ^ j
    calc
      _ < U ^ (j + 1) * (m : ℝ) := (div_lt_iff₀ hM).mp hj₂
      _ = _ := by rw [pow_succ]; ring
  · change unitMap m (u ^ j) * (unitMap m (u⁻¹ ^ j) * z) = z
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel, one_pow, map_one, one_mul]

theorem band_nonempty {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m)) :
    (band (show 0 ≤ m by omega) u).Nonempty := by
  let hm0 : 0 ≤ m := by omega
  let z : ℤ√m := ⟨-1, 1⟩
  have hz : Admissible z := by
    refine ⟨⟨0, by simp [z]⟩, Or.inl ?_⟩
    rw [norm_eq_gap, normGap]
    change -(m * (1 : ℤ) ^ 2 - (-1 : ℤ) ^ 2) = -(m - 1)
    ring
  have hV : 0 < value hm0 z := by
    rw [value_eq]
    simp [z]
    linarith [sqrt_large hm]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / value hm0 z) hU
  have hw : (m : ℝ) ≤ value hm0 (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
    rw [value_pow_mul]
    exact ((div_lt_iff₀ hV).mp hj).le
  obtain ⟨_, b, hb, _⟩ := normalize hm hu hU (admissible_pow_mul hu z hz j) hw
  exact ⟨b, hb⟩

theorem band_finite {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (u : Pell.Solution₁ m) :
    (band (show 0 ≤ m by omega) u).Finite := by
  let hm0 : 0 ≤ m := by omega
  let M := ⌈(m : ℝ) * value hm0 (u : ℤ√m)⌉
  let coord : ℤ√m ↪ ℤ × ℤ := ⟨fun z => (z.re, z.im), fun _ _ h =>
    Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have hf : (Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M).Finite :=
    (Set.finite_Icc 0 M).prod (Set.finite_Icc 0 M)
  refine (hf.preimage_embedding coord).subset ?_
  intro z hz
  obtain ⟨n, hn, hX, hY⟩ := point_of_index hm hns hz.1 hz.2.1
  have hX0 : 0 ≤ z.re := by
    rw [hX, center]
    have hN := mul_le_mul_of_nonneg_left (show 1 ≤ n by have := hn.1; omega) hm0
    omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < value hm0 z := lt_of_lt_of_le (by linarith) hz.2.1
  have hY0 := (imag_pos_of_value hm hz.1 hV).le
  have hX0' : (0 : ℝ) ≤ z.re := by exact_mod_cast hX0
  have hY0' : (0 : ℝ) ≤ z.im := by exact_mod_cast hY0
  have hS := sqrt_large hm
  have hvEq := value_eq hm0 z
  have hcap : value hm0 z ≤ (M : ℝ) := hz.2.2.le.trans (Int.le_ceil _)
  have hXU : (z.re : ℝ) ≤ (M : ℝ) := by
    linarith only [hcap, hvEq, mul_nonneg hY0' (Real.sqrt_nonneg (m : ℝ))]
  have hYU : (z.im : ℝ) ≤ (M : ℝ) := by
    linarith only [hcap, hvEq, hX0', le_mul_of_one_le_right hY0' hS.le]
  exact ⟨⟨hX0, by exact_mod_cast hXU⟩, ⟨hY0, by exact_mod_cast hYU⟩⟩

/-- Height order and board-index order agree throughout the positive solution set. -/
theorem re_lt_of_value_lt {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) {a b : ℤ√m}
    (ha : Admissible a) (hb : Admissible b) (ha' : (m : ℝ) ≤ value (show 0 ≤ m by omega) a)
    (hb' : (m : ℝ) ≤ value (show 0 ≤ m by omega) b)
    (hlt : value (show 0 ≤ m by omega) a < value (show 0 ≤ m by omega) b) : a.re < b.re := by
  obtain ⟨i, _, hai, hai'⟩ := point_of_index hm hns ha ha'
  obtain ⟨j, _, hbj, hbj'⟩ := point_of_index hm hns hb hb'
  by_contra! h
  have hm0 : 0 < m := by omega
  have hij : j ≤ i := by
    rw [hai, hbj, center, center] at h
    by_contra! h'
    linarith only [h, mul_lt_mul_of_pos_left h' hm0]
  have hIm : b.im ≤ a.im := by
    rw [hai', hbj']
    exact Int.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (Real.sqrt_nonneg _))
  have hIm' : (b.im : ℝ) ≤ a.im := by exact_mod_cast hIm
  have hRe' : (b.re : ℝ) ≤ a.re := by exact_mod_cast h
  rw [value_eq, value_eq] at hlt
  exact hlt.not_ge (add_le_add hRe' (mul_le_mul_of_nonneg_right hIm' (Real.sqrt_nonneg _)))

#print axioms normalize
#print axioms band_finite
#print axioms re_lt_of_value_lt

end Cloitre
