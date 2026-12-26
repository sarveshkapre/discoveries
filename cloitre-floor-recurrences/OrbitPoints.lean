module

public import FloorPell

@[expose] public section

open scoped Zsqrtd

namespace Cloitre

/-- The positive real embedding of an integer in the quadratic ring. -/
noncomputable def value {m : ℤ} (hm : 0 ≤ m) : ℤ√m →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt m, Real.mul_self_sqrt (by exact_mod_cast hm)⟩

theorem value_eq {m : ℤ} (hm : 0 ≤ m) (z : ℤ√m) :
    value hm z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt m := rfl

def Admissible {m : ℤ} (z : ℤ√m) : Prop :=
  (m ∣ z.re + 1) ∧ (z.norm = -(m - 1) ∨ z.norm = -(2 * m - 1))

theorem norm_eq_gap {m : ℤ} (z : ℤ√m) : z.norm = -normGap m z.re z.im := by
  rw [Zsqrtd.norm_def, normGap]
  ring

private theorem norm_identity {m : ℤ} (hm : 0 ≤ m) (z : ℤ√m) :
    value hm z * (value hm z - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  rw [norm_eq_gap, value_eq, normGap]
  push_cast
  linear_combination ((z.im : ℝ) ^ 2) * hs

theorem admissible_mul {m : ℤ} {u : Pell.Solution₁ m} {z : ℤ√m}
    (hu : m ∣ u.x - 1) (hz : Admissible z) : Admissible ((u : ℤ√m) * z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := hu
    obtain ⟨l, hl⟩ := hz.1
    refine ⟨l + k * z.re + u.y * z.im, ?_⟩
    rw [Zsqrtd.re_mul]
    change u.x * z.re + m * u.y * z.im + 1 = _
    linear_combination z.re * hk + hl
  · have hu1 : (u : ℤ√m).norm = 1 := Zsqrtd.norm_eq_one_iff_mem_unitary.mpr u.property
    rw [Zsqrtd.norm_mul, hu1, one_mul]
    exact hz.2

theorem admissible_pow_mul {m : ℤ} {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (z : ℤ√m) (hz : Admissible z) (j : ℕ) :
    Admissible (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
  induction j with
  | zero =>
    rw [pow_zero]
    change Admissible ((1 : ℤ√m) * z)
    simpa using hz
  | succ j ih =>
    rw [pow_succ', show (((u * u ^ j : Pell.Solution₁ m)) : ℤ√m) =
      (u : ℤ√m) * ((u ^ j : Pell.Solution₁ m) : ℤ√m) from rfl, mul_assoc]
    exact admissible_mul hu ih

/-- Interpreting Pell units in the quadratic ring respects their powers. -/
def unitMap (m : ℤ) : Pell.Solution₁ m →* ℤ√m where
  toFun u := u
  map_one' := rfl
  map_mul' _ _ := rfl

theorem value_pow_mul {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) (z : ℤ√m) (j : ℕ) :
    value hm (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) =
      value hm (u : ℤ√m) ^ j * value hm z := by
  rw [map_mul]
  exact congrArg (· * value hm z) (map_pow ((value hm).toMonoidHom.comp (unitMap m)) u j)

theorem value_inv {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) :
    value hm (↑(u⁻¹) : ℤ√m) = (value hm (u : ℤ√m))⁻¹ := by
  have h : value hm (↑(u⁻¹) : ℤ√m) * value hm (u : ℤ√m) = 1 := by
    rw [← map_mul]
    change value hm (unitMap m (u⁻¹ * u)) = 1
    simp
  exact eq_inv_of_mul_eq_one_left h

theorem exists_unit {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ u : Pell.Solution₁ m, 1 < value (show 0 ≤ m by omega) (u : ℤ√m) ∧ m ∣ u.x - 1 := by
  obtain ⟨w, hwx, hwy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by omega) hns
  let hm0 : 0 ≤ m := by omega
  have hw : 1 < value hm0 (w : ℤ√m) := by
    rw [value_eq]
    change 1 < (w.x : ℝ) + (w.y : ℝ) * Real.sqrt m
    have hwx' : (1 : ℝ) < w.x := by exact_mod_cast hwx
    have hwy' : (0 : ℝ) < w.y := by exact_mod_cast hwy
    exact hwx'.trans_le (le_add_of_nonneg_right (mul_nonneg hwy'.le (Real.sqrt_nonneg _)))
  refine ⟨w * w, ?_, ?_⟩
  · change 1 < value hm0 (unitMap m (w * w))
    rw [map_mul, map_mul]
    change 1 < value hm0 (w : ℤ√m) * value hm0 (w : ℤ√m)
    nlinarith [mul_lt_mul_of_pos_left hw (show 0 < value hm0 (w : ℤ√m) by linarith)]
  · refine ⟨2 * w.y ^ 2, ?_⟩
    rw [Pell.Solution₁.x_mul]
    linear_combination w.prop

private theorem norm_bound {m : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z) :
    (0 : ℝ) < -(z.norm : ℝ) ∧ -(z.norm : ℝ) < 2 * (m : ℝ) := by
  have h : 0 < -z.norm ∧ -z.norm < 2 * m := by
    rcases hz.2 with h | h <;> omega
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- The same height cutoff distinguishes positive indices at both norms. -/
theorem positive_index_iff {m n : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z)
    (hn : z.re + 1 = m * n) (hpos : 0 < value (show 0 ≤ m by omega) z) :
    0 < n ↔ (m : ℝ) ≤ value (show 0 ≤ m by omega) z := by
  let hm0 : 0 ≤ m := by omega
  let w : ℝ := value hm0 z
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (z.re : ℝ) + 1 = (m : ℝ) * n := by exact_mod_cast hn
  have hID : w * (w - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := norm_identity hm0 z
  have hN := norm_bound hm hz
  change 0 < n ↔ (m : ℝ) ≤ w
  constructor
  · intro h
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmle := mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ m by linarith)
    have hw : 0 < w - 2 * (z.re : ℝ) := by
      by_contra! hbad
      linarith only [hID, hN.1, mul_nonpos_of_nonneg_of_nonpos hpos.le hbad]
    linarith only [hw, hmle, hn', hm']
  · intro h
    by_contra! hbad
    have h' : (n : ℝ) ≤ 0 := by exact_mod_cast hbad
    have hx : (z.re : ℝ) ≤ -1 := by
      linarith only [hn', mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ m by linarith) h']
    have hlow : (m : ℝ) * ((m : ℝ) + 2) ≤ w * (w - 2 * (z.re : ℝ)) :=
      mul_le_mul h (by linarith only [h, hx]) (by linarith only [hm']) hpos.le
    nlinarith only [hlow, hID, hN.2, sq_nonneg (m : ℝ)]

theorem imag_pos_of_value {m : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z)
    (hpos : 0 < value (show 0 ≤ m by omega) z) : 0 < z.im := by
  let hm0 : 0 ≤ m := by omega
  let w : ℝ := value hm0 z
  have hID : w * (w - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := norm_identity hm0 z
  have hn := norm_bound hm hz
  have hw : 0 < w - 2 * (z.re : ℝ) := by
    by_contra! hbad
    linarith only [hID, hn.1, mul_nonpos_of_nonneg_of_nonpos hpos.le hbad]
  have hV : w = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt m := value_eq hm0 z
  by_contra! hi
  have hi' : (z.im : ℝ) ≤ 0 := by exact_mod_cast hi
  have hmul := mul_nonpos_of_nonpos_of_nonneg hi' (Real.sqrt_nonneg (m : ℝ))
  linarith only [hw, hpos, hV, hmul]

/-- Above the cutoff, the orbit point has exactly the floor coordinates of a source term. -/
theorem point_of_index {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) {z : ℤ√m}
    (hz : Admissible z) (hheight : (m : ℝ) ≤ value (show 0 ≤ m by omega) z) :
    ∃ n : ℤ, IsTerm m n ∧ z.re = center m n ∧ z.im = ⌊(n : ℝ) * Real.sqrt m⌋ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < value (show 0 ≤ m by omega) z := lt_of_lt_of_le (by linarith) hheight
  obtain ⟨n, hn⟩ := hz.1
  have hpN := (positive_index_iff hm hz hn hp).mpr hheight
  have hX : z.re = center m n := by unfold center; omega
  have hY := imag_pos_of_value hm hz hp
  have hNorm := hz.2
  rw [norm_eq_gap, hX] at hNorm
  have hK : normGap m (center m n) z.im = m - 1 ∨ normGap m (center m n) z.im = 2 * m - 1 := by
    rcases hNorm with h | h <;> omega
  exact ⟨n, (isTerm_iff_pell hm hns hpN).mpr ⟨z.im, hY, hK⟩, hX,
    (inner_floor_of_norm hm hns hpN hY hK).symm⟩

#print axioms point_of_index

end Cloitre
