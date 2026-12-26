module

public import Mathlib

@[expose] public section

namespace Cloitre

open Real

/-- The equation on OEIS A081097, with its positive solution index. -/
def IsTerm (m n : ℤ) : Prop :=
  0 < n ∧ m * n ^ 2 = n + ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋

def center (m n : ℤ) : ℤ := m * n - 1

def normGap (m x y : ℤ) : ℤ := m * y ^ 2 - x ^ 2

theorem isTerm_iff_source {m n : ℤ} (hm : m ≠ 0) : IsTerm m n ↔ 0 < n ∧
    (n : ℝ) ^ 2 = (1 / (m : ℝ)) * ((n : ℝ) + ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋) := by
  unfold IsTerm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  refine and_congr_right (fun _ => ?_)
  let N : ℤ := ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋
  change m * n ^ 2 = n + N ↔ (n : ℝ) ^ 2 = (1 / (m : ℝ)) * ((n : ℝ) + (N : ℝ))
  rw [one_div_mul_eq_div, eq_div_iff hm', mul_comm ((n : ℝ) ^ 2)]
  exact_mod_cast (Iff.rfl : m * n ^ 2 = n + N ↔ m * n ^ 2 = n + N)

private theorem center_cast (m n : ℤ) :
    (center m n : ℝ) = (m : ℝ) * (n : ℝ) - 1 := by
  unfold center
  push_cast
  rfl

private theorem narrow_interval {m n y : ℤ} (hn : 0 < n) :
    ⌊(n : ℝ) * sqrt m * y⌋ = m * n ^ 2 - n ↔
      0 ≤ (y : ℝ) * sqrt m - center m n ∧
        (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hid : (n : ℝ) * ((y : ℝ) * sqrt m - ((m : ℝ) * n - 1)) =
      (n : ℝ) * sqrt m * (y : ℝ) - ((m : ℝ) * n ^ 2 - n) := by ring
  rw [Int.floor_eq_iff, center_cast]
  push_cast
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_contra! h
      linarith only [hlo, mul_neg_of_pos_of_neg hn' h, hid]
    · linarith only [hhi, hid]
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith only [mul_nonneg hn'.le hlo, hid], by linarith only [hhi, hid]⟩

private theorem positive_center {m n : ℤ} (hm : 2 ≤ m) (hn : 0 < n) :
    (0 : ℝ) < center m n := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [center_cast]
  linarith [mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ m)]

private theorem normGap_cast {m x y : ℤ} (hm : 0 ≤ m) :
    (normGap m x y : ℝ) = ((y : ℝ) * sqrt m - x) * ((y : ℝ) * sqrt m + x) := by
  have hsq := sq_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  unfold normGap
  push_cast
  calc
    _ = (y : ℝ) ^ 2 * (sqrt m) ^ 2 - (x : ℝ) ^ 2 := by rw [hsq]; ring
    _ = _ := by ring

private theorem norm_class {m n y : ℤ} (hm : 2 ≤ m)
    (hK0 : 0 ≤ normGap m (center m n) y) (hK : normGap m (center m n) y < 2 * m) :
    normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1 := by
  let q := y ^ 2 - m * n ^ 2 + 2 * n
  have hq : normGap m (center m n) y + 1 = m * q := by unfold normGap center q; ring
  have hq1 : 1 ≤ q := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (show q ≤ 0 by omega)]
  have hq2 : q ≤ 2 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (show 0 < m by omega)
    linarith
  interval_cases q <;> omega

private theorem norm_of_interval {m n y : ℤ} (hm : 2 ≤ m) (hn : 0 < n)
    (hlo : 0 ≤ (y : ℝ) * sqrt m - center m n)
    (hhi : (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1) :
    normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let δ : ℝ := (y : ℝ) * sqrt m - center m n
  have hδ : δ < 1 := (le_mul_of_one_le_left hlo hn').trans_lt hhi
  have hx := positive_center hm hn
  have hc := normGap_cast (x := center m n) (y := y) (show 0 ≤ m by omega)
  have hK0 : (0 : ℝ) ≤ (normGap m (center m n) y : ℝ) := by
    rw [hc]
    exact mul_nonneg hlo (by linarith only [hlo, hx])
  have hK : (normGap m (center m n) y : ℝ) < 2 * (m : ℝ) := by
    rw [hc]
    change δ * ((y : ℝ) * sqrt m + center m n) < 2 * (m : ℝ)
    calc
      _ ≤ δ * (2 * (m : ℝ) * n) := by
        apply mul_le_mul_of_nonneg_left _ hlo
        have hδ' : (y : ℝ) * sqrt m - center m n < 1 := hδ
        linarith only [hδ', center_cast m n]
      _ = 2 * (m : ℝ) * ((n : ℝ) * δ) := by ring
      _ < _ := by simpa only [mul_one] using
        mul_lt_mul_of_pos_left hhi (show 0 < 2 * (m : ℝ) by linarith)
  exact norm_class hm (by exact_mod_cast hK0) (by exact_mod_cast hK)

private theorem interval_of_norm {m n y : ℤ} (hm : 2 ≤ m) (hn : 0 < n) (hy : 0 < y)
    (hns : ¬ IsSquare m)
    (hK : normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) :
    0 < (y : ℝ) * sqrt m - center m n ∧
      (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1 := by
  let x : ℝ := center m n
  let z : ℝ := (y : ℝ) * sqrt m
  let K : ℤ := normGap m (center m n) y
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx : x = (m : ℝ) * n - 1 := center_cast m n
  have hx0 : 0 < x := positive_center hm hn
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hprod : (K : ℝ) = (z - x) * (z + x) := normGap_cast (by omega)
  have hK0 : 0 < K := by rcases hK with h | h <;> change 0 < normGap m (center m n) y <;> omega
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hδ : 0 < z - x := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (add_nonneg hz hx0.le)]
  refine ⟨hδ, ?_⟩
  change (n : ℝ) * (z - x) < 1
  have hbound : (n : ℝ) * K < z + x := by
    rcases hK with h | h
    · have hR : (K : ℝ) = (m : ℝ) - 1 := by exact_mod_cast h
      rw [hR]
      have haux := mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith)
      nlinarith only [hδ, hx, haux, hm']
    · have hn2 : 1 < n := by
        by_contra! h'
        have hn1 : n = 1 := by omega
        have hsq : m * (y ^ 2 - m) = 0 := by
          simp only [hn1, normGap, center, mul_one] at h
          nlinarith only [h]
        have hy2 : y ^ 2 = m := by
          rcases mul_eq_zero.mp hsq with hz' | hz'
          · omega
          · omega
        exact hns ⟨y, by nlinarith only [hy2]⟩
      have hn2' : (1 : ℝ) < n := by exact_mod_cast hn2
      have hR : (K : ℝ) = 2 * (m : ℝ) - 1 := by exact_mod_cast h
      have hs : 0 < (2 * (m : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 :=
        mul_pos (by linarith) (pow_pos (sub_pos.mpr hn2') _)
      have he : z ^ 2 - (((m : ℝ) - 1) * n + 1) ^ 2 =
          (2 * (m : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 := by
        linear_combination -hprod + hR + (x + (m : ℝ) * n - 1) * hx
      have hlt : ((m : ℝ) - 1) * n + 1 < z := by
        by_contra! h'
        linarith [pow_le_pow_left₀ hz h' 2]
      rw [hR]
      nlinarith only [hlt, hx]
  have hpos : 0 < z + x := add_pos_of_nonneg_of_pos hz hx0
  apply (lt_of_mul_lt_mul_right _ hpos.le)
  calc
    _ = (n : ℝ) * K := by rw [mul_assoc, ← hprod]
    _ < 1 * (z + x) := by simpa only [one_mul] using hbound

theorem inner_floor_of_norm {m n y : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m)
    (hn : 0 < n) (hy : 0 < y)
    (hK : normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) :
    ⌊(n : ℝ) * sqrt m⌋ = y := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs' : 1 < sqrt (m : ℝ) := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
    by_contra! h
    linarith [pow_le_pow_left₀ (sqrt_nonneg (m : ℝ)) h 2]
  obtain ⟨hlo, hhi⟩ := interval_of_norm hm hn hy hns hK
  have hdelta : (y : ℝ) * sqrt m - center m n < 1 :=
    (le_mul_of_one_le_left hlo.le hn').trans_lt hhi
  have hsq := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  have hid : (n : ℝ) * sqrt m * sqrt m = (m : ℝ) * n := by
    rw [mul_assoc, ← pow_two, hsq, mul_comm]
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (by linarith : 0 < sqrt (m : ℝ))
    rw [hid]
    linarith only [hdelta, center_cast m n]
  · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ sqrt (m : ℝ))
    rw [hid, add_mul, one_mul]
    linarith only [hlo, center_cast m n, hs']

/-- Every positive solution is described by exactly the two possible Pell norms. -/
theorem isTerm_iff_pell {m n : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (hn : 0 < n) :
    IsTerm m n ↔ ∃ y : ℤ, 0 < y ∧
      (normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs' : 1 < sqrt (m : ℝ) := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
    by_contra! h
    linarith [pow_le_pow_left₀ (sqrt_nonneg (m : ℝ)) h 2]
  constructor
  · rintro ⟨_, h⟩
    let y : ℤ := ⌊(n : ℝ) * sqrt m⌋
    have hy : 0 < y := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * sqrt m := hs'.le.trans
        (le_mul_of_one_le_left (sqrt_nonneg _) hn')
      have hy' : (1 : ℤ) ≤ y := Int.le_floor.mpr (by simpa only [Int.cast_one] using h1)
      omega
    have hfloor : ⌊(n : ℝ) * sqrt m * y⌋ = m * n ^ 2 - n := by
      change m * n ^ 2 = n + ⌊(n : ℝ) * sqrt m * y⌋ at h
      omega
    exact ⟨y, hy, norm_of_interval hm hn (narrow_interval hn |>.mp hfloor).1
      (narrow_interval hn |>.mp hfloor).2⟩
  · rintro ⟨y, hy, hK⟩
    obtain ⟨hlo, hhi⟩ := interval_of_norm hm hn hy hns hK
    have hyfloor := inner_floor_of_norm hm hns hn hy hK
    have ht := (narrow_interval hn).mpr ⟨hlo.le, hhi⟩
    refine ⟨hn, ?_⟩
    rw [hyfloor, ht]
    ring

#print axioms isTerm_iff_pell

end Cloitre
