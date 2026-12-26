module

public import PartitionSeries
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace PrimeSection

open BinaryDilation (Series Y coeff_Y Y_inv)
open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

local notation "X₀" => (X : Series)

noncomputable def extract (p : ℕ) (f : Series) : Series :=
  mk fun n => coeff (p*n) f

@[simp] theorem coeff_section (p n : ℕ) (f : Series) :
    coeff n (extract p f) = coeff (p*n) f := coeff_mk _ _

theorem section_pull {p : ℕ} (hp : p ≠ 0) (f g : Series) :
    extract p (expand p hp f * g) = f * extract p g := by
  ext n
  rw [coeff_section, coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (expand p hp f) * coeff j g),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (extract p g))]
  calc
    _ = ∑ i ∈ (range (p*n+1)).filter (p ∣ ·),
        coeff (i/p) f * coeff (p*n-i) g := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : p ∣ i <;> simp [coeff_expand, hi]
    _ = _ := by
      symm
      apply sum_bij (fun i _ => p*i)
      · intro i hi
        have hi' : i ≤ n := by simpa using hi
        exact mem_filter.mpr ⟨by simpa using Nat.mul_le_mul_left p hi', dvd_mul_right p i⟩
      · intro i _ j _ h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h
      · intro i hi
        obtain ⟨hr, hd⟩ := mem_filter.mp hi
        obtain ⟨j,rfl⟩ := hd
        have hle : p*j ≤ p*n := by simpa using hr
        refine ⟨j, ?_, rfl⟩
        simpa using Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hp)
      · intro i _
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), ← Nat.mul_sub, coeff_section]

theorem coeff_Y_pow (k n : ℕ) :
    coeff n (Y^(k+1)) = ((n+k).choose k : ℤ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show k+1+1 = (k+1)+1 by omega, pow_succ, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Y^(k+1)) * coeff j Y)]
    simp only [ih, coeff_Y, mul_one, ← Nat.cast_sum]
    exact_mod_cast Nat.sum_range_add_choose n k

/-- The factor coming from parts of size p^i, with p-1 colors. -/
noncomputable def part {p : ℕ} (hp : 1 < p) (i : ℕ) : Series :=
  expand (p^i) (pow_ne_zero _ (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp))) (Y^(p-1))

/-- This is the source generating function for m=1. -/
noncomputable def generating {p : ℕ} (hp : 1 < p) : Series :=
  Y * ∏' i : ℕ, part hp i

private theorem part_multipliable {p : ℕ} (hp : 1 < p) : Multipliable (part hp) := by
  have hsplit : part hp = fun i => 1 + expand (p^i) (pow_ne_zero _ (by omega : p ≠ 0))
      (Y^(p-1)-1) := by
    funext i
    simp [part, map_sub]
  rw [hsplit]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro j hj
  rw [order_expand]
  have h : 1 ≤ (Y^(p-1)-1 : Series).order := by
    rw [one_le_order_iff_constCoeff_eq_zero]
    have hY : constantCoeff Y = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_Y]
    simp [hY]
  have hlt : (n : ℕ∞) < (p^j : ℕ) := by exact_mod_cast hj.trans_lt (Nat.lt_pow_self hp)
  rw [nsmul_eq_mul]
  exact hlt.trans_le (by simpa using
    mul_le_mul_of_nonneg_left h (show (0 : ℕ∞) ≤ (p^j : ℕ) by positivity))

private theorem expand_continuous (p : ℕ) (hp : p ≠ 0) :
    Continuous (expand p hp (R := ℤ)) := by
  apply continuous_iff_continuousAt.2
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  by_cases hd : p ∣ d
  · simpa [ContinuousAt, coeff_expand, hd] using
      (PowerSeries.WithPiTopology.continuous_coeff ℤ (d/p)).continuousAt (x := f)
  · simp [coeff_expand, hd]

private theorem part_shift {p : ℕ} (hp : 1 < p) (i : ℕ) :
    part hp (i+1) = expand p (by omega : p ≠ 0) (part hp i) := by
  simp only [part, pow_succ']
  exact PowerSeries.expand_mul p (by omega) (p^i) (pow_ne_zero _ (by omega)) _

noncomputable def factor (p : ℕ) : Series := (1-X₀^p)*Y^p

set_option maxHeartbeats 1500000 in
theorem generating_dilate {p : ℕ} (hp : 1 < p) :
    generating hp = expand p (by omega : p ≠ 0) (generating hp) * factor p := by
  have h0 : part hp 0 = Y^(p-1) := by simp [part]
  have htail : (∏' i : ℕ, part hp (i+1)) =
      expand p (by omega : p ≠ 0) (∏' i : ℕ, part hp i) := by
    simp_rw [part_shift hp]
    exact ((part_multipliable hp).map_tprod (expand p (by omega)).toMonoidHom
      (expand_continuous p (by omega))).symm
  have htailMul : Multipliable (fun i : ℕ => part hp (i+1)) := by
    simp_rw [part_shift hp]
    exact (part_multipliable hp).map (expand p (by omega)).toMonoidHom
      (expand_continuous p (by omega))
  have hpull := tprod_eq_zero_mul' htailMul
  rw [h0, htail] at hpull
  have hp0 : p ≠ 0 := by omega
  have hx : expand p hp0 X₀ = X₀^p := PowerSeries.expand_X p hp0
  have hunit : expand p hp0 Y * (1-X₀^p) = 1 := by
    have hu := congrArg (fun S : Series => expand p hp0 S) Y_inv
    change expand p hp0 (Y*(1-X₀)) = expand p hp0 1 at hu
    simpa only [map_mul, map_sub, map_one, hx] using hu
  have hY : Y^p = Y^(p-1)*Y := by
    conv_lhs => rw [show p = (p-1)+1 by omega, pow_succ]
  unfold generating factor
  calc
    _ = Y * (Y^(p-1) * expand p (by omega : p ≠ 0) (∏' i : ℕ, part hp i)) :=
      congrArg (Y * ·) hpull
    _ = _ := by
      rw [map_mul, hY]
      linear_combination -((expand p (by omega : p ≠ 0)) (∏' i : ℕ, part hp i) *
        Y^(p-1)*Y) * hunit

end PrimeSection
