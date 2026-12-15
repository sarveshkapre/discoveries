import PathBinomial
import Mathlib.Data.Nat.Choose.Vandermonde

namespace PathWordArithmetic

open Finset DeBruijnTernary.PrimeLocal
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

local notation "v" => padicValNat p

omit [Fact p.Prime] in
private theorem nat_cast_valuation (a : ℕ) : valGE p (v a : ℤ) (a : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat])

theorem choose_valuation_bound {A k : ℕ} (hA : 0 < A) (hk : 0 < k) :
    valGE p (max 0 ((v A : ℤ) - v k)) (A.choose k : ℚ) := by
  have hzero := valGE_mono (show (0 : ℤ) ≤ v (A.choose k) by exact_mod_cast Nat.zero_le _)
    (nat_cast_valuation (p := p) (A.choose k))
  by_cases h : v k ≤ v A
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hnat := Nat.add_one_mul_choose_eq (A - 1) j
    rw [show A - 1 + 1 = A by omega] at hnat
    have hmul : (A : ℚ) * ((A - 1).choose j : ℚ) = (A.choose (j + 1) : ℚ) * (j + 1 : ℕ) := by
      exact_mod_cast hnat
    have hge := valGE_mul (nat_cast_valuation (p := p) A)
      (valGE_mono (show (0 : ℤ) ≤ v ((A - 1).choose j) by exact_mod_cast Nat.zero_le _)
        (nat_cast_valuation (p := p) ((A - 1).choose j)))
    rw [add_zero, hmul] at hge
    have hinv : valGE p (-(v (j + 1) : ℤ)) (((j + 1 : ℕ) : ℚ)⁻¹) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    have hh := valGE_mul hge hinv
    have hcancel : (A.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ)⁻¹) =
        (A.choose (j + 1) : ℚ) := by
      have ht : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    rw [hcancel] at hh
    rw [max_eq_right (by omega)]
    simpa only [sub_eq_add_neg] using hh
  · rw [max_eq_left (by omega)]
    exact hzero

/-- Coarse and fine versions share a lower bound expressed in fine valuations. -/
private theorem choose_coarse_bound {A j : ℕ} (hA : 0 < A) (hj : 0 < j) :
    valGE p (max 0 ((v (p * A) : ℤ) - v (p * j))) (A.choose j : ℚ) := by
  have hp := Fact.out (p := p.Prime)
  rw [padicValNat.mul hp.ne_zero hA.ne', padicValNat.mul hp.ne_zero hj.ne',
    Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
  exact choose_valuation_bound hA hj

private theorem choose_scaled_difference {A j : ℕ} (hp5 : 5 ≤ p)
    (hA : 0 < A) (hj : 0 < j) (hjA : j ≤ A) :
    valGE p ((max 0 ((v (p * A) : ℤ) - v (p * j))) +
      (v (p * A) : ℤ) + v (p * j) + min (v (p * A) : ℤ) (v (p * j)))
      (((p * A).choose (p * j) : ℚ) - (A.choose j : ℚ)) := by
  by_cases he : j = A
  · subst j
    simp only [Nat.choose_self, Nat.cast_one, sub_self]
    exact valGE_zero _ _
  have hjlt : j < A := lt_of_le_of_ne hjA he
  have hdecomp : j + (A - j) = A := by omega
  obtain ⟨g, hg, hv⟩ := choose_scaled_factor (p := p) hp5 j (A - j)
  rw [hdecomp] at hg hv
  have hp := Fact.out (p := p.Prime)
  have hvmin : min (v (p * A) : ℤ) (v (p * j)) ≤ v (p * (A - j)) := by
    let x : ℚ := (p * A : ℕ)
    let y : ℚ := (p * j : ℕ)
    have hdiff : x - y = ((p * (A - j) : ℕ) : ℚ) := by
      dsimp [x, y]
      rw [Nat.mul_sub_left_distrib, Nat.cast_sub (Nat.mul_le_mul_left p hjA)]
    have hnonzero : x + (-y) ≠ 0 := by
      rw [← sub_eq_add_neg, hdiff]
      exact_mod_cast Nat.mul_ne_zero hp.ne_zero (by omega : A - j ≠ 0)
    have hh := padicValRat.min_le_padicValRat_add (p := p) hnonzero
    rw [← sub_eq_add_neg, hdiff, padicValRat.of_nat] at hh
    dsimp [x, y] at hh
    simpa only [padicValRat.neg, padicValRat.of_nat] using hh
  rw [hg, ← mul_sub_one]
  have hm := valGE_mul (choose_coarse_bound (p := p) hA hj) hv
  apply valGE_mono _ hm
  linarith

/-- Precision of a matched product of two binomial coefficients. -/
theorem choose_pair_scaled_difference {A B j : ℕ} (hp5 : 5 ≤ p)
    (hA : 0 < A) (hB : 0 < B) :
    valGE p ((v (p * A) : ℤ) + v (p * B) + min (v (p * A) : ℤ) (v (p * B)))
      (((p * A).choose (p * j) : ℚ) * ((p * B).choose (p * j) : ℚ) -
        (A.choose j : ℚ) * (B.choose j : ℚ)) := by
  by_cases hj : 0 < j
  · by_cases hA' : j ≤ A
    · by_cases hB' : j ≤ B
      · have hp := Fact.out (p := p.Prime)
        let a : ℤ := v (p * A)
        let b : ℤ := v (p * B)
        let k : ℤ := v (p * j)
        let U : ℚ := ((p * A).choose (p * j) : ℚ)
        let V : ℚ := ((p * B).choose (p * j) : ℚ)
        let u : ℚ := (A.choose j : ℚ)
        let w : ℚ := (B.choose j : ℚ)
        have he : U * V - u * w = (U-u)*V + u*(V-w) := by ring
        change valGE p (a+b+min a b) (U*V-u*w)
        rw [he]
        apply valGE_add
        · have hdiff := choose_scaled_difference hp5 hA hj hA'
          have hBfine := choose_valuation_bound (p := p) (Nat.mul_pos hp.pos hB) (Nat.mul_pos hp.pos hj)
          apply valGE_mono _ (valGE_mul hdiff hBfine)
          change a+b+min a b ≤ max 0 (a-k)+a+k+min a k + max 0 (b-k)
          lia
        · have hAfine := choose_coarse_bound (p := p) hA hj
          have hdiff := choose_scaled_difference hp5 hB hj hB'
          apply valGE_mono _ (valGE_mul hAfine hdiff)
          change a+b+min a b ≤ max 0 (a-k)+(max 0 (b-k)+b+k+min b k)
          lia
      · have hp := Fact.out (p := p.Prime)
        have hf : p * B < p * j := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        simp only [Nat.choose_eq_zero_of_lt hf, Nat.choose_eq_zero_of_lt (by omega : B < j),
          Nat.cast_zero, mul_zero, sub_zero]
        exact valGE_zero _ _
    · have hp := Fact.out (p := p.Prime)
      have hf : p * A < p * j := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
      simp only [Nat.choose_eq_zero_of_lt hf, Nat.choose_eq_zero_of_lt (by omega : A < j),
        Nat.cast_zero, zero_mul, sub_zero]
      exact valGE_zero _ _
  · have hj0 : j = 0 := by omega
    simp only [hj0, mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, sub_self]
    exact valGE_zero _ _

private def pairWeight (A B k : ℕ) : ℚ :=
  (A.choose k : ℚ) * (B.choose k : ℚ)

private theorem sum_pairWeight (A B : ℕ) :
    (∑ k ∈ range (A + 1), pairWeight A B k) = ((A+B).choose A : ℚ) := by
  have h := Nat.add_choose_eq B A A
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hterm : ∀ k ∈ range (A + 1),
      B.choose k * A.choose (A - k) = A.choose k * B.choose k := by
    intro k hk
    rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hk)), mul_comm]
  rw [sum_congr rfl hterm, Nat.add_comm B A] at h
  simpa only [pairWeight, Nat.cast_sum, Nat.cast_mul] using congrArg (fun l : ℕ => (l : ℚ)) h.symm

private theorem full_pair_scaled_difference {A B : ℕ} (hp5 : 5 ≤ p) (hA : 0 < A) (hB : 0 < B) :
    valGE p ((v (p * A) : ℤ) + v (p * B) + min (v (p * A) : ℤ) (v (p * B)))
      ((∑ k ∈ range (p * A + 1), pairWeight (p * A) (p * B) k) -
        ∑ k ∈ range (A + 1), pairWeight A B k) := by
  rw [sum_pairWeight, sum_pairWeight, ← Nat.mul_add]
  obtain ⟨g, hg, hv⟩ := choose_scaled_factor (p := p) hp5 A B
  rw [hg, ← mul_sub_one]
  have hmin : min (v (p * A) : ℤ) (v (p * B)) ≤ v (p * (A + B)) := by
    let x : ℚ := (p * A : ℕ)
    let y : ℚ := (p * B : ℕ)
    have hn : x + y ≠ 0 := by
      have hp := Fact.out (p := p.Prime)
      have hpos : 0 < p := hp.pos
      dsimp [x, y]
      positivity
    have hm := padicValRat.min_le_padicValRat_add (p := p) hn
    simpa only [x, y, ← Nat.cast_add, ← Nat.mul_add, padicValRat.of_nat] using hm
  have hw := valGE_mul (nat_cast_valuation (p := p) ((A+B).choose A)) hv
  apply valGE_mono _ hw
  have hn : (0 : ℤ) ≤ v ((A + B).choose A) := by exact_mod_cast Nat.zero_le _
  linarith

private theorem sum_pairWeight_multiples (A B : ℕ) :
    (∑ k ∈ (range (p * A + 1)).filter (fun k => p ∣ k), pairWeight (p * A) (p * B) k) =
      ∑ k ∈ range (A + 1), pairWeight (p * A) (p * B) (p * k) := by
  have hp := Fact.out (p := p.Prime)
  apply sum_nbij' (· / p) (p * ·)
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
    have hle := Nat.le_of_lt_succ (mem_range.mp hk₁)
    have hk₃ := Nat.mul_div_cancel' hk₂
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (hk₃.symm ▸ hle) hp.pos))
  · intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp hk)))), dvd_mul_right p k⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k hk
    exact Nat.mul_div_cancel_left k hp.pos
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

/-- Summing one unit cut raises the precision by the smaller top valuation. -/
theorem unit_cut_vandermonde {A B : ℕ} (hp5 : 5 ≤ p) (hA : 0 < A) (hB : 0 < B) :
    valGE p ((v (p * A) : ℤ) + v (p * B) + min (v (p * A) : ℤ) (v (p * B)))
      (∑ k ∈ (range (p * A + 1)).filter (fun k => ¬p ∣ k), pairWeight (p * A) (p * B) k) := by
  have hcut : (∑ k ∈ (range (p * A + 1)).filter (fun k => ¬p ∣ k), pairWeight (p * A) (p * B) k) =
      (∑ k ∈ range (p * A + 1), pairWeight (p * A) (p * B) k) -
      ∑ k ∈ (range (p * A + 1)).filter (fun k => p ∣ k), pairWeight (p * A) (p * B) k := by
    rw [← sum_filter_add_sum_filter_not (range (p * A + 1)) (fun k => p ∣ k), add_sub_cancel_left]
  rw [hcut, sum_pairWeight_multiples]
  let t := ∑ k ∈ range (A + 1), pairWeight A B k
  have hdiff :
      (∑ k ∈ range (p * A + 1), pairWeight (p * A) (p * B) k) -
      (∑ k ∈ range (A + 1), pairWeight (p * A) (p * B) (p * k)) =
        ((∑ k ∈ range (p * A + 1), pairWeight (p * A) (p * B) k) - t) -
        ((∑ k ∈ range (A + 1), pairWeight (p * A) (p * B) (p * k)) - t) := by ring
  rw [hdiff]
  apply valGE_sub
  · exact full_pair_scaled_difference hp5 hA hB
  · dsimp [t]
    rw [← sum_sub_distrib]
    apply valGE_sum
    intro k hk
    exact choose_pair_scaled_difference hp5 hA hB

/-- The unit-cut bound also holds on any larger range and with capped valuations. -/
theorem unit_pair_sum_capped {A B M l r : ℕ} (hp5 : 5 ≤ p)
    (hM : A ≤ M) (hA : p ∣ A) (hB : p ∣ B) (hl : p^l ∣ A) (hr : p^r ∣ B) :
    valGE p ((l : ℤ) + r + (min l r : ℕ))
      (∑ k ∈ (range (M + 1)).filter (fun k => ¬p ∣ k),
        (A.choose k : ℚ)*(B.choose k : ℚ)) := by
  by_cases ha : A = 0
  · have hzero : (∑ k ∈ (range (M + 1)).filter (fun k => ¬p ∣ k),
          (A.choose k : ℚ)*(B.choose k : ℚ)) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hkp : 0 < k := Nat.pos_of_ne_zero (fun hz => (mem_filter.mp hk).2 (hz ▸ dvd_zero p))
      rw [Nat.choose_eq_zero_of_lt (ha.symm ▸ hkp), Nat.cast_zero, zero_mul]
    rw [hzero]
    exact valGE_zero _ _
  by_cases hb : B = 0
  · have hzero : (∑ k ∈ (range (M + 1)).filter (fun k => ¬p ∣ k),
          (A.choose k : ℚ)*(B.choose k : ℚ)) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hkp : 0 < k := Nat.pos_of_ne_zero (fun hz => (mem_filter.mp hk).2 (hz ▸ dvd_zero p))
      have hBk : B < k := by omega
      rw [Nat.choose_eq_zero_of_lt hBk, Nat.cast_zero, mul_zero]
    rw [hzero]
    exact valGE_zero _ _
  have hcut : (∑ k ∈ (range (A + 1)).filter (fun k => ¬p ∣ k), pairWeight A B k) =
      ∑ k ∈ (range (M + 1)).filter (fun k => ¬p ∣ k), pairWeight A B k := by
    apply sum_subset (filter_subset_filter _ (range_mono (by omega)))
    intro k hk hmissing
    have hk' := (mem_filter.mp hk).2
    have hlt : A < k := by
      by_contra hn
      exact hmissing (mem_filter.mpr ⟨mem_range.mpr (by omega), hk'⟩)
    simp [pairWeight, Nat.choose_eq_zero_of_lt hlt]
  have hvalA := (padicValNat_dvd_iff_le ha).1 hl
  have hvalB := (padicValNat_dvd_iff_le hb).1 hr
  change valGE p _ (∑ k ∈ (range (M+1)).filter (fun k => ¬p ∣ k), pairWeight A B k)
  rw [← hcut]
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have hposA : 0 < a := Nat.pos_of_ne_zero (fun hz => ha (by simp [hz]))
  have hposB : 0 < b := Nat.pos_of_ne_zero (fun hz => hb (by simp [hz]))
  apply valGE_mono _ (unit_cut_vandermonde hp5 hposA hposB)
  omega

end PathWordArithmetic

#print axioms PathWordArithmetic.choose_pair_scaled_difference
#print axioms PathWordArithmetic.unit_cut_vandermonde
#print axioms PathWordArithmetic.unit_pair_sum_capped
