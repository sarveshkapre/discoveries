module

public import CompositionRenewal

@[expose] public section

namespace CompositionRatios

open Finset

noncomputable section

/-- The normalized coefficient recurrence. -/
structure Recurrence (r p q : ℝ) (b : ℕ → ℝ) : Prop where
  first : b 0 = 1
  equation (n : ℕ) (hn : 0 < n) :
    b n = ∑ j ∈ range (n+1), r^j *
      ∑ k ∈ range (n/2+1), b k * weight p q k (n-j)

theorem recurrence_one {r p q : ℝ} {b : ℕ → ℝ} (hb : Recurrence r p q b) :
    b 1 = r := by
  rw [hb.equation 1 (by decide)]
  norm_num [sum_range_succ, hb.first, weight, binomial]

private theorem power_degree {r p q : ℝ} (hr : r < 1) (hp : 0 < p) (hq : 0 < q) :
    ∃ D : ℕ, (2/3 : ℝ)^D ≤ 1-r ∧ (2/3 : ℝ)^D ≤ lowerMass p q := by
  have hpos : 0 < min (1-r) (lowerMass p q) := lt_min (sub_pos.mpr hr) (lowerMass_pos hp hq)
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2/3 : ℝ) < 1)
  exact ⟨D, (hD.trans_le (min_le_left _ _)).le, (hD.trans_le (min_le_right _ _)).le⟩

theorem polynomial_bounds {r p q : ℝ} {b : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hb : Recurrence r p q b) :
    ∃ D : ℕ, ∀ n : ℕ, r/((n:ℝ)+1)^D ≤ b n ∧ b n ≤ ((n:ℝ)+1)^D := by
  obtain ⟨D,hD1,hD2⟩ := power_degree hr1 hp hq
  refine ⟨D, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n=0
    · subst n
      simp only [hb.first, Nat.cast_zero, zero_add, one_pow, div_one, le_refl, and_true]
      exact hr1.le
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let M : ℝ := ((n/2:ℕ):ℝ)+1
    let N : ℝ := (n:ℝ)+1
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hNpos : 0 < N := by dsimp [N]; positivity
    have hMN : M ≤ (2/3)*N := by
      have hnat : 3*(n/2+1) ≤ 2*(n+1) := by omega
      have hc : (3:ℝ)*(((n/2:ℕ):ℝ)+1) ≤ 2*((n:ℝ)+1) := by exact_mod_cast hnat
      dsimp [M,N]
      linarith
    have hpow : M^D ≤ (2/3)^D*N^D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hMpos.le hMN D
    have hkle {k : ℕ} (hk : k ∈ range (n/2+1)) : (k:ℝ)+1 ≤ M := by
      have h := mem_range.mp hk
      dsimp [M]
      gcongr
      omega
    have hnlt {k : ℕ} (hk : k ∈ range (n/2+1)) : k < n := by
      have h := mem_range.mp hk
      omega
    have hkBounds {k : ℕ} (hk : k ∈ range (n/2+1)) :
        r/M^D ≤ b k ∧ b k ≤ M^D := by
      have hD := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1) (hkle hk) D
      exact ⟨(div_le_div_of_nonneg_left hr0.le (by positivity) hD).trans (ih k (hnlt hk)).1,
        (ih k (hnlt hk)).2.trans hD⟩
    have hrow_upper (j : ℕ) :
        (∑ k ∈ range (n/2+1), b k * weight p q k (n-j)) ≤ M^D := by
      calc
        _ ≤ M^D * (∑ k ∈ range (n/2+1), weight p q k (n-j)) := by
          rw [Finset.mul_sum]
          exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hkBounds hk).2
            (weight_nonneg hp.le hq.le _ _)
        _ = M^D * renewal p q (n-j) := by
          rw [← renewal_extend p q (n-j) (n/2+1) (by omega)]
        _ ≤ M^D := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (renewal_le_one hp.le hq.le hpq _) (pow_nonneg hMpos.le _)
    have hupper : b n ≤ N^D := by
      have hgeo := (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (range (n+1))
        (fun j _ => pow_nonneg hr0.le j)
      rw [tsum_geometric_of_lt_one hr0.le hr1] at hgeo
      rw [hb.equation n hn]
      calc
        _ ≤ (∑ j ∈ range (n+1), r^j*M^D) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow_upper j) (pow_nonneg hr0.le _)
        _ = (∑ j ∈ range (n+1), r^j)*M^D := by rw [sum_mul]
        _ ≤ (1-r)⁻¹ * M^D := mul_le_mul_of_nonneg_right hgeo (pow_nonneg hMpos.le D)
        _ = M^D/(1-r) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ N^D := by
          apply (div_le_iff₀ (sub_pos.mpr hr1)).mpr
          rw [mul_comm (N^D)]
          exact hpow.trans (mul_le_mul_of_nonneg_right hD1 (pow_nonneg hNpos.le _))
    refine ⟨?_, hupper⟩
    by_cases hn1 : n=1
    · subst n
      rw [recurrence_one hb]
      apply div_le_self hr0.le
      exact one_le_pow₀ (by norm_num)
    have hn2 : 2 ≤ n := by omega
    have hrow_lower :
        r/M^D * renewal p q n ≤ ∑ k ∈ range (n/2+1), b k * weight p q k n := by
      rw [renewal_extend p q n (n/2+1) le_rfl, Finset.mul_sum]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hkBounds hk).1
        (weight_nonneg hp.le hq.le _ _)
    have hnonneg : ∀ j ∈ range (n+1),
        0 ≤ r^j * ∑ k ∈ range (n/2+1), b k * weight p q k (n-j) := by
      intro j _
      apply mul_nonneg (pow_nonneg hr0.le _)
      exact sum_nonneg fun k hk => mul_nonneg ((div_nonneg hr0.le (pow_nonneg hMpos.le _)).trans
        (hkBounds hk).1) (weight_nonneg hp.le hq.le _ _)
    change r/N^D ≤ b n
    calc
      _ ≤ r/M^D * lowerMass p q := by
        have hcomp : M^D ≤ lowerMass p q*N^D :=
          hpow.trans (mul_le_mul_of_nonneg_right hD2 (pow_nonneg hNpos.le _))
        apply (div_le_iff₀ (pow_pos hNpos _)).mpr
        calc
          r ≤ (r*(lowerMass p q*N^D))/M^D :=
            (le_div_iff₀ (pow_pos hMpos _)).mpr (mul_le_mul_of_nonneg_left hcomp hr0.le)
          _ = _ := by simp only [div_eq_mul_inv]; ring
      _ ≤ r/M^D * renewal p q n :=
        mul_le_mul_of_nonneg_left (renewal_ge hp.le hq.le hpq n hn2) (by positivity)
      _ ≤ ∑ k ∈ range (n/2+1), b k * weight p q k n := hrow_lower
      _ ≤ b n := by
        rw [hb.equation n hn]
        have hh := single_le_sum (f := fun j => r^j *
          ∑ k ∈ range (n/2+1), b k * weight p q k (n-j)) hnonneg
          (mem_range.mpr (Nat.zero_lt_succ n))
        simpa only [pow_zero, one_mul, Nat.sub_zero] using hh

end
end CompositionRatios
