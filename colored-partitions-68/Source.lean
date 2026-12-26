module

public import Cartier

@[expose] public section

namespace CompositePartitions

open PowerSeries

/-- The ordinary partition count for powers of the base. Delete one unit part,
or divide a partition with no unit parts by the base. -/
def uncolored (k : ℕ) (hk : 2 ≤ k) : ℕ → ℕ
  | 0 => 1
  | n + 1 => uncolored k hk n +
      if k ∣ n + 1 then uncolored k hk ((n + 1) / k) else 0
termination_by n => n
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (by omega)

def geometric (R : Type*) [Semiring R] : PowerSeries R := mk (fun _ => 1)

def ordinary (R : Type*) [Semiring R] (k : ℕ) (hk : 2 ≤ k) : PowerSeries R :=
  mk (fun n => (uncolored k hk n : R))

/-- Size one has km colors and the larger sizes have (k-1)m colors. -/
noncomputable def sourceSeries (R : Type*) [Semiring R] (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    PowerSeries R := geometric R ^ m * ordinary R k hk ^ ((k - 1) * m)

noncomputable def count (k : ℕ) (hk : 2 ≤ k) (m n : ℕ) : ℕ :=
  coeff n (sourceSeries ℕ k hk m)

@[simp] theorem coeff_geometric {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (geometric R) = 1 := rfl

@[simp] theorem constantCoeff_geometric (R : Type*) [Semiring R] :
    constantCoeff (geometric R) = 1 := rfl

@[simp] theorem constantCoeff_ordinary (R : Type*) [Semiring R] (k : ℕ) (hk : 2 ≤ k) :
    constantCoeff (ordinary R k hk) = 1 := by
  change (uncolored k hk 0 : R) = 1
  rw [uncolored]
  simp

@[simp] theorem constantCoeff_sourceSeries (R : Type*) [Semiring R]
    (k : ℕ) (hk : 2 ≤ k) (m : ℕ) : constantCoeff (sourceSeries R k hk m) = 1 := by
  simp [sourceSeries]

theorem geometric_mul_base {R : Type*} [Ring R] :
    (1 - X) * geometric R = 1 := by
  ext n
  cases n <;> simp [sub_mul, coeff_succ_X_mul]

theorem ordinary_mahler {R : Type*} [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    (1 - X) * ordinary R k hk = expand k (by omega : k ≠ 0) (ordinary R k hk) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_expand]
      simp only [ordinary, coeff_mk]
      rw [show uncolored k hk (n + 1) = uncolored k hk n +
        (if k ∣ n + 1 then uncolored k hk ((n + 1) / k) else 0) by rw [uncolored]]
      split_ifs with h <;> simp

theorem ordinary_eq {R : Type*} [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    ordinary R k hk = geometric R * expand k (by omega : k ≠ 0) (ordinary R k hk) := by
  rw [← ordinary_mahler, ← mul_assoc, mul_comm (geometric R), geometric_mul_base, one_mul]

theorem expand_base {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    expand k hk (1 - X : PowerSeries R) = (digitPolynomial R k : PowerSeries R) * (1 - X) := by
  have h : digitPolynomial R k * (1 - Polynomial.X) = 1 - Polynomial.X ^ k :=
    geom_sum_mul_neg _ _
  have h' := congrArg (fun P : Polynomial R => (P : PowerSeries R)) h
  simpa only [map_sub, map_one, expand_X, Polynomial.coe_mul, Polynomial.coe_one,
    Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X] using h'.symm

theorem geometric_split {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    geometric R = (digitPolynomial R k : PowerSeries R) * expand k hk (geometric R) := by
  have hu : IsUnit (1 - X : PowerSeries R) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hu.mul_left_cancel
  rw [geometric_mul_base, ← mul_assoc, mul_comm (1 - X), ← expand_base k hk,
    ← map_mul, geometric_mul_base, map_one]

theorem source_mahler {R : Type*} [CommRing R] (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    (1 - X) ^ ((k - 1) * m) * sourceSeries R k hk m =
      (digitPolynomial R k : PowerSeries R) ^ m *
        expand k (by omega : k ≠ 0) (sourceSeries R k hk m) := by
  simp only [sourceSeries, map_mul, map_pow]
  rw [← ordinary_mahler k hk, mul_pow]
  rw [show (digitPolynomial R k : PowerSeries R) ^ m *
        ((expand k (by omega : k ≠ 0) (geometric R)) ^ m *
          ((1 - X) ^ ((k - 1) * m) * (ordinary R k hk) ^ ((k - 1) * m))) =
        ((digitPolynomial R k : PowerSeries R) * expand k (by omega : k ≠ 0) (geometric R)) ^ m *
          ((1 - X) ^ ((k - 1) * m) * (ordinary R k hk) ^ ((k - 1) * m)) by rw [mul_pow]; ring,
    ← geometric_split k (by omega)]
  ring

theorem source_coeff_cast {R : Type*} [Semiring R] (k : ℕ) (hk : 2 ≤ k) (m n : ℕ) :
    coeff n (sourceSeries R k hk m) = (count k hk m n : R) := by
  have hy : map (Nat.castRingHom R) (geometric ℕ) = geometric R := by
    ext j
    simp [coeff_map]
  have hb : map (Nat.castRingHom R) (ordinary ℕ k hk) = ordinary R k hk := by
    ext j
    simp [coeff_map, ordinary]
  have h : map (Nat.castRingHom R) (sourceSeries ℕ k hk m) = sourceSeries R k hk m := by
    simp only [sourceSeries, map_mul, map_pow, hy, hb]
  rw [← h, coeff_map]
  rfl

/-- A finite Euler product with the ordinary part sizes up through the given height. -/
noncomputable def finiteProduct {R : Type*} [CommRing R]
    (k : ℕ) (hk : 2 ≤ k) (c : ℕ) : ℕ → PowerSeries R
  | 0 => 1
  | h + 1 => expand k (by omega : k ≠ 0) (finiteProduct k hk c h) * geometric R ^ c

theorem ordinary_coeff_finite {R : Type*} [CommRing R] (k : ℕ) (hk : 2 ≤ k) (c h n : ℕ)
    (hn : n < k ^ h) :
    coeff n ((ordinary R k hk) ^ c) = coeff n (finiteProduct k hk c h : PowerSeries R) := by
  induction h generalizing n with
  | zero =>
      have hn0 : n = 0 := by simpa using hn
      simp [hn0, coeff_zero_eq_constantCoeff, finiteProduct]
  | succ h ih =>
      have he : (ordinary R k hk) ^ c =
          expand k (by omega : k ≠ 0) ((ordinary R k hk) ^ c) * geometric R ^ c := by
        conv_lhs => rw [ordinary_eq k hk, mul_pow]
        rw [map_pow, mul_comm]
      rw [he, finiteProduct, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hh := Finset.mem_antidiagonal.mp hij
      rw [coeff_expand, coeff_expand]
      split_ifs with hi
      · obtain ⟨v, hv⟩ := hi
        have hpos : 0 < k := by omega
        have hv' : ij.1 / k = v := by rw [hv, Nat.mul_div_cancel_left _ hpos]
        rw [hv', ih v]
        rw [pow_succ, mul_comm] at hn
        exact Nat.lt_of_mul_lt_mul_left (by omega : k * v < k * k ^ h)
      · rfl

theorem source_euler_product (k : ℕ) (hk : 2 ≤ k) (m h n : ℕ) (hn : n < k ^ h) :
    (count k hk m n : ℤ) =
      coeff n (geometric ℤ ^ m *
        ∏ j ∈ Finset.range h,
          expand (k ^ j) (by positivity) (geometric ℤ ^ ((k - 1) * m))) := by
  have hprod (c s : ℕ) : (finiteProduct k hk c s : PowerSeries ℤ) =
      ∏ j ∈ Finset.range s, expand (k ^ j) (by positivity) (geometric ℤ ^ c) := by
    induction s with
    | zero => simp [finiteProduct]
    | succ s ih =>
        rw [finiteProduct, ih, Finset.prod_range_succ', map_prod]
        simp only [pow_zero, expand_one_apply]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simpa only [pow_succ'] using
          (expand_mul k (by omega : k ≠ 0) (k ^ i) (by positivity) (geometric ℤ ^ c)).symm
  rw [← hprod, ← source_coeff_cast, sourceSeries, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh := Finset.mem_antidiagonal.mp hij
  rw [ordinary_coeff_finite k hk _ h _ (by omega)]

theorem count_positive (k : ℕ) (hk : 2 ≤ k) (m n : ℕ) (hm : 0 < m) :
    0 < count k hk m n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let F : PowerSeries ℕ := geometric ℕ ^ j * ordinary ℕ k hk ^ ((k - 1) * (j + 1))
  have hF : constantCoeff F = 1 := by simp [F]
  have hc : count k hk (j + 1) n = coeff n (geometric ℕ * F) := by
    unfold count sourceSeries F
    rw [pow_succ', mul_assoc]
  rw [hc, coeff_mul]
  have hterm : coeff n (geometric ℕ) * coeff 0 F = 1 := by
    rw [coeff_geometric, coeff_zero_eq_constantCoeff_apply, hF, one_mul]
  let weight (ij : ℕ × ℕ) := coeff ij.1 (geometric ℕ) * coeff ij.2 F
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by simp)
  have hbound : weight (n, 0) ≤ ∑ ij ∈ Finset.antidiagonal n, weight ij :=
    Finset.single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) hmem
  change 1 ≤ ∑ ij ∈ Finset.antidiagonal n, weight ij
  exact hterm ▸ hbound

end CompositePartitions
