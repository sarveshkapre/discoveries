import Mathlib

namespace Lhl.PublicSeed

open scoped BigOperators

private theorem step_sum (z : ℝ) (n : ℕ) (hz : z ≤ 1 + (n : ℝ) / 8) :
    z ≤ 1 + ∑ k ∈ Finset.range n, (if 1 + (k : ℝ)/8 < z then (1:ℝ)/8 else 0) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    by_cases h : 1 + (n : ℝ)/8 < z
    · have full : ∀ k ∈ Finset.range (n+1), 1 + (k : ℝ)/8 < z := by
        intro k hk
        have hn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        linarith
      rw [Finset.sum_congr rfl (fun k hk => if_pos (full k hk))]
      simpa [div_eq_mul_inv] using hz
    · rw [Finset.sum_range_succ, if_neg h, add_zero]
      exact ih (le_of_not_gt h)

private theorem geom_thirteen (n : ℕ) :
    (∑ k ∈ Finset.range n, ((8:ℝ)/13)^k) ≤ 13/5 := by
  have h : (∑ k ∈ Finset.range n, ((8:ℝ)/13)^k) * (1-8/13) =
      1 - ((8:ℝ)/13)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have := pow_nonneg (by norm_num : (0:ℝ) ≤ 8/13) n
  linarith

private theorem exp_tail_half (k : ℕ) :
    Real.exp (-(1+(k:ℝ)/2)) / (1-Real.exp (-(1+(k:ℝ)/2))) ≤
      (3/5) * ((8:ℝ)/13)^k := by
  have e1 : (8:ℝ)/3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ehalf : (13:ℝ)/8 ≤ Real.exp (1/2) := by
    have h := Real.exp_pos (1/2)
    have hs : Real.exp (1/2) ^ 2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    by_contra! hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ Real.exp (1/2)+13/8 by positivity)]
  have e1' : Real.exp (-1) ≤ (3:ℝ)/8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<3/8)]
    norm_num at e1 ⊢
    exact e1
  have ehalf' : Real.exp (-(1/2)) ≤ (8:ℝ)/13 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8/13)]
    norm_num at ehalf ⊢
    exact ehalf
  have hx : Real.exp (-(1+(k:ℝ)/2)) ≤ 3/8 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) e1'
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hv : Real.exp (-(1+(k:ℝ)/2)) ≤ (3/8)*((8:ℝ)/13)^k := by
    rw [show -(1+(k:ℝ)/2) = -1 + k * (-(1/2)) by ring, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul e1' (pow_le_pow_left₀ (Real.exp_pos _).le ehalf' _) (by positivity) (by norm_num)
  have hd : 0 < 1-Real.exp (-(1+(k:ℝ)/2)) := by linarith
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg (show (0:ℝ) ≤ ((8:ℝ)/13)^k by positivity)
    (sub_nonneg.mpr hx)]

/-- The tail-integral estimate from draft #111, using finite geometric
sums at thresholds 1+k/8 after normalization by sqrt(a/K). -/
theorem fact_tail_integrate {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ)
    (_hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) (a K : ℝ) (ha : 1 ≤ a) (hK : 1 ≤ K)
    (htail : ∀ u : ℝ, 0 < u →
      ((Finset.univ.filter (fun ω => Real.sqrt ((a + u) / (2 * K)) < Y ω)).card : ℝ)
        / Fintype.card Ω ≤ Real.exp (-u) / (1 - Real.exp (-u))) :
    (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, Y ω ≤ (6 / 5) * Real.sqrt (a / K) := by
  classical
  let σ := Real.sqrt (a/K)
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (div_pos (by linarith) (by linarith))
  let Z := fun w => Y w / σ
  let m := (Fintype.card Ω : ℝ)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * (1/σ))
  have hbound (w : Ω) : Z w ≤ 1 + (n:ℝ)/8 := by
    have := div_le_div_of_nonneg_right (hY1 w) hσ.le
    dsimp [Z]
    linarith
  let event (k : ℕ) := Finset.univ.filter (fun w : Ω => 1 + (k:ℝ)/8 < Z w)
  have event_estimate (k : ℕ) : ((event k).card : ℝ)/m ≤ (3/5)*((8:ℝ)/13)^k := by
    let u : ℝ := 1 + (k:ℝ)/2
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hu : 0 < u := by dsimp [u]; linarith
    have hsquare : Real.sqrt ((a+u)/(2*K)) ≤ (1+(k:ℝ)/8)*σ := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, show σ^2 = a/K from Real.sq_sqrt (by positivity)]
      apply (div_le_iff₀ (show 0 < 2*K by linarith)).mpr
      field_simp
      have h : 0 ≤ (a-1) * (1+(k:ℝ)/2) := mul_nonneg (by linarith) (by positivity)
      have hh : 0 ≤ a * (k:ℝ)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      dsimp [u]
      nlinarith
    have hsub : event k ⊆ Finset.univ.filter
        (fun w : Ω => Real.sqrt ((a+u)/(2*K)) < Y w) := by
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsquare.trans_lt ((lt_div_iff₀ hσ).mp h)⟩
    have hcard := Finset.card_le_card hsub
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) hm.le).trans
      ((htail u hu).trans (exp_tail_half k))
  have hsum : ∑ w, Z w ≤ m + ∑ k ∈ Finset.range n, ((event k).card : ℝ)/8 := by
    calc
      _ ≤ ∑ w : Ω, (1 + ∑ k ∈ Finset.range n,
          (if 1+(k:ℝ)/8 < Z w then (1:ℝ)/8 else 0)) :=
        Finset.sum_le_sum fun w _ => step_sum (Z w) n (hbound w)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp [event, div_eq_mul_inv]
  have hsmall : (∑ k ∈ Finset.range n, ((event k).card : ℝ)/8) ≤ m * (39/200) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (m * ((3/5)*((8:ℝ)/13)^k)) / 8 := by
        gcongr with k _
        rw [mul_comm m]
        exact (div_le_iff₀ hm).mp (event_estimate k)
      _ = (m * (3/40)) * ∑ k ∈ Finset.range n, ((8:ℝ)/13)^k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (geom_thirteen n) hm.le]
  have hconvert : ∑ w, Z w = (∑ w, Y w) / σ := by simp [Z, Finset.sum_div]
  rw [hconvert] at hsum
  have hpre := (div_le_iff₀ hσ).mp (hsum.trans (add_le_add_right hsmall m))
  change m⁻¹ * (∑ w, Y w) ≤ (6/5)*σ
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hm).2
  nlinarith [mul_nonneg hm.le hσ.le]

#print axioms fact_tail_integrate

end Lhl.PublicSeed
