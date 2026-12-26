module

public import CompositionKernels

@[expose] public section

namespace CompositionRatios

open Filter
open scoped Topology

noncomputable section

private theorem forward {p q δ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p+q=1)
    (hδ : 0 ≤ δ) {n k d : ℕ} (hk : k ≤ n) (hd : d < k)
    (hfar : q*k+δ*n ≤ (d:ℝ)) :
    binomial p q k (d+1) ≤ (1-δ)*binomial p q k d := by
  let D := ((d:ℝ)+1)*p
  let N := ((k:ℝ)-d)*q
  have hpos : 0 < D := by dsimp [D]; positivity
  have hp1 : p ≤ 1 := by linarith
  have hd1 : (d:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show d+1 ≤ n by omega)
  have hD : D ≤ (n:ℝ) := by
    dsimp [D]
    exact (mul_le_of_le_one_right (by positivity) hp1).trans hd1
  have hgap : D-N = (d:ℝ)+p-q*k := by
    dsimp [D,N]
    linear_combination (d:ℝ)*hpq
  have hgap' : δ*D ≤ D-N := by
    exact (mul_le_mul_of_nonneg_left hD hδ).trans (by rw [hgap]; linarith)
  have hcoef : N ≤ (1-δ)*D := by nlinarith
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = N*binomial p q k d := neighbor hd
    _ ≤ ((1-δ)*D)*binomial p q k d :=
      mul_le_mul_of_nonneg_right hcoef (binomial_nonneg hp.le hq _ _)
    _ = _ := by ring

private theorem backward {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p+q=1)
    (hδ : 0 ≤ δ) {n k d : ℕ} (hk : k ≤ n) (hd : d < k)
    (hfar : (d:ℝ)+1+δ*n ≤ q*k) :
    binomial p q k d ≤ (1-δ)*binomial p q k (d+1) := by
  let D := ((k:ℝ)-d)*q
  let N := ((d:ℝ)+1)*p
  have hd' : (d:ℝ) < (k:ℝ) := by exact_mod_cast hd
  have hpos : 0 < D := by dsimp [D]; positivity
  have hq1 : q ≤ 1 := by linarith
  have hk' : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
  have hD : D ≤ (n:ℝ) := by
    dsimp [D]
    exact (mul_le_of_le_one_right (by positivity) hq1).trans (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hgap : D-N = q*k-(d:ℝ)-p := by
    dsimp [D,N]
    linear_combination -(d:ℝ)*hpq
  have hgap' : δ*D ≤ D-N := by
    exact (mul_le_mul_of_nonneg_left hD hδ).trans (by rw [hgap]; linarith)
  have hcoef : N ≤ (1-δ)*D := by nlinarith
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = N*binomial p q k (d+1) := (neighbor hd).symm
    _ ≤ ((1-δ)*D)*binomial p q k (d+1) :=
      mul_le_mul_of_nonneg_right hcoef (binomial_nonneg hp hq.le _ _)
    _ = _ := by ring

private theorem forward_chain {p q δ : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hpq : p+q=1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n k a : ℕ}
    (hk : k ≤ n) (hfar : q*k+δ*n ≤ (a:ℝ)) (h : ℕ) (hh : a+h ≤ k) :
    binomial p q k (a+h) ≤ (1-δ)^h := by
  induction h with
  | zero => simpa only [add_zero,pow_zero] using binomial_le_one hp.le hq hpq k a
  | succ h ih =>
    rw [show a+(h+1)=a+h+1 by omega]
    have hfar' : q*k+δ*n ≤ ((a+h:ℕ):ℝ) :=
      hfar.trans (by exact_mod_cast (show a ≤ a+h by omega))
    calc
      _ ≤ (1-δ)*binomial p q k (a+h) := forward hp hq hpq hδ0 hk (by omega) hfar'
      _ ≤ (1-δ)*(1-δ)^h := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ = _ := by rw [pow_succ']

private theorem backward_chain {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hpq : p+q=1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n k : ℕ}
    (hk : k ≤ n) (h a : ℕ) (hh : a+h ≤ k)
    (hfar : ((a+h:ℕ):ℝ)+δ*n ≤ q*k) :
    binomial p q k a ≤ (1-δ)^h := by
  induction h generalizing a with
  | zero => simpa only [pow_zero] using binomial_le_one hp hq.le hpq k a
  | succ h ih =>
    have hfar' : (a:ℝ)+1+δ*n ≤ q*k := by
      have hle : a+1 ≤ a+(h+1) := by omega
      have hc : ((a+1:ℕ):ℝ) ≤ ((a+(h+1):ℕ):ℝ) := by exact_mod_cast hle
      simpa only [Nat.cast_add, Nat.cast_one] using (add_le_add_left hc _).trans hfar
    calc
      _ ≤ (1-δ)*binomial p q k (a+1) := backward hp hq hpq hδ0 hk (by omega) hfar'
      _ ≤ (1-δ)*(1-δ)^h := by
        refine mul_le_mul_of_nonneg_left (ih (a+1) (by omega) ?_) (by linarith)
        rwa [show a+1+h=a+(h+1) by omega]
      _ = _ := by rw [pow_succ']

/-- Off-center entries of the binomial kernel are uniformly exponentially small. -/
theorem exponential_tails {p q η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ d : ℕ,
        η*n ≤ |(d:ℝ)-q*k| → binomial p q k d ≤ rate^n := by
  let R : ℝ := 1-η/2
  let rate : ℝ := R^(η/4)
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  refine ⟨rate, Real.rpow_pos_of_pos hR0 _, Real.rpow_lt_one hR0.le hR1 (by positivity), ?_⟩
  have hn' : ∀ᶠ n : ℕ in atTop, (4/η : ℝ) ≤ (n:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hn'] with n hn k hk d hd
  have hn4 : 1 ≤ η*(n:ℝ)/4 := by
    have := (div_le_iff₀ hη0).mp hn
    nlinarith
  by_cases hdk : k < d
  · rw [binomial_zero hdk]
    positivity
  let h : ℕ := ⌊η*(n:ℝ)/2⌋₊
  have hh : (h:ℝ) ≤ η*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hh' : η*(n:ℝ)/4 ≤ (h:ℝ) := by
    have ht := Nat.lt_floor_add_one (η*(n:ℝ)/2)
    change η*(n:ℝ)/2 < (h:ℝ)+1 at ht
    linarith
  have hpower : R^h ≤ rate^n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    change R^(h:ℝ) ≤ (R^(η/4))^(n:ℝ)
    rw [← Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hR0 hR1.le (by linarith)
  apply le_trans _ hpower
  by_cases hsign : 0 ≤ (d:ℝ)-q*k
  · rw [abs_of_nonneg hsign] at hd
    have hh_le : h ≤ d := by
      have hc : (h:ℝ) ≤ (d:ℝ) := by nlinarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) k)]
      exact_mod_cast hc
    have hfar : q*k+(η/2)*n ≤ ((d-h:ℕ):ℝ) := by
      rw [Nat.cast_sub hh_le]
      linarith
    have hchain := forward_chain hp hq.le hpq (show 0 ≤ η/2 by positivity)
      (show η/2 ≤ 1 by linarith) hk hfar h (by omega)
    rwa [Nat.sub_add_cancel hh_le] at hchain
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hd
    have hq1 : q ≤ 1 := by linarith [hp.le]
    have hbound : q*(k:ℝ) ≤ (k:ℝ) := by
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq1
    have hdk' : d+h ≤ k := by
      have hc : (d:ℝ)+(h:ℝ) ≤ (k:ℝ) := by linarith
      exact_mod_cast hc
    apply backward_chain hp.le hq hpq (show 0 ≤ η/2 by positivity)
      (show η/2 ≤ 1 by linarith) hk h d hdk'
    push_cast
    linarith

end
end CompositionRatios
