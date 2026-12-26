module

public import CompositionTails

@[expose] public section

namespace CompositionRatios

open Filter

noncomputable section

theorem exponential_weights {p q η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ m : ℕ,
        η*n ≤ |(m:ℝ)-(2+q)*k| → weight p q k m ≤ rate^n := by
  obtain ⟨rate,h0,h1,he⟩ := exponential_tails hp hq hpq hη0 hη1
  refine ⟨rate,h0,h1,?_⟩
  filter_upwards [he] with n hn k hk m hm
  by_cases hh : 2*k ≤ m
  · rw [weight_at hh]
    apply hn k hk _
    convert hm using 2
    rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [weight_zero_left (by omega : m < 2*k)]
    positivity

theorem near_adjacent {p q ε η : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hε : 0 < ε) (hηp : η ≤ p/24) (hηq : η ≤ q/24) (hηε : η ≤ ε*p*q/16)
    {N k m : ℕ} (hN : 0 < N) (hl : (N:ℝ)/6 ≤ (k:ℝ)) (hlarge : 16 ≤ ε*q*N)
    (hnear : |(m:ℝ)-(2+q)*k| ≤ η*N) :
    |weight p q k (m+1)-weight p q k m| ≤ ε * weight p q k m := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hlo,hhi⟩ := abs_le.mp hnear
  have hmd : q*(N:ℝ)/8 ≤ (m:ℝ)-2*(k:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hl hq.le,
      mul_le_mul_of_nonneg_right hηq hN0.le]
  have hpk : p*(N:ℝ)/8 ≤ (k:ℝ)-((m:ℝ)-2*(k:ℝ)) := by
    have he : (k:ℝ)-((m:ℝ)-2*(k:ℝ)) = p*k - ((m:ℝ)-(2+q)*k) := by
      linear_combination -(k:ℝ)*hpq
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_right hηp hN0.le]
  have hm : 2*k ≤ m := by
    have h : (2:ℝ)*(k:ℝ) ≤ (m:ℝ) := by nlinarith [mul_pos hq hN0]
    exact_mod_cast h
  let d := m-2*k
  have hd : (d:ℝ) = (m:ℝ)-2*(k:ℝ) := by
    dsimp [d]
    simp [Nat.cast_sub hm]
  have hdlt : d < k := by
    have hdk : (d:ℝ) < (k:ℝ) := by rw [hd]; nlinarith [mul_pos hp hN0]
    exact_mod_cast hdk
  have hex : m+1-2*k = d+1 := by dsimp [d]; omega
  rw [weight_at (show 2*k ≤ m+1 by omega), weight_at hm, hex]
  change |binomial p q k (d+1)-binomial p q k d| ≤ ε*binomial p q k d
  let D := ((d:ℝ)+1)*p
  let E := q*k-(d:ℝ)-p
  have hdpos : 0 < D := by dsimp [D]; positivity
  have he : D*(binomial p q k (d+1)-binomial p q k d) = E*binomial p q k d := by
    rw [mul_sub]
    change ((d:ℝ)+1)*p * binomial p q k (d+1) - D*binomial p q k d = _
    rw [neighbor hdlt, ← sub_mul]
    congr 1
    dsimp [D,E]
    linear_combination -(d:ℝ)*hpq
  have hab : |E| ≤ η*N+p := by
    have h : |q*k-(d:ℝ)| ≤ η*N := by
      rw [abs_sub_comm, hd]
      convert hnear using 2
      ring
    have ht := abs_sub_le (q*k-(d:ℝ)) 0 p
    simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hp] at ht
    exact ht.trans (add_le_add_left h p)
  have hsmall : η*N+p ≤ ε*D := by
    have hleft : η*N ≤ ε*p*q*N/16 := by
      have h := mul_le_mul_of_nonneg_right hηε hN0.le
      linarith
    have hright : p ≤ ε*p*q*N/16 := by
      have h := mul_le_mul_of_nonneg_left hlarge hp.le
      linarith
    have hDn : p*q*N/8 ≤ D := by
      have hd' : q*(N:ℝ)/8 ≤ (d:ℝ)+1 := by rw [hd]; linarith
      have h := mul_le_mul_of_nonneg_right hd' hp.le
      dsimp [D]
      linarith
    have h := mul_le_mul_of_nonneg_left hDn hε.le
    linarith
  apply (mul_le_mul_iff_right₀ hdpos).mp
  have hAbs := congrArg abs he
  rw [abs_mul D (binomial p q k (d+1)-binomial p q k d),
    abs_mul E (binomial p q k d), abs_of_pos hdpos,
    abs_of_nonneg (binomial_nonneg hp.le hq.le k d)] at hAbs
  rw [hAbs]
  calc
    _ ≤ (ε*D)*binomial p q k d :=
      mul_le_mul_of_nonneg_right (hab.trans hsmall) (binomial_nonneg hp.le hq.le _ _)
    _ = _ := by ring

end
end CompositionRatios
