import ReflectedBlock
import SearchTransfer

/-! Keep the prime gap, Chebyshev and small integer inputs explicit. -/
namespace IntervalLCM

structure PrimeInput : Prop where
  coarse18 : ∀ e : ℕ, M 0 (18*e) ≤ 135000000^e
  coarse17 : ∀ e : ℕ, M 0 (17*e) ≤ 48000000^e
  fine18 : ∀ e : ℕ, 100000000 ≤ 18*e → M 0 (18*e) ≤ 69000000^e
  fine17 : ∀ e : ℕ, 100000000 ≤ 17*e → M 0 (17*e) ≤ 26000000^e
  short : ∀ m k : ℕ, 2 ≤ k → k ≤ m → noPrimes m k →
    4000000000000000000 ≤ m+k → 36082898*k ≤ m+k
  record1 : ∀ m k : ℕ, 2 ≤ k → k ≤ m → noPrimes m k →
    m+k < 4000000000000000000 → k ≤ 1475
  record2 : ∀ m k : ℕ, 2 ≤ k → k ≤ m → noPrimes m k →
    m < 110000000000 → k ≤ 464
  record3 : ∀ m k : ℕ, 2 ≤ k → k ≤ m → noPrimes m k →
    m < 15000000000 → k ≤ 382

def smallRadii : Prop := ∀ k a : ℕ, 2 ≤ k → k ≤ 464 → 2*a ≤ k+1 →
  (k-1).factorial * M 0 (radius k a * (k-a)) < 15000000000^(k-a) * a.factorial

theorem strip_estimate {m k a c L B : ℕ} (ha : a<k) (hb : bounded m k a)
    (hf : c^(k-a) * (k-1).factorial ≤ a.factorial * L^(k-a))
    (hp : M 0 (radius k a * (k-a)) ≤ B^(k-a)) :
    c*(m+1) ≤ L*B := by
  apply (Nat.pow_le_pow_iff_left (by omega : k-a ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos a)
  rw [mul_pow, mul_pow, mul_assoc]
  calc
    _ ≤ c^(k-a) * ((k-1).factorial * M 0 (radius k a * (k-a))) :=
      Nat.mul_le_mul_left _ hb
    _ ≤ (a.factorial * L^(k-a)) * B^(k-a) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul hf hp
    _ = _ := by rw [mul_assoc, mul_comm a.factorial]

private theorem smaller {k a e b : ℕ} (h : ¬ a ≤ 1+(k-1)/10)
    (hp : M 0 (17*e) ≤ b^e) : M 0 (radius k a * e) ≤ b^e := by
  have hr : radius k a ≤ 17 := by unfold radius; split_ifs <;> omega
  exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero _ _))
    (mono_M (Nat.mul_le_mul_right e hr))) hp

theorem analytic_reduction (P : PrimeInput) (S : smallRadii) : analyticReduction := by
  intro m k a hk hkm ha hp hb
  have hlt : a<k := by omega
  have hfac := single_block (c:=1) (L:=k) hlt (by omega) (by omega)
  have hc : M 0 (radius k a * (k-a)) ≤ 135000000^(k-a) := by
    have hr : radius k a ≤ 18 := by unfold radius;split_ifs <;> omega
    exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero _ _))
      (mono_M (Nat.mul_le_mul_right (k-a) hr))) (P.coarse18 _)
  have hx := strip_estimate hlt hb hfac hc
  have hbig : m+k < 4000000000000000000 := by
    by_contra! he
    have hs := P.short m k hk hkm hp he
    have hug : 1000000000 ≤ k := by omega
    by_cases hh : a ≤ 1+(k-1)/10
    · have hr : radius k a = 18 := by simp [radius,hh]
      have hbound := P.fine18 (k-a) (by omega)
      rw [← hr] at hbound
      have := strip_estimate hlt hb (two_blocks hug hh) hbound
      omega
    · have := strip_estimate hlt hb hfac (smaller hh (P.fine17 (k-a) (by omega)))
      omega
  have hrec := P.record1 m k hk hkm hp hbig
  have hm : m < 110000000000 := by
    by_cases hh : a ≤ 1+(k-1)/10
    · have hg := single_block (c:=2) (L:=k+a) hlt (by omega) (by omega)
      have := strip_estimate hlt hb hg hc
      omega
    · have := strip_estimate hlt hb hfac (smaller hh (P.coarse17 _))
      omega
  have hs := S k a hk (P.record2 m k hk hkm hp hm) ha
  have hm' : m < 15000000000 := by
    by_contra! he
    exact (not_lt_of_ge ((Nat.mul_le_mul_right a.factorial
      (Nat.pow_le_pow_left (show 15000000000 ≤ m+1 by omega) (k-a))).trans hb)) hs
  exact ⟨hm',P.record3 m k hk hkm hp hm'⟩

end IntervalLCM
#print axioms IntervalLCM.strip_estimate
#print axioms IntervalLCM.analytic_reduction
