import Variation.Record

/-!
# Where can the future maximum move?

Take the logarithm of the mean after dividing by a power a > γ.
A peak at n means any maximizer on the tail starting at n.
When we pass from n to Bn, the price cannot fall by more than
(a−b) log B because a growth factor B^b is guaranteed.
If no peak is passed, the price cannot fall at all.
-/

noncomputable section
namespace Variation
open Real

structure PeakMap (a : ℝ) where
  atSize : ℕ → ℕ
  later : ∀ n ≥ 2, n ≤ atSize n
  top : ∀ n ≥ 2, ∀ s ≥ n, ratio a s ≤ ratio a (atSize n)

theorem peak_exists {a : ℝ} (ha : γ < a) : Nonempty (PeakMap a) := by
  have h : ∀ n, ∃ t ≥ n, 2 ≤ n → ∀ s ≥ n, ratio a s ≤ ratio a t := by
    intro n
    by_cases p : 2 ≤ n
    · obtain ⟨t,u,v⟩ := next_peak ha n (by omega)
      exact ⟨t,u,fun _ => v⟩
    exact ⟨n,le_rfl,fun hn => (p hn).elim⟩
  choose g u v using h
  exact ⟨g,fun n _ => u n,v⟩

def priceAt (a : ℝ) (n : ℕ) := log (r n n) - a * log n

theorem price_eq {n : ℕ} (hn : 0 < n) (a : ℝ) : priceAt a n = log (ratio a n) := by
  have p := zero_lt_one.trans_le (r_one hn hn)
  rw [ratio,log_div p.ne' (by positivity), log_rpow (by positivity),priceAt]

namespace PeakMap
variable {a b : ℝ} {B n : ℕ} (P : PeakMap a)

def F (n : ℕ) := priceAt a (P.atSize n)

theorem size (hn : 2 ≤ n) : 2 ≤ P.atSize n := hn.trans (P.later n hn)

theorem record (hn : 2 ≤ n) : Record a (P.atSize n) := by
  have h := P.size hn
  refine ⟨by omega,fun m hm => ?_⟩
  have : 0 < m := by omega
  rw [← div_le_iff₀ (by positivity : 0 < (m:ℝ)^a)]
  exact P.top n hn _ ((P.later n hn).trans hm)

theorem maximal (hn : 2 ≤ n) {s : ℕ} (hs : n ≤ s) : priceAt a s ≤ P.F n := by
  have e := P.size hn
  rw [F,price_eq (by omega : 0 < s),price_eq (by omega : 0 < P.atSize n)]
  exact log_le_log (ratio_pos _ (by omega)) (P.top n hn s hs)

/-- The loss in a single step. -/
theorem fall (g : GainAt B b) (hn : 2 ≤ n) :
    P.F n - P.F (B*n) ≤ (a-b)*log B := by
  have p := P.size hn
  have v : 0 < P.atSize n := by omega
  have z := g.1
  have q : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have u := P.maximal (n := B*n) (hn.trans (Nat.le_mul_of_pos_left n (by omega)))
    (Nat.mul_le_mul_left B (P.later n hn))
  have rpos := zero_lt_one.trans_le (r_one v v)
  have h := log_le_log (by positivity) (g.2 _ p)
  rw [log_mul (by positivity) rpos.ne',log_rpow q] at h
  unfold F priceAt at u ⊢
  rw [Nat.cast_mul,log_mul q.ne' (by positivity)] at u
  linarith only [h,u]

theorem flat (hB : 2 ≤ B) (hn : 2 ≤ n) (h : B*n ≤ P.atSize n) :
    P.F n - P.F (B*n) ≤ 0 :=
  sub_nonpos.mpr (P.maximal (hn.trans (Nat.le_mul_of_pos_left n (by omega))) h)

theorem envelope (h : γ < a) (hn : 2 ≤ n) :
    P.F n ≤ log (4*(2:ℝ)^γ) - (a-γ)*log n := by
  have p : 0 < n := by omega
  have q := p.trans_le (P.later n hn)
  have z := zero_lt_one.trans_le (r_one q q)
  have u := log_le_log z (sharp_mean q)
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at u
  unfold F priceAt
  have v := log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr (P.later n hn))
  linarith only [u,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h.le)]

end PeakMap
end Variation
