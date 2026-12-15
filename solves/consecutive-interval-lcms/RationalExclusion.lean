import SearchTransfer
import IntervalDefect

namespace IntervalLCM

/-- The third analytic input is just the primorial-type bound for lcm(1,...,k). -/
theorem ratio_start {n m k : ℕ} (hk : 2 ≤ k) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) : m+1 < 3*(n+k) := by
  have hi := defect_comparison eq
  have hb := Nat.mul_lt_mul_of_pos_right hψ (pow_pos (show 0 < n+k by omega) k)
  rw [← mul_pow] at hb
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_left h k)) (lt_of_le_of_lt hi hb)

theorem price_exclusion (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    {s t : ℕ} (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (hm : meets n m k s t) : 18 < price s t := by
  have hh := width_exclusion hA hF hk hd eq hs ht hc
  have hl := compressed_span hk hs ht hc hm
  by_contra! h
  exact (not_lt_of_ge (hl.trans (Nat.mul_le_mul_right _ h))) hh

theorem ratio_end (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) : m+k < 3*(n+1) := by
  have hx := ratio_start hk eq hψ
  by_contra! h
  have hm : meets n m k 3 1 := by unfold meets;omega
  have hbad := price_exclusion hA hF hk hd eq (by decide) (by decide) (by decide) hm
  norm_num [price] at hbad

theorem no_small_ratio (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) {s t : ℕ} (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (hm : meets n m k s t) : 18 < s+t ∧ 10 ≤ s := by
  have ho := align_order hd ht hm
  have hb := price_exclusion hA hF hk hd eq hs ht hc hm
  unfold price at hb
  split at hb
  · rename_i he
    subst t
    have hx := ratio_end hA hF hk hd eq hψ
    have hle := Nat.mul_le_mul_right (n+1) (show 3 ≤ s by omega)
    have hl := hm.1
    rw [one_mul] at hl
    omega
  · omega

theorem fraction_cost (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) {x y : ℕ} (hx : x ∈ terms n k) (hy : y ∈ terms m k) :
    10 * y.gcd x ≤ y := by
  let g := y.gcd x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (term_pos hy)
  let s := y/g
  let t := x/g
  have h1 : s*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_left y x)
  have h2 : t*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_right y x)
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd (term_pos hx) (Nat.gcd_dvd_right y x)) hg
  have hs : 2 ≤ s := by
    have hxy := (bounds hx).2.trans hd
    have hmy := (bounds hy).1
    by_contra! h
    have hp := Nat.mul_le_mul_right g (show s ≤ t by omega)
    omega
  have hc : s.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have hm : meets n m k s t := by
    have ha : s*x=t*y := by rw [← h1,← h2]; ring
    have l := Nat.mul_le_mul_left s (show n+1 ≤ x from (bounds hx).1)
    have r := Nat.mul_le_mul_left t (show m+1 ≤ y from (bounds hy).1)
    have u := Nat.mul_le_mul_left s (bounds hx).2
    have v := Nat.mul_le_mul_left t (bounds hy).2
    exact ⟨l.trans (ha ▸ v),r.trans (ha ▸ u)⟩
  have h10 := (no_small_ratio hA hF hk hd eq hψ hs ht hc hm).2
  exact le_trans (Nat.mul_le_mul_right g h10) (le_of_eq h1)

end IntervalLCM
#print axioms IntervalLCM.price_exclusion
#print axioms IntervalLCM.no_small_ratio
#print axioms IntervalLCM.fraction_cost
