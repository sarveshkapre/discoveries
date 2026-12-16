import RationalExclusion
import NumericTail

namespace IntervalLCM
open Finset

theorem both_costs (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) {x y : ℕ} (hx : x ∈ terms n k) (hy : y ∈ terms m k) :
    19 * y.gcd x ≤ x+y ∧ 5 * y.gcd x ≤ x := by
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
  have h19 := (no_small_ratio hA hF hk hd eq hψ hs ht hc hm).1
  have hsum := Nat.mul_le_mul_right g (show 19 ≤ s+t by omega)
  rw [add_mul,h1,h2] at hsum
  have h3 := ratio_end hA hF hk hd eq hψ
  have hu := (bounds hy).2
  have hl := (bounds hx).1
  have ht5 : 5 ≤ t := by
    by_contra! h
    have hu4 := Nat.mul_le_mul_right g (show t ≤ 4 by omega)
    omega
  exact ⟨by omega, (Nat.mul_le_mul_right g ht5).trans (le_of_eq h2)⟩

theorem cofactor_bounds (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (∀ x ∈ terms n k, p^e ∣ x → 5*p^e ≤ x) ∧
    (∀ y ∈ terms m k, p^e ∣ y → 10*p^e ≤ y) := by
  constructor
  · intro x hx dx
    have dq := dvd_trans dx (term_dvd hx)
    rw [eq] at dq
    obtain ⟨y,hy,dy⟩ := locate hp he dq
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (term_pos hy))
      (Nat.dvd_gcd dy dx)
    exact (Nat.mul_le_mul_left 5 hle).trans (both_costs hA hF hk hd eq hψ hx hy).2
  · intro y hy dy
    have dq := dvd_trans dy (term_dvd hy)
    rw [← eq] at dq
    obtain ⟨x,hx,dx⟩ := locate hp he dq
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (term_pos hy))
      (Nat.dvd_gcd dy dx)
    exact (Nat.mul_le_mul_left 10 hle).trans (fraction_cost hA hF hk hd eq hψ hx hy)

theorem rough_power {m k y : ℕ} (h : y ∈ rough m k) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 18*k < p^e ∧ p^e ∣ y := by
  obtain ⟨hy,hn⟩ := mem_filter.mp h
  by_contra hno
  apply hn
  apply (Nat.factorization_le_iff_dvd (term_pos hy).ne' (nonzero _ _)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases he : 0 < y.factorization p
    · have hd : p^(y.factorization p) ∣ y :=
        (hp.pow_dvd_iff_le_factorization (term_pos hy).ne').mpr le_rfl
      have hlo : p^(y.factorization p) ≤ 18*k := le_of_not_gt fun hq =>
        hno ⟨p,_,hp,he,hq,hd⟩
      apply (hp.pow_dvd_iff_le_factorization (nonzero 0 _)).mp
      apply term_dvd
      exact mem_Ioc.mpr ⟨pow_pos hp.pos _,by simpa using hlo⟩
    · omega
  · rw [Nat.factorization_eq_zero_of_not_prime y hp]
    exact Nat.zero_le _

theorem collision_bounds (P : PrimeInput) (S : smallRadii) (F : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    (hψ : M 0 k < 3^k) :
    89*k+5 ≤ n ∧ 179*k+10 ≤ m ∧ n+17*k+2 ≤ m ∧ 340*k+19 ≤ n+m := by
  have hA := analytic_reduction P S
  obtain ⟨y,hy⟩ := large_power hA F hk hd eq
  obtain ⟨p,e,hp,he,hq,dy⟩ := rough_power hy
  have hym := (mem_filter.mp hy).1
  have dq := dvd_trans dy (term_dvd hym)
  rw [← eq] at dq
  obtain ⟨x,hx,dx⟩ := locate hp he dq
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (term_pos hym))
    (Nat.dvd_gcd dy dx)
  have ha := both_costs hA F hk hd eq hψ hx hym
  have hb := fraction_cost hA F hk hd eq hψ hx hym
  have hs := separation hA F hk hd eq
  have := (bounds hx).2
  have := (bounds hym).2
  omega

end IntervalLCM
#print axioms IntervalLCM.both_costs
#print axioms IntervalLCM.cofactor_bounds
#print axioms IntervalLCM.collision_bounds
