module

public import Mathlib.Tactic

@[expose] public section

namespace A369818

/-- The weighted sum with room for s copies of a newly proposed term on the negative side. -/
def SignedBudget (h s w v u j : ℤ) : Prop :=
  max w 0 + max v 0 + max u 0 + max j 0 ≤ h ∧
  s + max (-w) 0 + max (-v) 0 + max (-u) 0 + max (-j) 0 ≤ h

private theorem weighted_three_le (v u j a c h : ℤ) (ha : 1 ≤ a) (hc : a ≤ c)
    (hbudget : max v 0 + max u 0 + max j 0 ≤ h) :
    v*c + u*a + j ≤ h*c := by
  have hc₀ : 0 ≤ c := by omega
  have hv := mul_le_mul_of_nonneg_right (le_max_left v 0) hc₀
  have hupos := le_max_right u 0
  have hu := (mul_le_mul_of_nonneg_right (le_max_left u 0) (by omega : 0 ≤ a)).trans
    (mul_le_mul_of_nonneg_left hc hupos)
  have hj : j ≤ max j 0 * c := by
    calc
      j ≤ max j 0 := le_max_left _ _
      _ = max j 0 * 1 := by simp
      _ ≤ max j 0 * c := mul_le_mul_of_nonneg_left (by omega) (le_max_right j 0)
  calc
    v*c + u*a + j ≤ (max v 0 + max u 0 + max j 0)*c := by
      rw [add_mul, add_mul]
      omega
    _ ≤ h*c := mul_le_mul_of_nonneg_right hbudget hc₀

theorem tail_bounds (v u j a c h : ℤ) (ha : 1 ≤ a) (hc : a ≤ c)
    (hp : max v 0 + max u 0 + max j 0 ≤ h)
    (hn : max (-v) 0 + max (-u) 0 + max (-j) 0 ≤ h) :
    -(h*c) ≤ v*c + u*a + j ∧ v*c + u*a + j ≤ h*c := by
  have hn' := weighted_three_le (-v) (-u) (-j) a c h ha hc hn
  simp only [neg_mul] at hn'
  exact ⟨by omega, weighted_three_le v u j a c h ha hc hp⟩

theorem signed_high_coefficient {x w d r t b : ℤ} (hd : 0 < d)
    (hrem : 0 ≤ r ∧ r < d) (htail : -(b*d) < t ∧ t < b*d)
    (heq : x*d + r = w*d + t) :
    x + 1 - b ≤ w ∧ w ≤ x + b := by
  constructor
  · by_contra! hw
    have hc : w + b ≤ x := by omega
    have hh := mul_le_mul_of_nonneg_right hc hd.le
    rw [add_mul] at hh
    omega
  · by_contra! hw
    have hc : x + b + 1 ≤ w := by omega
    have hh := mul_le_mul_of_nonneg_right hc hd.le
    rw [add_mul, add_mul, one_mul] at hh
    omega

theorem signed_second_coefficient {h v₀ v u j c r a : ℤ}
    (ha : 1 ≤ a) (hc : c = h*a + 1) (ha_le : a ≤ c)
    (hr : 0 ≤ r ∧ r < c)
    (hp : max u 0 + max j 0 ≤ h) (hn : max (-u) 0 + max (-j) 0 ≤ h)
    (heq : v₀*c + r = v*c + (u*a+j)) :
    v = v₀ ∨ v = v₀ + 1 := by
  have hb := tail_bounds u j 0 1 a h (by omega) (by omega)
    (by simpa using hp) (by simpa using hn)
  simp only [mul_one, add_zero] at hb
  have hh := signed_high_coefficient (d := c) (b := 1) (by omega) hr
    (by simp; omega) heq
  omega

theorem signed_third_coefficient {h u₀ u j a r : ℤ}
    (ha : a = h + 1) (hh : 0 ≤ h) (hr : 0 ≤ r ∧ r < a)
    (hj : -h ≤ j ∧ j ≤ h) (heq : u₀*a + r = u*a + j) :
    u = u₀ ∨ u = u₀ + 1 := by
  have hu := signed_high_coefficient (d := a) (b := 1) (by omega) hr
    (by simp; omega) heq
  omega

theorem signed_tail_bound {h s w v u j a c d : ℤ}
    (hbudget : SignedBudget h s w v u j) (ha : 1 ≤ a) (hc : a ≤ c) (hcd : c ≤ d) :
    w*d + v*c + u*a + j ≤ h*d := by
  have hb := weighted_three_le v u j a c (h-max w 0) ha hc (by unfold SignedBudget at hbudget; omega)
  have hdc := mul_le_mul_of_nonneg_left hcd (show 0 ≤ h-max w 0 by
    unfold SignedBudget at hbudget
    have hv := le_max_right v 0
    have hu := le_max_right u 0
    have hj := le_max_right j 0
    omega)
  have hw := mul_le_mul_of_nonneg_right (le_max_left w 0) (show 0 ≤ d by omega)
  simp only [sub_mul] at hdc hb
  omega

theorem signed_radix_identity (w v u j delta eps zeta h a c d m e : ℤ)
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) :
    (w+delta)*d + (v-delta*m+eps)*c + (u-delta*m-eps*h+zeta)*a
        + (j-delta*e-eps-zeta*a) =
      w*d + v*c + u*a + j := by
  rw [hd, hc]
  ring

end A369818

#print axioms A369818.signed_high_coefficient
#print axioms A369818.signed_radix_identity
