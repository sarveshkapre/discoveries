module

public import SignedRadix
public import UpperBudget

@[expose] public section

namespace A369819

open A369818

private theorem open_multiple_bound {x b t : ℤ} (ht : 0 < t)
    (hl : -(b*t) < x*t) (hu : x*t < b*t) : -b < x ∧ x < b := by
  rw [← neg_mul] at hl
  exact ⟨lt_of_mul_lt_mul_right hl ht.le, lt_of_mul_lt_mul_right hu ht.le⟩

private theorem small_remainder_product {r t k : ℤ}
    (hr : 0 ≤ r ∧ r < t) (hk : -1 ≤ k ∧ k ≤ 2) :
    -(2*t) < -(k*r) ∧ -(k*r) < t := by
  have hl := mul_le_mul_of_nonneg_right hk.1 hr.1
  have hu := mul_le_mul_of_nonneg_right hk.2 hr.1
  simp only [neg_mul, one_mul] at hl
  omega

private theorem remainder_product_three {r t k : ℤ}
    (hr : 0 ≤ r ∧ r < t) (hk : -3 ≤ k ∧ k ≤ 3) :
    -(3*t) < -(k*r) ∧ -(k*r) < 3*t := by
  have hl := mul_le_mul_of_nonneg_right hk.1 hr.1
  have hu := mul_le_mul_of_nonneg_right hk.2 hr.1
  simp only [neg_mul] at hl
  omega

private theorem signed_remainder_product_three {r t k : ℤ}
    (hr : -t < r ∧ r < t) (hk : -3 ≤ k ∧ k ≤ 3) :
    -(3*t) < -(k*r) ∧ -(k*r) < 3*t := by
  rcases le_or_gt 0 r with h | h
  · exact remainder_product_three ⟨h,hr.2⟩ hk
  · have hb := remainder_product_three (r := -r) (t := t) ⟨by omega,by omega⟩ hk
    simp only [mul_neg, neg_neg] at hb
    omega

structure Radices (h a c d g m e Q V U J : ℤ) : Prop where
  a_eq : a = h+1
  c_eq : c = h*a+1
  d_eq : d = m*c+m*a+e
  g_eq : g = Q*d+V*c+U*a+J
  ordered : 5 ≤ a ∧ a ≤ c ∧ c ≤ d ∧ d ≤ g
  d_tail : 0 ≤ m*a+e ∧ m*a+e < c
  g_tail : 0 ≤ V*c+U*a+J ∧ V*c+U*a+J < d
  g_middle : 0 ≤ U*a+J ∧ U*a+J < c
  g_units : 0 ≤ J ∧ J < a
  e_bound : -a < e ∧ e < a
  c_size : h*c < 2*d
  d_size : h*d < 2*g

structure Digits (a c d g q v u j : ℤ) : Prop where
  units : 0 ≤ j ∧ j < a
  middle : 0 ≤ u*a+j ∧ u*a+j < c
  lower : 0 ≤ v*c+u*a+j ∧ v*c+u*a+j < d
  tail : 0 ≤ q*d+v*c+u*a+j ∧ q*d+v*c+u*a+j < g

/-- A one-copy signed representation is among finitely many carry vectors. -/
theorem signed_five_carries {h a c d g m e Q V U J p q v u j P N K L M : ℤ}
    (hr : Radices h a c d g m e Q V U J) (ht : Digits a c d g q v u j)
    (hp : max P 0 + mass N K L M ≤ h)
    (hn : max (-P) 0 + mass (-N) (-K) (-L) (-M) < h)
    (heq : p*g+q*d+v*c+u*a+j = P*g+N*d+K*c+L*a+M) :
    ∃ d0 d1 d2 d3 : ℤ,
      (-1 ≤ d0 ∧ d0 ≤ 2) ∧ (-3 ≤ d1 ∧ d1 ≤ 3) ∧
      (-5 ≤ d2 ∧ d2 ≤ 5) ∧ (-7 ≤ d3 ∧ d3 ≤ 7) ∧
      P = p+d0 ∧ N = q-d0*Q+d1 ∧ K = v-d0*V-d1*m+d2 ∧
      L = u-d0*U-d1*m-d2*h+d3 ∧ M = j-d0*J-d1*e-d2-d3*a := by
  have ho := hr.ordered
  simp only [mass] at hp hn
  have POS : SignedBudget h 0 N K L M := by
    unfold SignedBudget
    have hP := le_max_right P 0
    have hN := le_max_right (-P) 0
    omega
  have NEG : SignedBudget h 0 (-N) (-K) (-L) (-M) := by
    unfold SignedBudget at POS ⊢
    simp only [neg_neg] at *
    omega
  have htail := signed_tail_bound POS (by omega : 1 ≤ a) (by omega : a ≤ c) (by omega : c ≤ d)
  have htail' := signed_tail_bound NEG (by omega : 1 ≤ a) (by omega : a ≤ c) (by omega : c ≤ d)
  simp only [neg_mul] at htail'
  have D0 := signed_high_coefficient (x := p) (w := P) (b := 2) (t := N*d+K*c+L*a+M)
    (by omega : 0 < g) ht.tail (by have := hr.d_size; omega) (by omega)
  let d0 := P-p
  let d1 := N-(q-d0*Q)
  let d2 := K-(v-d0*V-d1*m)
  let d3 := L-(u-d0*U-d1*m-d2*h)
  have h0 : -1 ≤ d0 ∧ d0 ≤ 2 := by dsimp [d0]; omega
  have eq0 : P = p+d0 := by dsimp [d0]; omega
  have eq1 : N = q-d0*Q+d1 := by dsimp [d1]; omega
  have eq2 : K = v-d0*V-d1*m+d2 := by dsimp [d2]; omega
  have eq3 : L = u-d0*U-d1*m-d2*h+d3 := by dsimp [d3]; omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have ha0 : 0 < a := by omega
  have htail3 := tail_bounds K L M a c h (by omega) (by omega)
    (by have := le_max_right N 0; have := le_max_right P 0; omega)
    (by have := le_max_right (-N) 0; have := le_max_right (-P) 0; omega)
  have htail2 : -(h*a) ≤ L*a+M ∧ L*a+M ≤ h*a := by
    have hh := tail_bounds L M 0 1 a h (by decide) (by omega)
      (by have := le_max_right N 0; have := le_max_right P 0; have := le_max_right K 0; simp; omega)
      (by have := le_max_right (-N) 0; have := le_max_right (-P) 0; have := le_max_right (-K) 0; simp; omega)
    simpa only [mul_one, neg_zero, max_self, add_zero] using hh
  have hA : -a < M ∧ M < a := by
    have hM := le_max_left M 0
    have hM' := le_max_left (-M) 0
    have hN := le_max_right N 0
    have hN' := le_max_right (-N) 0
    have hK := le_max_right K 0
    have hK' := le_max_right (-K) 0
    have hL := le_max_right L 0
    have hL' := le_max_right (-L) 0
    have hP := le_max_right P 0
    have hP' := le_max_right (-P) 0
    have := hr.a_eq
    omega
  have he1 : d1*d = (v*c+u*a+j)-d0*(V*c+U*a+J)-(K*c+L*a+M) := by
    rw [eq0, eq1, hr.g_eq] at heq
    ring_nf at heq ⊢
    linarith only [heq]
  have h1 : -3 ≤ d1 ∧ d1 ≤ 3 := by
    have hb := small_remainder_product hr.g_tail h0
    have hv := ht.lower
    have hs := hr.c_size
    have h := open_multiple_bound (b := 4) hd0 (by omega : -(4*d) < d1*d) (by omega)
    omega
  have he2 : d2*c = (u*a+j)-d0*(U*a+J)-d1*(m*a+e)-(L*a+M) := by
    rw [eq2, hr.d_eq] at he1
    ring_nf at he1 ⊢
    linarith only [he1]
  have h2 : -5 ≤ d2 ∧ d2 ≤ 5 := by
    have hb := small_remainder_product hr.g_middle h0
    have hbb := remainder_product_three hr.d_tail h1
    have hv := ht.middle
    have hs := hr.c_eq
    have h := open_multiple_bound (b := 6) hc0 (by omega : -(6*c) < d2*c) (by omega)
    omega
  have he3 : d3*a = j-d0*J-d1*e-d2-M := by
    rw [eq3, hr.c_eq] at he2
    ring_nf at he2 ⊢
    linarith only [he2]
  have h3 : -7 ≤ d3 ∧ d3 ≤ 7 := by
    have hb := small_remainder_product hr.g_units h0
    have hbb := signed_remainder_product_three hr.e_bound h1
    have hv := ht.units
    have h := open_multiple_bound (b := 8) ha0 (by omega : -(8*a) < d3*a) (by omega)
    omega
  exact ⟨d0,d1,d2,d3,h0,h1,h2,h3,eq0,eq1,eq2,eq3,by linarith only [he3]⟩

end A369819

#print axioms A369819.signed_five_carries
