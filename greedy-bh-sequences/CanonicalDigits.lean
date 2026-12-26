module

public import SignedRadix

@[expose] public section

namespace A369818

/-- Comparison in a positive radix, with Euclidean remainders on both sides. -/
theorem radix_lt_iff {a p q r s : ℤ} (ha : 0 < a)
    (hr : 0 ≤ r ∧ r < a) (hs : 0 ≤ s ∧ s < a) :
    p*a+r < q*a+s ↔ p < q ∨ p = q ∧ r < s := by
  have step {i k e f : ℤ} (hik : i < k) (he : e < a) (hf : 0 ≤ f) :
      i*a+e < k*a+f := by
    have h := mul_le_mul_of_nonneg_right (show i+1 ≤ k by omega) ha.le
    rw [add_mul, one_mul] at h
    omega
  rcases lt_trichotomy p q with hp | rfl | hq
  · simp [hp, step hp hr.2 hs.1]
  · simp
  · have hn := not_lt_of_ge (step hq hs.2 hr.1).le
    simp [hn, not_lt_of_ge hq.le, ne_of_gt hq]

/-- Canonical three-place tail for the radices c and a. -/
structure CanonicalTail (h a c d m e v u j : ℤ) : Prop where
  v_bounds : 0 ≤ v ∧ v ≤ m
  u_bounds : 0 ≤ u ∧ u ≤ h
  j_bounds : 0 ≤ j ∧ j ≤ h
  last_zero : u = h → j = 0
  final_row : v = m → u*a+j < m*a+e
  middle_bound : 0 ≤ u*a+j ∧ u*a+j < c
  tail_bound : 0 ≤ v*c+u*a+j ∧ v*c+u*a+j < d

theorem canonical_digits {x h a c d m e : ℤ}
    (hh : 0 ≤ h) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+m*a+e) (hlast : m*a+e < c) (hd0 : 0 < d) (hx : d ≤ x) :
    ∃ q v u j, 1 ≤ q ∧ x = q*d+v*c+u*a+j ∧ CanonicalTail h a c d m e v u j := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by rw [hc]; positivity
  let q := x / d
  let r := x % d
  let v := r / c
  let t := r % c
  let u := t / a
  let j := t % a
  have hr : 0 ≤ r ∧ r < d := ⟨Int.emod_nonneg _ hd0.ne', Int.emod_lt_of_pos _ hd0⟩
  have ht : 0 ≤ t ∧ t < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hj : 0 ≤ j ∧ j < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hq : 1 ≤ q := Int.le_ediv_of_mul_le hd0 (by simpa using hx)
  have hxr : q*d+r = x := Int.ediv_mul_add_emod _ _
  have hrt : v*c+t = r := Int.ediv_mul_add_emod _ _
  have htj : u*a+j = t := Int.ediv_mul_add_emod _ _
  have hv0 : 0 ≤ v := Int.le_ediv_of_mul_le hc0 (by simp only [zero_mul]; exact hr.1)
  have hu0 : 0 ≤ u := Int.le_ediv_of_mul_le ha0 (by simp only [zero_mul]; exact ht.1)
  have hvm : v ≤ m := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right (show m+1 ≤ v by omega) hc0.le
    rw [add_mul, one_mul] at hp
    omega
  have huh : u ≤ h := by
    by_contra! hlarge
    have hp := mul_le_mul_of_nonneg_right (show h+1 ≤ u by omega) ha0.le
    rw [add_mul, one_mul] at hp
    omega
  refine ⟨q, v, u, j, hq, by omega, ⟨⟨hv0, hvm⟩, ⟨hu0, huh⟩, ⟨hj.1, by omega⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    rw [heq] at htj
    omega
  · intro heq
    rw [heq] at hrt
    omega
  · simpa only [htj] using ht
  · rw [add_assoc, htj, hrt]
    exact hr

theorem canonical_tail_lt {a c v u j V U J : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hj : 0 ≤ j ∧ j < a) (hJ : 0 ≤ J ∧ J < a)
    (hr : 0 ≤ u*a+j ∧ u*a+j < c) (hR : 0 ≤ U*a+J ∧ U*a+J < c) :
    v*c+u*a+j < V*c+U*a+J ↔ v < V ∨ v = V ∧ (u < U ∨ u = U ∧ j < J) := by
  rw [add_assoc, add_assoc, radix_lt_iff hc hr hR, radix_lt_iff ha hj hJ]

/-- An admissible signed representation certifies a one-copy collision. -/
theorem signed_collision_from_offset {h a c d m e q v u j delta eps zeta : ℤ}
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) (hw : 0 ≤ q+delta)
    (hp : (q+delta)+max (v-delta*m+eps) 0+max (u-delta*m-eps*h+zeta) 0+
      max (j-delta*e-eps-zeta*a) 0 ≤ h)
    (hn : max (-(v-delta*m+eps)) 0+max (-(u-delta*m-eps*h+zeta)) 0+
      max (-(j-delta*e-eps-zeta*a)) 0 < h) :
    ∃ w V U J, SignedBudget h 1 w V U J ∧
      q*d+v*c+u*a+j = w*d+V*c+U*a+J := by
  refine ⟨_, _, _, _, ?_, (signed_radix_identity q v u j delta eps zeta h a c d m e hc hd).symm⟩
  simp only [SignedBudget, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), add_zero]
  exact ⟨hp, by omega⟩

end A369818

#print axioms A369818.canonical_digits
#print axioms A369818.signed_collision_from_offset
