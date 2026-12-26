module

public import CanonicalDigits

@[expose] public section

namespace A369818

section

variable {m odd h a c d : ℤ}

private theorem fourth_radices (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1) :
    1 ≤ a ∧ a ≤ c ∧
      (0 ≤ m+1-odd ∧ m+1-odd < a) ∧
      (0 < (m-odd)*a+(m+1-odd) ∧ (m-odd)*a+(m+1-odd) < c) := by
  have ha1 : 1 ≤ a := by omega
  have hc1 : a ≤ c := by
    have hp := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) (show 0 ≤ a by omega)
    rw [one_mul] at hp
    omega
  have hj : 0 ≤ m+1-odd ∧ m+1-odd < a := by omega
  refine ⟨ha1, hc1, hj, ?_, ?_⟩
  · have h := mul_nonneg (show 0 ≤ m-odd by omega) (show 0 ≤ a by omega)
    omega
  · rw [hc]
    apply (radix_lt_iff (by omega : 0 < a) hj (by omega : 0 ≤ (1 : ℤ) ∧ 1 < a)).mpr
    omega

theorem fourth_no_signed_collision (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+(m-odd)*a+(m+1-odd))
    {s v u j : ℤ} (hs : 1 ≤ s) (hb : SignedBudget h s 0 v u j)
    (heq : s*d = v*c+u*a+j) : False := by
  obtain ⟨ha1, hc1, hjcan, hr0, hr⟩ := fourth_radices hm ho hh ha hc
  have hc0 : 0 ≤ c := by omega
  have hmc := mul_nonneg (show 0 ≤ m by omega) hc0
  have hd0 : 0 ≤ d := by omega
  have hp := mul_le_mul_of_nonneg_right (show h ≤ 2*m by omega) hc0
  rw [mul_assoc] at hp
  have hshort : h*c < 2*d := by omega
  have htail := signed_tail_bound (d := c) hb ha1 hc1 le_rfl
  simp only [zero_mul, zero_add] at htail
  have hs1 : s = 1 := by
    by_contra! hne
    have hst := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hd0
    omega
  subst s
  simp only [one_mul] at heq
  unfold SignedBudget at hb
  simp only [max_self, neg_zero, zero_add, add_zero] at hb
  have hvp := le_max_right v 0
  have hvm := le_max_right (-v) 0
  have hup := le_max_right u 0
  have hum := le_max_right (-u) 0
  have hjp := le_max_right j 0
  have hjm := le_max_right (-j) 0
  have hjs : -h ≤ j ∧ j ≤ h := by omega
  have hv := signed_second_coefficient (h := h) (v₀ := m) (v := v) (u := u) (j := j)
    ha1 hc hc1 ⟨hr0.le, hr⟩ (by omega) (by omega) (by linear_combination heq - hd)
  rcases hv with hv | hv
  · rw [hv] at heq hb
    have hu := signed_third_coefficient (h := h) (u₀ := m-odd) (u := u) (j := j) ha
      (by omega) hjcan hjs (by linear_combination heq - hd)
    rcases hu with hu | hu
    · have hj : j = m+1-odd := by rw [hu] at heq; linear_combination hd - heq
      rw [hu, hj] at hb
      omega
    · have hj : j = m+1-odd-a := by rw [hu] at heq; linear_combination hd - heq
      rw [hu, hj] at hb
      omega
  · rw [hv] at heq hb
    have hjcan' : 0 ≤ m-odd ∧ m-odd < a := by omega
    have hu := signed_third_coefficient (h := h) (u₀ := m-odd-h) (u := u) (j := j) ha
      (by omega) hjcan' hjs (by linear_combination heq - hd + hc)
    rcases hu with hu | hu
    · have hj : j = m-odd := by rw [hu] at heq; linear_combination hd - heq - hc
      rw [hu, hj] at hb
      omega
    · have hj : j = m-odd-a := by rw [hu] at heq; linear_combination hd - heq - hc
      rw [hu, hj] at hb
      omega

theorem fourth_has_signed_collision (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+(m-odd)*a+(m+1-odd))
    {x : ℤ} (hlo : c < x) (hhi : x < d) :
    ∃ V U J, SignedBudget h 1 0 V U J ∧ x = V*c+U*a+J := by
  obtain ⟨ha1, hc1, hjcan, hr0, hr⟩ := fourth_radices hm ho hh ha hc
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  let v := x / c
  let t := x % c
  let u := t / a
  let j := t % a
  have ht : 0 ≤ t ∧ t < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hj : 0 ≤ j ∧ j < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hxr : v*c+t = x := Int.ediv_mul_add_emod _ _
  have htj : u*a+j = t := Int.ediv_mul_add_emod _ _
  have hv : 1 ≤ v := Int.le_ediv_of_mul_le hc0 (by simpa using hlo.le)
  have hu : 0 ≤ u := Int.le_ediv_of_mul_le ha0 (by simp only [zero_mul]; exact ht.1)
  have hcmp := (radix_lt_iff (p := v) (q := m) hc0 ht ⟨hr0.le, hr⟩).mp (by omega)
  have hu' : u ≤ h := by
    have hcmp' := (radix_lt_iff (p := u) (q := h) ha0 hj
      (by omega : 0 ≤ (1 : ℤ) ∧ 1 < a)).mp (by omega)
    omega
  have hlast : v = m → u < m-odd ∨ u = m-odd ∧ j < m+1-odd := by
    intro heq
    apply (radix_lt_iff ha0 hj hjcan).mp
    omega
  have hvm : v ≤ m := by omega
  have hcase :
      SignedBudget h 1 0 v u j ∨
      SignedBudget h 1 0 v (u+1) (j-a) ∨
      SignedBudget h 1 0 (v+1) (u-h) (j-1) ∨
      SignedBudget h 1 0 (v+1) (u-h+1) (j-1-a) := by
    clear_value v u j
    clear hxr htj hhi hlo hcmp ht t x
    unfold SignedBudget
    have hv₀ : 0 ≤ v := by omega
    have hv₁ : 0 ≤ v+1 := by omega
    have hu₀ : 0 ≤ u+1 := by omega
    have hj₁ : j-a ≤ 0 := by omega
    have hj₂ : j-1-a ≤ 0 := by omega
    have hu₁ : u-h ≤ 0 := by omega
    simp only [max_self, neg_zero, zero_add, add_zero, max_eq_left hv₀, max_eq_left hv₁,
      max_eq_left hu, max_eq_left hu₀, max_eq_left hj.1, max_eq_right (neg_nonpos.mpr hv₀),
      max_eq_right (neg_nonpos.mpr hv₁), max_eq_right (neg_nonpos.mpr hu),
      max_eq_right (neg_nonpos.mpr hu₀), max_eq_right (neg_nonpos.mpr hj.1),
      max_eq_right hj₁, max_eq_right hj₂, max_eq_right hu₁, max_eq_left (neg_nonneg.mpr hj₁),
      max_eq_left (neg_nonneg.mpr hj₂), max_eq_left (neg_nonneg.mpr hu₁)]
    omega
  rcases hcase with hb | hb | hb | hb
  · exact ⟨v, u, j, hb, by omega⟩
  · exact ⟨v, u+1, j-a, hb, by linear_combination -hxr-htj⟩
  · exact ⟨v+1, u-h, j-1, hb, by linear_combination -hxr-htj-hc⟩
  · exact ⟨v+1, u-h+1, j-1-a, hb, by linear_combination -hxr-htj-hc⟩

end

end A369818

#print axioms A369818.fourth_no_signed_collision
#print axioms A369818.fourth_has_signed_collision
