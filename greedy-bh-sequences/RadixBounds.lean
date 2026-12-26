module

public import UpperCandidate

@[expose] public section

namespace A369819

private theorem join_nonneg {a k r : ℤ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hr : 0 ≤ r) :
    0 ≤ k*a+r := add_nonneg (mul_nonneg hk ha) hr

private theorem join_lt {a k r b : ℤ} (ha : 0 ≤ a) (hk : k+1 ≤ b) (hr : r < a) :
    k*a+r < b*a := by
  have hx := mul_le_mul_of_nonneg_right hk ha
  rw [add_mul,one_mul] at hx
  omega

/- The close approximations imply each Euclidean remainder bound with considerable room.
   This proof treats all six quartic rows uniformly. -/
theorem radices_only_of_close (odd : Bool) {h a c d G m e Q V U J : ℤ}
    (hh : 30 ≤ h) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+m*a+e) (hG : G = Q*d+V*c+U*a+J)
    (hp : PrefixClose odd h m e Q V U J) :
    Radices h a c d G m e Q V U J := by
  have hm := hp.fourth
  obtain ⟨hQ₁,hQ₂⟩ := abs_le.mp hp.fifth
  obtain ⟨hV₁,hV₂⟩ := abs_le.mp hp.fifth_third
  obtain ⟨hU₁,hU₂⟩ := abs_le.mp hp.fifth_second
  have hE : -a < e ∧ e < a := by
    obtain ⟨he₁,he₂⟩ := abs_le.mp hp.fourth_units
    cases odd <;> simp at he₁ he₂ <;> omega
  have hJ : 0 ≤ J ∧ J < a := by
    obtain ⟨hJ₁,hJ₂⟩ := abs_le.mp hp.fifth_units
    cases odd <;> simp at hJ₁ hJ₂ <;> omega
  have ha0 : 0 ≤ a := by omega
  have hac : a ≤ c := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) ha0
    rw [one_mul] at hm
    omega
  have hc0 : 0 ≤ c := by omega
  have dTail : 0 < m*a+e ∧ m*a+e < c := by
    have hl := mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) ha0
    have hu := join_lt (k := m) (b := h) ha0 (by omega) hE.2
    omega
  have hcd : c ≤ d := by
    have hx := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hc0
    rw [one_mul] at hx
    omega
  have hd0 : 0 ≤ d := by omega
  have gMid : 0 ≤ U*a+J ∧ U*a+J < c := by
    refine ⟨join_nonneg ha0 (by omega) hJ.1, ?_⟩
    have hx := join_lt (k := U) (b := h) ha0 (by omega) hJ.2
    omega
  have gTail : 0 ≤ V*c+U*a+J ∧ V*c+U*a+J < d := by
    have hl := join_nonneg (k := V) hc0 (by omega) gMid.1
    have hu := join_lt (k := V) (b := m) hc0 (by omega) gMid.2
    omega
  have hdG : d ≤ G := by
    have hx := mul_le_mul_of_nonneg_right (show 1 ≤ Q by omega) hd0
    rw [one_mul] at hx
    omega
  have hcs : h*c < 2*d := by
    have hx := mul_le_mul_of_nonneg_right (show h ≤ 2*m by omega) hc0
    rw [mul_assoc] at hx
    omega
  have hds : h*d < 2*G := by
    have hx := mul_le_mul_of_nonneg_right (show h+1 ≤ 2*Q by omega) hd0
    rw [add_mul,one_mul,mul_assoc] at hx
    omega
  exact ⟨ha,hc,hd,hG,⟨by omega,hac,hcd,hdG⟩,⟨dTail.1.le,dTail.2⟩,
    gTail,gMid,hJ,hE,hcs,hds⟩

/-- Rectangular digit bounds imply all the weighted remainders. -/
theorem digits_of_rect {h a c d G m e Q V U J q v u j : ℤ}
    (hr : Radices h a c d G m e Q V U J)
    (hq : 0 ≤ q ∧ q+1 ≤ Q) (hv : 0 ≤ v ∧ v+1 ≤ m)
    (hu : 0 ≤ u ∧ u+1 ≤ h) (hj : 0 ≤ j ∧ j < a) : Digits a c d G q v u j := by
  have ho := hr.ordered
  have ha0 : 0 ≤ a := by omega
  have hc0 : 0 ≤ c := by omega
  have hd0 : 0 ≤ d := by omega
  have hc := hr.c_eq
  have hd := hr.d_eq
  have hG := hr.g_eq
  have hdt := hr.d_tail
  have hgt := hr.g_tail
  have hm : 0 ≤ u*a+j ∧ u*a+j < c := by
    have hx := join_lt ha0 hu.2 hj.2
    exact ⟨join_nonneg ha0 hu.1 hj.1,by omega⟩
  have hl : 0 ≤ v*c+u*a+j ∧ v*c+u*a+j < d := by
    have hx := join_nonneg hc0 hv.1 hm.1
    have hy := join_lt hc0 hv.2 hm.2
    exact ⟨by omega,by omega⟩
  have hf : 0 ≤ q*d+v*c+u*a+j ∧ q*d+v*c+u*a+j < G := by
    have hx := join_nonneg hd0 hq.1 hl.1
    have hy := join_lt hd0 hq.2 hl.2
    exact ⟨by omega,by omega⟩
  exact ⟨hj,hm,hl,hf⟩

theorem radices_of_close (odd : Bool) {h a c d G m e Q V U J : ℤ}
    (hh : 20000 ≤ h) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+m*a+e) (hG : G = Q*d+V*c+U*a+J)
    (hp : PrefixClose odd h m e Q V U J) :
    Radices h a c d G m e Q V U J ∧
      Digits a c d G (candidateQ h) (candidateV h) (candidateU h) (candidateJ odd h) := by
  have hr := radices_only_of_close odd (by omega) ha hc hd hG hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hp.fifth
  have hm := hp.fourth
  refine ⟨hr, digits_of_rect hr ?_ ?_ ?_ ?_⟩
  · unfold candidateQ
    omega
  · unfold candidateV
    omega
  · unfold candidateU
    omega
  · cases odd <;> simp [candidateJ] <;> omega

end A369819

#print axioms A369819.radices_of_close
