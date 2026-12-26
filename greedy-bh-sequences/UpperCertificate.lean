module

public import SignedRadix

@[expose] public section

namespace A369818

set_option maxHeartbeats 1500000 in
theorem upper_0 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let m := 3*n+6
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 8)*d + (1 * n + 2)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 8)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 8) + (-1) ∨ w = (4 * n + 8) + (0) ∨ w = (4 * n + 8) + (1) ∨ w = (4 * n + 8) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 8)*a+(4 * n + 10) ∧ (4 * n + 8)*a+(4 * n + 10) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (-1))*d+(4 * n + 8)*c+((4 * n + 8)*a+(4 * n + 10)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 8)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 8)+0)*c+((4 * n + 8)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 8)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 9) ∧ (4 * n + 9) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 8)+1)*c+((-2 * n - 4)*a+(4 * n + 9)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 9) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 9)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (0))*d+(1 * n + 2)*c+((1 * n + 2)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 2)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 10)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 10)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 7)*a+(4 * n + 10) ∧ (4 * n + 7)*a+(4 * n + 10) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (1))*d+(-2 * n - 5)*c+((4 * n + 7)*a+(4 * n + 10)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 7)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 7)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 9) ∧ (4 * n + 9) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 5)*a+(4 * n + 9)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 9) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 9)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 1)*a+(1 * n + 3) ∧ (1 * n + 1)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (2))*d+(-5 * n - 11)*c+((1 * n + 1)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 11)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 11)+0)*c+((1 * n + 1)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 1)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 11)+1)*c+((-5 * n - 11)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_1 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 8)*d + (1 * n + 3)*c + (1 * n + 2)*a + (5 * n + 12)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 8)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 8) + (-1) ∨ w = (4 * n + 8) + (0) ∨ w = (4 * n + 8) + (1) ∨ w = (4 * n + 8) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(2 * n + 5) ∧ (4 * n + 9)*a+(2 * n + 5) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (-1))*d+(4 * n + 10)*c+((4 * n + 9)*a+(2 * n + 5)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 9)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 4) ∧ (2 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 4)*a+(2 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 2)*a+(5 * n + 12) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (0))*d+(1 * n + 3)*c+((1 * n + 2)*a+(5 * n + 12)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 2)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 11) ∧ (5 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 11)*a+(5 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(2 * n + 6) ∧ (4 * n + 9)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (1))*d+(-2 * n - 5)*c+((4 * n + 9)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 9)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 4)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(5 * n + 13) ∧ (1 * n + 2)*a+(5 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (2))*d+(-5 * n - 12)*c+((1 * n + 2)*a+(5 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 12)+0)*c+((1 * n + 2)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 12)+1)*c+((-5 * n - 11)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_2 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 9)*d + (1 * n + 3)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 9)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 9) + (-1) ∨ w = (4 * n + 9) + (0) ∨ w = (4 * n + 9) + (1) ∨ w = (4 * n + 9) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(4 * n + 11) ∧ (4 * n + 9)*a+(4 * n + 11) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (-1))*d+(4 * n + 10)*c+((4 * n + 9)*a+(4 * n + 11)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 11) ∧ (4 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 9)*a+(4 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 5)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (0))*d+(1 * n + 3)*c+((1 * n + 2)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 2)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 12)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 8)*a+(4 * n + 11) ∧ (4 * n + 8)*a+(4 * n + 11) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (1))*d+(-2 * n - 5)*c+((4 * n + 8)*a+(4 * n + 11)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 11) ∧ (4 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 8)*a+(4 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 8)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 6)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 6)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 1)*a+(1 * n + 3) ∧ (1 * n + 1)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (2))*d+(-5 * n - 12)*c+((1 * n + 1)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (2))*d+((-5 * n - 12)+0)*c+((1 * n + 1)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 1)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (2))*d+((-5 * n - 12)+1)*c+((-5 * n - 13)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 13)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_3 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 10)*d + (1 * n + 2)*c + (1 * n + 3)*a + (5 * n + 13)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 10)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 10) + (-1) ∨ w = (4 * n + 10) + (0) ∨ w = (4 * n + 10) + (1) ∨ w = (4 * n + 10) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(2 * n + 5) ∧ (4 * n + 11)*a+(2 * n + 5) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (-1))*d+(4 * n + 10)*c+((4 * n + 11)*a+(2 * n + 5)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 11)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 4) ∧ (2 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 4)*a+(2 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 3)*a+(5 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (0))*d+(1 * n + 2)*c+((1 * n + 3)*a+(5 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 3)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 12)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(2 * n + 6) ∧ (4 * n + 11)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (1))*d+(-2 * n - 7)*c+((4 * n + 11)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 11)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 4)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 14) ∧ (1 * n + 3)*a+(5 * n + 14) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (2))*d+(-5 * n - 15)*c+((1 * n + 3)*a+(5 * n + 14)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 15)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 14) ∧ (5 * n + 14) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (2))*d+((-5 * n - 15)+0)*c+((1 * n + 3)*a+(5 * n + 14)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 14) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 14)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (2))*d+((-5 * n - 15)+1)*c+((-5 * n - 12)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_4 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 11)*d + (1 * n + 2)*c + (1 * n + 3)*a + (1 * n + 4)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 11)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 11) + (-1) ∨ w = (4 * n + 11) + (0) ∨ w = (4 * n + 11) + (1) ∨ w = (4 * n + 11) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(4 * n + 13) ∧ (4 * n + 11)*a+(4 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (-1))*d+(4 * n + 10)*c+((4 * n + 11)*a+(4 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 13) ∧ (4 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 11)*a+(4 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 12) ∧ (4 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 5)*a+(4 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 3)*a+(1 * n + 4) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (0))*d+(1 * n + 2)*c+((1 * n + 3)*a+(1 * n + 4)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 3)*a+(1 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 13)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 13)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 10)*a+(4 * n + 13) ∧ (4 * n + 10)*a+(4 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (1))*d+(-2 * n - 7)*c+((4 * n + 10)*a+(4 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 13) ∧ (4 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 10)*a+(4 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 10)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 12) ∧ (4 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 6)*a+(4 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 6)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 4) ∧ (1 * n + 2)*a+(1 * n + 4) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (2))*d+(-5 * n - 15)*c+((1 * n + 2)*a+(1 * n + 4)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 15)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 15)+0)*c+((1 * n + 2)*a+(1 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 15)+1)*c+((-5 * n - 14)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_5 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let m := 3*n+9
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 11)*d + (1 * n + 3)*c + (1 * n + 3)*a + (5 * n + 15)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 11)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 11) + (-1) ∨ w = (4 * n + 11) + (0) ∨ w = (4 * n + 11) + (1) ∨ w = (4 * n + 11) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 12)*a+(2 * n + 6) ∧ (4 * n + 12)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (-1))*d+(4 * n + 12)*c+((4 * n + 12)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 12)+0)*c+((4 * n + 12)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 12)+1)*c+((-2 * n - 5)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*a+(5 * n + 15) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (0))*d+(1 * n + 3)*c+((1 * n + 3)*a+(5 * n + 15)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 3)*a+(5 * n + 15)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 15) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 15)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 14) ∧ (5 * n + 14) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 14)*a+(5 * n + 14)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 14) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 14)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 12)*a+(2 * n + 7) ∧ (4 * n + 12)*a+(2 * n + 7) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (1))*d+(-2 * n - 7)*c+((4 * n + 12)*a+(2 * n + 7)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 7) ∧ (2 * n + 7) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 12)*a+(2 * n + 7)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 7) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 7)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 5)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 16) ∧ (1 * n + 3)*a+(5 * n + 16) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (2))*d+(-5 * n - 16)*c+((1 * n + 3)*a+(5 * n + 16)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 16)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 16) ∧ (5 * n + 16) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 16)+0)*c+((1 * n + 3)*a+(5 * n + 16)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 16) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 16)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 16)+1)*c+((-5 * n - 14)*a+(5 * n + 15)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 15) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 15)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

end A369818

#print axioms A369818.upper_0
#print axioms A369818.upper_1
#print axioms A369818.upper_2
#print axioms A369818.upper_3
#print axioms A369818.upper_4
#print axioms A369818.upper_5
