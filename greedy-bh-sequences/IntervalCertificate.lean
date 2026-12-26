module

public import CanonicalDigits
public import OffsetCover

@[expose] public section

set_option linter.unusedSimpArgs false

namespace A369818

private theorem witness_of_budget
    {h a c d m e q Q v u j delta eps zeta sv su sj : ℤ}
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) (hq : q ≤ Q) (hw : 0 ≤ q+delta)
    (hV : sv = delta*m-eps) (hU : su = delta*m+eps*h-zeta)
    (hJ : sj = delta*e+eps+zeta*a)
    (hb : Budget h (Q+delta) (v-sv) (u-su) (j-sj)) :
    ∃ w V U J, SignedBudget h 1 w V U J ∧ q*d+v*c+u*a+j = w*d+V*c+U*a+J := by
  have hval : v-sv = v-delta*m+eps := by rw [hV]; ring
  have hmid : u-su = u-delta*m-eps*h+zeta := by rw [hU]; ring
  have hlast : j-sj = j-delta*e-eps-zeta*a := by rw [hJ]; ring
  unfold Budget at hb
  rw [hval, hmid, hlast] at hb
  exact signed_collision_from_offset hc hd hw (by linarith only [hb.1, hq]) hb.2

set_option maxHeartbeats 1200000 in
theorem interval_0 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let m := 3*n+6
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 8)*d + (1 * n + 2)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 8)*d + ((1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+0 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+0 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 8)-1) := by omega
    have hb := cover_0_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 11)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 6)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 6)) (su := (3 * n + 5)) (sj := (9 * n + 20))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 5)) (su := (9 * n + 18)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 13)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 13)) (su := (0 * n + 0)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 12)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 12)) (su := (6 * n + 12)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 8) := by omega
    have hb := cover_0_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 11)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 6)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_1 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 8)*d + (1 * n + 3)*c + (1 * n + 2)*a + (5 * n + 12)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 2)*a+(5 * n + 12) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 8)*d + ((1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+1 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+1 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (5 * (n+2) + 2) = (5 * n + 12) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 8)-1) := by omega
    have hb := cover_1_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 7)) (su := (3 * n + 5)) (sj := (9 * n + 21))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 6)) (su := (9 * n + 19)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 15)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 15)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 14)) (su := (6 * n + 13)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 14)) (su := (6 * n + 12)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 8) := by omega
    have hb := cover_1_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_2 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 9)*d + (1 * n + 3)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 9)*d + ((1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+2 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+1 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 9)-1) := by omega
    have hb := cover_2_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 7)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (9 * n + 23))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 6)) (su := (9 * n + 21)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 15)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 15)) (su := (0 * n + 0)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 14)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 14)) (su := (6 * n + 14)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 9) := by omega
    have hb := cover_2_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 7)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_3 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 10)*d + (1 * n + 2)*c + (1 * n + 3)*a + (5 * n + 13)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 3)*a+(5 * n + 13) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 10)*d + ((1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+3 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+2 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (5 * (n+2) + 3) = (5 * n + 13) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 10)-1) := by omega
    have hb := cover_3_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 8)) (su := (3 * n + 6)) (sj := (9 * n + 24))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 7)) (su := (9 * n + 22)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 17)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 17)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 16)) (su := (6 * n + 15)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 16)) (su := (6 * n + 14)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 10) := by omega
    have hb := cover_3_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_4 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 11)*d + (1 * n + 2)*c + (1 * n + 3)*a + (1 * n + 4)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 3)*a+(1 * n + 4) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 11)*d + ((1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+4 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+2 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (1 * (n+2) + 2) = (1 * n + 4) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 11)-1) := by omega
    have hb := cover_4_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 8)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (9 * n + 26))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 7)) (su := (9 * n + 24)) (sj := (3 * n + 10))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 17)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 17)) (su := (0 * n + 0)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 16)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 16)) (su := (6 * n + 16)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 11) := by omega
    have hb := cover_4_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 8)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_5 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let m := 3*n+9
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 11)*d + (1 * n + 3)*c + (1 * n + 3)*a + (5 * n + 15)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*a+(5 * n + 15) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 11)*d + ((1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+5 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+3 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (5 * (n+2) + 5) = (5 * n + 15) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 11)-1) := by omega
    have hb := cover_5_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (6 * n + 19))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 9)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 9)) (su := (3 * n + 7)) (sj := (9 * n + 27))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 8)) (su := (9 * n + 25)) (sj := (3 * n + 10))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 19)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 19)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 18)) (su := (6 * n + 17)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 18)) (su := (6 * n + 16)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 11) := by omega
    have hb := cover_5_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (6 * n + 19))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 9)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

end A369818

#print axioms A369818.interval_0
#print axioms A369818.interval_1
#print axioms A369818.interval_2
#print axioms A369818.interval_3
#print axioms A369818.interval_4
#print axioms A369818.interval_5
