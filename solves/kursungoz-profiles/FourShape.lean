import FourCover

/-! p is the coefficient function scaled by twelve. The three input
formulas come from expanding finite geometric products in the paper. -/
namespace Four

lemma before (m j : ℤ) (h : j ≤ m) : back m j = cnt 3 j := by
  unfold back
  rw [empty 2 (j-m-1) (by decide) (by omega),empty 2 (j-m-2) (by decide) (by omega),
      empty 2 (j-m-3) (by decide) (by omega)]
  ring

lemma at_join (m : ℤ) : back m (m+1) = cnt 3 (m+1)-12 := by
  unfold back
  rw [show m+1-m-1 = 0 by ring,show m+1-m-2 = -1 by ring,show m+1-m-3 = -2 by ring,
    show cnt 2 0 = 12 by unfold cnt raw; decide,empty 2 (-1) (by decide) (by decide),
    empty 2 (-2) (by decide) (by decide)]
  ring

theorem reverse_pos (m j : ℤ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (h : 2*j ≤ 3*m+2) (hl : 0 < back m (j-1)) : strict (back m) j := by
  rcases lt_trichotomy j m with he|he|he
  · unfold strict
    rw [before m j (by omega),before m (j-1) (by omega),before m (j+1) (by omega)]
    exact steady_pos j hj
  · subst j
    have hs := steady_pos m hm
    unfold strict at hs ⊢
    rw [before m (m-1) (by omega)] at hl
    rw [before m m le_rfl,before m (m-1) (by omega),at_join]
    nlinarith
  · have ha := later_pos m (j-m) hm (by omega) (by omega)
    rwa [show m+(j-m) = j by ring] at ha

theorem all_centers (m : ℤ) (p : ℤ → ℤ) (hm : 1 ≤ m)
    (positive : ∀ k, 0 ≤ k → k ≤ 3*m+3 → 0 < p k)
    (left : ∀ k, 0 ≤ k → k ≤ m+1 → p k = early m k)
    (mid : ∀ k, m+2 ≤ k → 2*k ≤ 3*m+5 →
      p k - 2*p (k-1) + p (k-2) ≤ 12*((m+1)-(3*m+2)+((k-3)/2+1)+
        ((k-4)/2+1)+((k-5)/2+1)-(k/3-1)))
    (right : ∀ j, 0 ≤ j → 2*j ≤ 3*m+4 → p (3*m+3-j) = back m j)
    (k : ℤ) (hk : 1 ≤ k) (ht : k < 3*m+3) : strict p k := by
  have hprev := positive (k-1) (by omega) (by omega)
  by_cases a : k ≤ m
  · unfold strict
    rw [left k (by omega) (by omega),left (k-1) (by omega) (by omega),
        left (k+1) (by omega) (by omega)]
    exact early_pos m k hk a
  by_cases b : 2*k ≤ 3*m+3
  · have h := mid (k+1) (by omega) (by omega)
    have e := middle (k+1) m hm (by omega)
    rw [show k+1-1 = k by ring,show k+1-2 = k-1 by ring] at h
    exact strict_arc _ _ _ hprev (by linarith only [h,e])
  let j := 3*m+3-k
  have hj : j = 3*m+3-k := rfl
  have u := right j (by omega) (by omega)
  have v := right (j-1) (by omega) (by omega)
  have w := right (j+1) (by omega) (by omega)
  rw [show 3*m+3-j = k by omega] at u
  rw [show 3*m+3-(j-1) = k+1 by omega] at v
  rw [show 3*m+3-(j+1) = k-1 by omega] at w
  have h₀ := positive (k+1) (by omega) (by omega)
  rw [v] at h₀
  unfold strict
  rw [u,v,w,mul_comm]
  exact reverse_pos m j hm (by omega) (by omega) h₀

#print axioms all_centers
end Four
