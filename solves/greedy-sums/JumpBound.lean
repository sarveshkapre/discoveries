import JumpWindow

/-! The initial window is the largest. Group a later window in two equal parts
and compare each pair of terms with the corresponding pair in that first window. -/
namespace Jump
variable {d n j : ℕ}

theorem gap_many (d j t : ℕ) : cut d (j+t) ≤ cut d j + 3*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    have := gap d (j+t)
    omega

theorem third_growth (hn : d < n) (t : ℕ) : H d n + t/3 ≤ H d (n+t) := by
  have hx : cut d (H d n) < n := by
    rcases Nat.eq_zero_or_pos (H d n) with h | h
    · rw [h]
      simp [cut, h_initial (show d ≤ d+1 by omega), hn]
    · exact (inverse h d n).mp le_rfl
  by_cases h : 0 < H d n + t/3
  · rw [inverse h]
    have := gap_many d (H d n) (t/3)
    omega
  · omega

theorem early_lower (hj : j ≤ d) : j/2 ≤ H d (d+j) := by
  by_cases h : 0 < j/2
  · rw [inverse h]
    unfold cut
    rw [h_initial (show j/2 ≤ d+1 by omega), Nat.add_comm (j/2) d]
    have := h_shift d (j/2)
    omega
  · omega

theorem early_upper (ht : n < d) : H d (d+n+1) ≤ 2*(n/3)+1 := by
  let j := H d (d+n+1)
  have hj : j ≤ n := by
    have := h_shift d (n+1)
    rw [← Nat.add_assoc] at this
    exact this
  change j ≤ _
  by_cases h : 0 < j
  · have he := early_lower (show j ≤ d by omega)
    have hb := (inverse h d (d+n+1)).mp (show j ≤ H d (d+n+1) from le_rfl)
    unfold cut at hb
    rw [Nat.add_comm j d] at hb
    omega
  · omega

/-- The two initial segments of length t in the two halves of a window. -/
def paired (d n t : ℕ) : ℤ :=
  mass d (n+t) - mass d n + (mass d (n+d+t) - mass d (n+d))

theorem paired_step (d n t : ℕ) :
    paired d n (t+1) = paired d n t + H d (n+1+t) + H d (n+1+d+t) := by
  unfold paired
  rw [← Nat.add_assoc n t, ← Nat.add_assoc (n+d) t, mass_succ d (n+t),
    mass_succ d (n+d+t), show n+1+t = n+t+1 by omega,
    show n+1+d+t = n+d+t+1 by omega]
  ring

theorem paired_full (d n : ℕ) : window d n = paired d n d - (d : ℤ)*n := by
  unfold window paired
  rw [show n+d+d = n+2*d by omega]
  ring

/-- If the two leading entries were too large, the whole window would be too large.
The first pair gives strictness. Subsequent pairs can only increase the difference. -/
theorem larger_window (hd : 0 < d) (hn : d ≤ n)
    (hh : n+1 ≤ H d (n+1) + H d (n+1+d)) : window d 0 < window d n := by
  have aux : ∀ t, t ≤ d →
      paired d 0 t + (t : ℤ)*n + (if t = 0 then 0 else 1) ≤ paired d n t := by
    intro t
    induction t with
    | zero => simp [paired]
    | succ t ih =>
      intro ht
      have hle := ih (by omega)
      rw [paired_step, paired_step d n]
      simp only [Nat.cast_succ, add_mul, one_mul, Nat.succ_ne_zero, if_false, zero_add]
      have h1 := third_growth (show d < n+1 by omega) t
      have h2 := third_growth (show d < n+1+d by omega) t
      have h3 := early_upper (show t < d by omega)
      have h4 := h_initial (show 1+t ≤ d+1 by omega)
      rw [show d+t+1 = 1+d+t by omega] at h3
      by_cases h : t = 0
      · subst t
        have h5 := h_initial (show 1+d+0 ≤ d+1 by omega)
        omega
      · rw [if_neg h] at hle
        omega
  have h := aux d le_rfl
  rw [if_neg hd.ne'] at h
  rw [paired_full, paired_full]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  omega

theorem sum_upper (hd : 0 < d) (n : ℕ) :
    H d (n+1) + H d (n+1+d) ≤ n := by
  by_cases hn : d ≤ n
  · by_contra! h
    exact (not_lt_of_ge (trapped d n).2) (larger_window hd hn h)
  · rw [h_initial (show n+1 ≤ d+1 by omega), Nat.add_comm (n+1) d]
    have := h_shift d (n+1)
    omega

theorem cut_upper (hd : 0 < d) (hj : 0 < j) : cut d j < 2*j+d := by
  cases j with
  | zero => omega
  | succ r =>
    have := sum_upper hd r
    unfold cut
    omega

theorem h_lower (hd : 0 < d) (n : ℕ) : n ≤ 2*H d n + d+1 := by
  let j := H d n+1
  have hj : 0 < j := Nat.succ_pos _
  have h := inverse hj d n
  have hu := cut_upper hd hj
  dsimp [j] at h hu
  omega

theorem cut_lower (hd : 0 < d) (j : ℕ) : 2*j ≤ cut d j := by
  have ha := h_lower hd j
  have hb := h_lower hd (j+d)
  unfold cut
  omega

theorem h_upper (hd : 0 < d) (hn : 0 < n) : 2*H d n < n := by
  by_cases h : 0 < H d n
  · exact lt_of_le_of_lt (cut_lower hd _) ((inverse h d n).mp le_rfl)
  · omega

/-- The full pair bound for the forbidden sums, uniformly in the jump d. -/
theorem pair_bound {a : ℕ → ℕ} (hd : 0 < d) (ha : Greedy d a) (hj : 0 < j) :
    3*j ≤ a j + a (j+d) ∧ a j + a (j+d) < 3*j + d := by
  rw [unique ha (greedy_term d), sum_rank]
  have h := cut_upper hd hj
  have l := cut_lower hd j
  omega

/-- The maximum deficit from the nonmultiples of three is exactly floor(d/2). -/
theorem sharp {a : ℕ → ℕ} (hd : 0 < d) (ha : Greedy d a) :
    (∀ n > 0, a n ≤ (3*n-1)/2 ∧ (3*n-1)/2 ≤ a n + d/2) ∧
      (3*(d+1)-1)/2 = a (d+1) + d/2 := by
  rw [unique ha (greedy_term d)]
  unfold term
  constructor
  · intro n hn
    have := h_lower hd n
    have := h_upper hd hn
    omega
  · rw [h_initial (show d+1 ≤ d+1 from le_rfl)]
    omega

end Jump
