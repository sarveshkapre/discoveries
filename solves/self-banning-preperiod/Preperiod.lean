import Mathlib.Tactic

namespace A398589

/-- An occurrence of x forbids that value at the next x positions. -/
def Allowed (k t x : ℕ) (r : ℕ → ℕ) : Prop :=
  k ≤ x ∧ ∀ s, s < t → r s = x → s + x < t

/-- The initialized least-allowed row from the source, with positions starting at zero. -/
def IsRow (k : ℕ) (r : ℕ → ℕ) : Prop :=
  r 0 = k ∧ ∀ t, 0 < t → Allowed k t (r t) r ∧ ∀ x, Allowed k t x r → r t ≤ x

variable {k : ℕ} {r : ℕ → ℕ}

private theorem lower (hr : IsRow k r) (t : ℕ) : k ≤ r t := by
  cases t with
  | zero => rw [hr.1]
  | succ t => exact (hr.2 _ (Nat.succ_pos t)).1.1

private theorem gap (hr : IsRow k r) {s t : ℕ} (hst : s < t) (heq : r s = r t) :
    s + r t < t :=
  (hr.2 t (by omega)).1.2 s hst heq

private theorem blocker (hr : IsRow k r) {t x : ℕ} (ht : 0 < t)
    (hx : k ≤ x) (hlt : x < r t) : ∃ s, s < t ∧ r s = x ∧ t ≤ s + x := by
  by_contra! h
  exact (not_le_of_gt hlt) ((hr.2 t ht).2 x ⟨hx, fun s hst hval => by
    have := h s hst hval
    omega⟩)

private theorem startup_ramp (hr : IsRow k r) (t : ℕ) (ht : t ≤ k) : r t = k + t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht0 : t = 0
    · simpa [ht0] using hr.1
    have hmin : r t ≤ k + t := by
      apply (hr.2 t (by omega)).2
      refine ⟨by omega, ?_⟩
      intro s hst heq
      have hsm := ih s hst (hst.le.trans ht)
      omega
    have hlow := lower hr t
    by_contra! hne
    let s := r t - k
    have hst : s < t := by omega
    have hsm := ih s hst (hst.le.trans ht)
    have hgap := gap hr hst (show r s = r t by omega)
    omega

/-- A larger value immediately before x forces the exact preceding occurrence of x. -/
private theorem predecessor (hr : IsRow k r) {t x : ℕ} (ht : 1 < t)
    (hx : r t = x) (hprev : x < r (t - 1)) : r (t - 1 - x) = x := by
  have hlow := lower hr t
  obtain ⟨s, hst, hval, hban⟩ := blocker hr (by omega : 0 < t - 1)
    (show k ≤ x by omega) hprev
  have hgap := gap hr (show s < t by omega) (hval.trans hx.symm)
  have hs : s = t - 1 - x := by omega
  simpa [← hs] using hval

private theorem clock_predecessor (hr : IsRow k r) (hk : 0 < k) {t : ℕ}
    (ht : 1 < t) (h : r t = k) : r (t - 1 - k) = k := by
  apply predecessor hr ht h
  have hlow := lower hr (t - 1)
  by_contra! hh
  have hab : r (t - 1) = r t := by omega
  have hg := gap hr (show t - 1 < t by omega) hab
  omega

private theorem translate_period {p : ℕ} (h : ∀ t, r (t + p) = r t)
    (m t : ℕ) : r (t + m * p) = r t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

/-- The startup ramp and the assumed translated copy force a descending ramp in its past. -/
private theorem descending (hr : IsRow k r) (hk : 0 < k) {c : ℕ} (hc : 2 * k + 2 < c)
    (hcopy : ∀ i ≤ k, r (c + i) = k + i) (i : ℕ) (hi : i ≤ k) :
    r (c - (k + 1) - i) = k + i := by
  have hlarge (s : ℕ) (hlo : c - k ≤ s) (hhi : s < c) : 2 * k < r s := by
    have hl := lower hr s
    by_contra! hn
    let j := r s - k
    have hj : j ≤ k := by omega
    have he := hcopy j hj
    have hgap := gap hr (show s < c + j by omega) (show r s = r (c + j) by omega)
    omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨s, hst, hval, hban⟩ := blocker hr (show 0 < c - 1 by omega)
      (show k ≤ k + i by omega) (show k + i < r (c - 1) by
        have hh := hlarge (c - 1) (by omega) (by omega)
        omega)
    have hsu : s ≤ c - (k + 1) := by
      by_contra! hh
      have hs := hlarge s (by omega) (by omega)
      omega
    have hseq : s = c - (k + 1) - i := by
      by_contra he
      let j := c - (k + 1) - s
      have hj : j < i := by omega
      have hi' := ih j hj (hj.le.trans hi)
      have hpos : c - (k + 1) - j = s := by omega
      rw [hpos, hval] at hi'
      omega
    simpa [← hseq] using hval

/-- The initial ramp cannot appear at a late position of the initialized row. -/
theorem startup_ramp_no_late_copy (k : ℕ) (hk : 2 < k) (r : ℕ → ℕ) (hr : IsRow k r)
    (c : ℕ) (hc : 4 * k + 8 ≤ c) : ∃ i ≤ k, r (c + i) ≠ k + i := by
  by_contra! hcopy
  let P := k + 1
  have hP : P = k + 1 := rfl
  have hdesc (i : ℕ) (hi : i ≤ k) : r (c - P - i) = k + i :=
    descending hr (by omega) (by omega) hcopy i hi
  have h₂ (i : ℕ) (hi : i < k) : r (c - 2 * (P + i)) = k + i := by
    have ha := hdesc i hi.le
    have hb := hdesc (i + 1) (by omega)
    have he : c - P - i - 1 = c - P - (i + 1) := by omega
    have hforce := predecessor hr (show 1 < c - P - i by omega) ha (by rw [he, hb]; omega)
    have he' : c - P - i - 1 - (k + i) = c - 2 * (P + i) := by omega
    rwa [he'] at hforce
  have hclock2 : r (c - 2 * P) = k := by simpa using h₂ 0 (by omega)
  have hclock3 : r (c - 3 * P) = k := by
    have hforce := clock_predecessor hr (show 0 < k by omega)
      (show 1 < c - 2 * P by omega) hclock2
    have he : c - 2 * P - 1 - k = c - 3 * P := by omega
    rwa [he] at hforce
  by_cases hodd : k % 2 = 1
  · let j := (k + 1) / 2
    have hj : j < k := by omega
    have hval := h₂ j hj
    have he : c - 2 * (P + j) = c - 3 * P := by omega
    rw [he, hclock3] at hval
    omega
  have hfirst₂ := h₂ 1 (by omega)
  have hfirst₃ : r (c - 3 * (P + 1)) = k + 1 := by
    let s := c - 2 * (P + 1) - 1
    have hlow := lower hr s
    have hnot₀ : r s ≠ k := by
      intro heq
      have hg := gap hr (show s < c - 2 * P by omega) (heq.trans hclock2.symm)
      omega
    have hnot₁ : r s ≠ k + 1 := by
      intro heq
      have hg := gap hr (show s < c - 2 * (P + 1) by omega) (heq.trans hfirst₂.symm)
      omega
    have hs_gt : k + 1 < r s := by omega
    have hforce := predecessor hr (show 1 < c - 2 * (P + 1) by omega) hfirst₂ hs_gt
    have he : c - 2 * (P + 1) - 1 - (k + 1) = c - 3 * (P + 1) := by omega
    rwa [he] at hforce
  by_cases hfour : k = 4
  · have hclock4 : r (c - 20) = 4 := by
      have hforce := clock_predecessor hr (by omega : 0 < k)
        (show 1 < c - 3 * P by omega) hclock3
      have he : c - 3 * P - 1 - k = c - 20 := by omega
      rwa [he, hfour] at hforce
    have hr14 : r (c - 14) = 6 := by
      have he : c - 2 * (P + 2) = c - 14 := by omega
      simpa [he, hfour] using h₂ 2 (by omega)
    have hr15 : r (c - 15) = 4 := by simpa [hP, hfour] using hclock3
    have hr16 : r (c - 16) = 7 := by
      have he : c - 2 * (P + 3) = c - 16 := by omega
      simpa [he, hfour] using h₂ 3 (by omega)
    have hr18 : r (c - 18) = 5 := by simpa [hP, hfour] using hfirst₃
    have h17 : 7 < r (c - 17) := by
      have hl := lower hr (c - 17)
      by_contra! hn
      have hcases : r (c - 17) = 4 ∨ r (c - 17) = 5 ∨
          r (c - 17) = 6 ∨ r (c - 17) = 7 := by omega
      rcases hcases with h | h | h | h
      · have hg := gap hr (show c - 17 < c - 15 by omega) (h.trans hr15.symm)
        omega
      · have hg := gap hr (show c - 18 < c - 17 by omega) (hr18.trans h.symm)
        omega
      · have hg := gap hr (show c - 17 < c - 14 by omega) (h.trans hr14.symm)
        omega
      · have hg := gap hr (show c - 17 < c - 16 by omega) (h.trans hr16.symm)
        omega
    have h19 : 5 < r (c - 19) := by
      have hl := lower hr (c - 19)
      by_contra! hn
      have hcases : r (c - 19) = 4 ∨ r (c - 19) = 5 := by omega
      rcases hcases with h | h
      · have hg := gap hr (show c - 20 < c - 19 by omega) (hclock4.trans h.symm)
        omega
      · have hg := gap hr (show c - 19 < c - 18 by omega) (h.trans hr18.symm)
        omega
    have h₇ := predecessor hr (show 1 < c - 16 by omega) hr16 (by
      have he : c - 16 - 1 = c - 17 := by omega
      simpa only [he] using h17)
    have h₅ := predecessor hr (show 1 < c - 18 by omega) hr18 (by
      have he : c - 18 - 1 = c - 19 := by omega
      simpa only [he] using h19)
    have he₇ : c - 16 - 1 - 7 = c - 24 := by omega
    have he₅ : c - 18 - 1 - 5 = c - 24 := by omega
    rw [he₇] at h₇
    rw [he₅] at h₅
    omega
  · let j := (k + 4) / 2
    have hj : j < k := by omega
    have hj' : 1 < j := by omega
    have hval := h₂ j hj
    have he : c - 2 * (P + j) = c - 3 * (P + 1) := by omega
    rw [he, hfirst₃] at hval
    omega

theorem positive_preperiod (k : ℕ) (hk : 2 < k) (r : ℕ → ℕ) (hr : IsRow k r)
    (p : ℕ) (hp : 0 < p) : ∃ t, r (t + p) ≠ r t := by
  by_contra! hperiod
  let c := (4 * k + 8) * p
  have hc : 4 * k + 8 ≤ c := Nat.le_mul_of_pos_right _ hp
  obtain ⟨i, hi, hne⟩ := startup_ramp_no_late_copy k hk r hr c hc
  apply hne
  rw [Nat.add_comm, translate_period hperiod, startup_ramp hr i hi]

private theorem clock_dvd (hr : IsRow k r) (hk : 2 < k) (c : ℕ) (hc : r c = k) :
    (k + 1) ∣ c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hz : c = 0
    · simp [hz]
    have hh := gap hr (show 0 < c by omega) (hr.1.trans hc.symm)
    have hprev := clock_predecessor hr (show 0 < k by omega) (show 1 < c by omega) hc
    obtain ⟨m, hm⟩ := ih (c - 1 - k) (by omega) hprev
    refine ⟨m + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

/-- Every strictly positive shift breaks the initial ascending ramp at some index at most k. -/
theorem startup_ramp_unique (k : ℕ) (hk : 2 < k) (r : ℕ → ℕ) (hr : IsRow k r)
    (c : ℕ) (hc : 0 < c) : ∃ i ≤ k, r (c + i) ≠ k + i := by
  by_cases hl : 4 * k + 8 ≤ c
  · exact startup_ramp_no_late_copy k hk r hr c hl
  by_contra! hcopy
  have hc₀ : r c = k := by simpa using hcopy 0 (by omega)
  obtain ⟨m, hm⟩ := clock_dvd hr hk c hc₀
  have hm₀ : 0 < m := by
    by_contra! hh
    have hh' : m = 0 := by omega
    simp [hh'] at hm
    omega
  have hm₄ : m ≤ 4 := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left (k + 1) (show 5 ≤ m by omega)
    rw [← hm] at hle
    omega
  have hlarge (s : ℕ) (hlo : c - k ≤ s) (hhi : s < c) : 2 * k < r s := by
    have hs := lower hr s
    by_contra! hn
    let j := r s - k
    have hj : j ≤ k := by omega
    have he := hcopy j hj
    have hgap := gap hr (show s < c + j by omega) (show r s = r (c + j) by omega)
    omega
  have htwo (hcc : 2 * k + 2 < c) (i : ℕ) (hi : i < k) :
      r (c - 2 * (k + 1 + i)) = k + i := by
    have ha := descending hr (by omega) hcc hcopy i hi.le
    have hb := descending hr (by omega) hcc hcopy (i + 1) (by omega)
    have he : c - (k + 1) - i - 1 = c - (k + 1) - (i + 1) := by omega
    have hf := predecessor hr (show 1 < c - (k + 1) - i by omega)
      ha (by rw [he, hb]; omega)
    have he' : c - (k + 1) - i - 1 - (k + i) = c - 2 * (k + 1 + i) := by omega
    rwa [he'] at hf
  interval_cases m
  · simp at hm
    have h1 := startup_ramp hr 1 (by omega)
    have h2 := hcopy 1 (by omega)
    have hg := gap hr (show 1 < c + 1 by omega) (h1.trans h2.symm)
    omega
  · have he : c = 2 * (k + 1) := by simpa [Nat.mul_comm] using hm
    obtain ⟨s, hs, hv, hb⟩ := blocker hr (show 0 < c - 1 by omega)
      (show k ≤ k + 1 by omega) (show k + 1 < r (c - 1) by
        have hh := hlarge (c - 1) (by omega) (by omega)
        omega)
    have hsu : s ≤ k + 1 := by
      by_contra! hh
      have h := hlarge s (by omega) (by omega)
      omega
    have hsk : s = k ∨ s = k + 1 := by omega
    rcases hsk with h | h
    · rw [h, startup_ramp hr k (by omega)] at hv
      omega
    · have hp := clock_predecessor hr (show 0 < k by omega) (show 1 < c by omega) hc₀
      rw [show c - 1 - k = k + 1 by omega] at hp
      rw [h, hp] at hv
      omega
  · have he : c = 3 * (k + 1) := by simpa [Nat.mul_comm] using hm
    have hh := htwo (by omega) 1 (by omega)
    rw [show c - 2 * (k + 1 + 1) = k - 1 by omega, startup_ramp hr _ (by omega)] at hh
    omega
  · have he : c = 4 * (k + 1) := by simpa [Nat.mul_comm] using hm
    by_cases hodd : k % 2 = 1
    · let i := (k + 1) / 2
      have hh := htwo (by omega) i (by omega)
      have hp : r (k + 1) = k := by
        have h := clock_predecessor hr (show 0 < k by omega) (show 1 < c by omega) hc₀
        have h' := clock_predecessor hr (show 0 < k by omega)
          (show 1 < c - 1 - k by omega) h
        have h'' := clock_predecessor hr (show 0 < k by omega)
          (show 1 < c - 1 - k - 1 - k by omega) h'
        rwa [show c - 1 - k - 1 - k - 1 - k = k + 1 by omega] at h''
      rw [show c - 2 * (k + 1 + i) = k + 1 by omega, hp] at hh
      omega
    · have hh := htwo (by omega) (k - 1) (by omega)
      rw [show c - 2 * (k + 1 + (k - 1)) = 4 by omega,
        startup_ramp hr 4 (by omega)] at hh
      omega

theorem mismatch_on_startup (k : ℕ) (hk : 2 < k) (r : ℕ → ℕ) (hr : IsRow k r)
    (p : ℕ) (hp : 0 < p) : ∃ t ≤ k, r (t + p) ≠ r t := by
  obtain ⟨i, hi, h⟩ := startup_ramp_unique k hk r hr p hp
  exact ⟨i, hi, by rwa [Nat.add_comm, startup_ramp hr i hi]⟩

end A398589

#print axioms A398589.startup_ramp_no_late_copy
#print axioms A398589.positive_preperiod
#print axioms A398589.mismatch_on_startup
