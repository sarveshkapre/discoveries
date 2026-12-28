import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two stopping-time subsequences for OEIS A308419

The walk always tries a positive fresh subtraction first, then a fresh
addition. A failed step returns none. No global termination is assumed.
-/

namespace FirstCollision

open Set Filter Topology Real

/-- A state remembers the current value and the set of all values visited so far. -/
private noncomputable def step (k : ℕ) (s : ℕ × Set ℕ) : Option (ℕ × Set ℕ) := by
  classical
  exact if k < s.1 ∧ s.1 - k ∉ s.2 then some (s.1 - k, insert (s.1 - k) s.2)
    else if s.1 + k ∈ s.2 then none else some (s.1 + k, insert (s.1 + k) s.2)

/-- Time zero is the starting point. A failed walk stays failed. -/
noncomputable def walk (n : ℕ) : ℕ → Option (ℕ × Set ℕ)
  | 0 => some (n, {n})
  | k + 1 => (walk n k).bind (step (k + 1))

def Stops (n t : ℕ) : Prop := IsLeast {k | walk n k = none} t

private lemma ends {n k : ℕ} (h : walk n (k + 1) = none) (h' : walk n k ≠ none) :
    Stops n (k + 1) := by
  refine ⟨h, ?_⟩
  intro i hi
  change walk n i = none at hi
  by_contra! he
  apply h'
  have hik : i ≤ k := by omega
  clear h he h'
  induction k, hik using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => simp [walk, ih]

private lemma down {n k x y : ℕ} {s : Set ℕ} (h : walk n k = some (x, s))
    (he : x = y + (k + 1)) (hy : 0 < y) (hf : y ∉ s) :
    walk n (k + 1) = some (y, insert y s) := by
  rw [walk, h]
  simp [step, show k + 1 < x by omega, show x - (k + 1) = y by omega, hf]

private lemma up {n k x y : ℕ} {s : Set ℕ} (h : walk n k = some (x, s))
    (hb : x ≤ k + 1 ∨ x - (k + 1) ∈ s) (he : x + (k + 1) = y) (hf : y ∉ s) :
    walk n (k + 1) = some (y, insert y s) := by
  have hh : ¬(k + 1 < x ∧ x - (k + 1) ∉ s) := by
    rintro ⟨hlt, hn⟩
    exact hb.elim (not_le.mpr hlt) hn
  rw [walk, h]
  subst y
  simp only [Option.bind_some, step, if_neg hh, if_neg hf]

private lemma blocked {n k x : ℕ} {s : Set ℕ} (h : walk n k = some (x, s))
    (hb : x ≤ k + 1) (hf : x + (k + 1) ∈ s) : Stops n (k + 1) := by
  apply ends _ (by rw [h]; simp)
  rw [walk, h]
  simp [step, not_lt.mpr hb, hf]

def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + (m + 1)

private lemma tri_mono : StrictMono tri := strictMono_nat_of_lt_succ fun m => by
  rw [tri]
  omega

private def past (n m : ℕ) : Set ℕ := {v | ∃ i ≤ m, v = n - tri i}

private lemma past_step (n m : ℕ) :
    past n (m + 1) = insert (n - tri (m + 1)) (past n m) := by
  ext x
  simp only [past, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.eq_or_lt_of_le hi with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨i, by omega, rfl⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨m + 1, le_rfl, h⟩
    · exact ⟨i, by omega, h⟩

private lemma descent (n m : ℕ) (h : tri m < n) :
    walk n m = some (n - tri m, past n m) := by
  induction m with
  | zero => simp [walk, past, tri]
  | succ m ih =>
    change tri (m + 1) < n at h
    have ht : tri m < tri (m + 1) := tri_mono (by omega)
    rw [past_step]
    apply down (ih (by omega)) _ (by omega)
    · rintro ⟨i, hi, he⟩
      have := tri_mono.monotone hi
      omega
    · rw [tri] at h ⊢
      omega

private def history (m r : ℕ) := past (tri m + r) m

private lemma bottom (m r : ℕ) (h : 0 < r) :
    walk (tri m + r) m = some (r, history m r) := by
  simpa [history] using descent (tri m + r) m (by omega)

/-- Separate the last four values on the descending part from everything earlier. -/
private lemma bands {m r y : ℕ} (hm : 4 ≤ m) (hy : y ∈ history m r) :
    y = r ∨ y = r + m ∨ y = r + 2 * m - 1 ∨ y = r + 3 * m - 3 ∨
      r + 4 * m - 6 ≤ y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hy ⊢
  obtain ⟨i, hi, rfl⟩ := hy
  rcases le_or_gt i k with h | h
  · have := tri_mono.monotone h
    simp only [tri]
    omega
  · have he : i = k + 1 ∨ i = k + 2 ∨ i = k + 3 ∨ i = k + 4 := by omega
    rcases he with rfl | rfl | rfl | rfl <;> simp only [tri] <;> omega

private lemma previous {m r : ℕ} (hm : 1 ≤ m) : r + m ∈ history m r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1]
  exact ⟨k, by omega, by rw [tri]; omega⟩

private lemma two_back {m r : ℕ} (hm : 2 ≤ m) : r + 2 * m - 1 ∈ history m r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 2]
  exact ⟨k, by omega, by simp only [tri]; omega⟩

/-- After i pairs of moves, two short intervals have been added to the descent. -/
private def zigzag (m r i : ℕ) : Set ℕ :=
  {y | y ∈ history m r ∨ (r - i ≤ y ∧ y < r) ∨
    (r + m + 1 ≤ y ∧ y < r + m + 1 + i)}

private lemma pairs {m r : ℕ} (hm : 4 ≤ m) (hr : r ≤ m + 1) (i : ℕ)
    (hi : i < r) (hb : i ≤ m - 2) :
    walk (tri m + r) (m + 2 * i) = some (r - i, zigzag m r i) := by
  induction i with
  | zero =>
    have h : zigzag m r 0 = history m r := by ext y; simp [zigzag]
    simpa [h] using bottom m r (by omega)
  | succ i ih =>
    have h := ih (by omega) (by omega)
    have h₁ : r + m + 1 + i ∉ zigzag m r i := by
      rintro (h' | h' | h')
      · have := bands hm h'
        omega
      · omega
      · omega
    have hu := up h (Or.inl (by omega)) (y := r + m + 1 + i) (by omega) h₁
    have h₂ : r - (i + 1) ∉ insert (r + m + 1 + i) (zigzag m r i) := by
      simp only [mem_insert_iff, zigzag, mem_ofPred_eq]
      rintro (h' | h' | h' | h')
      · omega
      · have := bands hm h'
        omega
      · omega
      · omega
    have hd := down hu (y := r - (i + 1)) (by omega) (by omega) h₂
    rw [show m + 2 * i.succ = m + 2 * i + 1 + 1 by omega, hd]
    congr 2
    ext y
    simp only [mem_insert_iff, zigzag, mem_ofPred_eq]
    have low : (r - (i + 1) ≤ y ∧ y < r) ↔ y = r - (i + 1) ∨ (r - i ≤ y ∧ y < r) := by
      omega
    have high : (r + m + 1 ≤ y ∧ y < r + m + 1 + (i + 1)) ↔
        y = r + m + 1 + i ∨ (r + m + 1 ≤ y ∧ y < r + m + 1 + i) := by omega
    rw [low, high]
    simp only [or_assoc, or_left_comm, or_comm]

/-- The top three starts in a triangular block have the same stopping time. -/
theorem long {m r : ℕ} (hm : 4 ≤ m) (hl : m - 2 < r) (hr : r ≤ m + 1) :
    Stops (tri m + r) (3 * m - 3) := by
  have hs := pairs hm hr (m - 2) hl le_rfl
  rw [show 3 * m - 3 = m + 2 * (m - 2) + 1 by omega]
  apply blocked hs (by omega)
  left
  rw [show r - (m - 2) + (m + 2 * (m - 2) + 1) = r + 2 * m - 1 by omega]
  exact two_back (by omega)

/-- The bottom start first tries to revisit r+m by subtraction, then must add. -/
theorem short {m : ℕ} (hm : 13 ≤ m) : Stops (tri m + 1) (m + 6) := by
  have fresh (y : ℕ) (h : y ≠ 1 ∧ y ≠ 1 + m ∧ y ≠ 2 * m ∧ y ≠ 3 * m - 2 ∧
      y < 4 * m - 5) : y ∉ history m 1 := by
    intro hy
    have := bands (by omega : 4 ≤ m) hy
    omega
  have h₁ := up (bottom m 1 (by decide)) (Or.inl (by omega)) (y := m + 2)
    (by omega) (fresh _ (by omega))
  have h₂ := up h₁ (Or.inl (by omega)) (y := 2 * m + 4) (by omega)
    (by simp only [mem_insert_iff, not_or]; exact ⟨by omega, fresh _ (by omega)⟩)
  have h₃ := up h₂ (Or.inr (by
      rw [show 2 * m + 4 - (m + 1 + 1 + 1) = 1 + m by omega]
      exact Or.inr (Or.inr (previous (m := m) (by omega)))))
    (y := 3 * m + 7) (by omega)
    (by simp only [mem_insert_iff, not_or]; exact ⟨by omega, by omega, fresh _ (by omega)⟩)
  have h₄ := down h₃ (y := 2 * m + 3) (by omega) (by omega) (by
    simp only [mem_insert_iff, not_or]
    exact ⟨by omega, by omega, by omega, fresh _ (by omega)⟩)
  have h₅ := down h₄ (y := m - 2) (by omega) (by omega) (by
    simp only [mem_insert_iff, not_or]
    exact ⟨by omega, by omega, by omega, by omega, fresh _ (by omega)⟩)
  apply blocked h₅ (by omega)
  rw [show m - 2 + (m + 1 + 1 + 1 + 1 + 1 + 1) = 2 * m + 4 by omega]
  simp

private lemma twice_tri (m : ℕ) : 2 * (tri m : ℝ) = m * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [tri]
    push_cast
    linarith

private lemma window {m n : ℕ} (h₀ : tri m ≤ n) (h₁ : n ≤ tri m + m + 1) :
    (m : ℝ) ≤ √(2 * (n : ℝ)) ∧ √(2 * (n : ℝ)) ≤ m + 2 := by
  have h : (tri m : ℝ) ≤ n := by exact_mod_cast h₀
  have h' : (n : ℝ) ≤ tri m + (m : ℝ) + 1 := by exact_mod_cast h₁
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [twice_tri m]
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [twice_tri m]⟩

private lemma diverges {f : ℕ → ℕ} (hf : ∀ m, tri m ≤ f m) :
    Tendsto f atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun m hm =>
    hm.trans ((tri_mono.id_le m).trans (hf m))

/-- A finite stop must be reported correctly. No hypothesis about other starts is needed. -/
def Reports (a : ℕ → ℕ) : Prop := ∀ n t, Stops n t → a n = t

private lemma bounded_error (a f : ℕ → ℕ) (c : ℝ) (hf : ∀ m, tri m ≤ f m)
    (he : ∀ m, 13 ≤ m → |(a (f m) : ℝ) - c * √(2 * (f m : ℝ))| ≤ 10) :
    Tendsto (fun m => (a (f m) : ℝ) / √(2 * (f m : ℝ))) atTop (𝓝 c) := by
  have hs : Tendsto (fun m => √(2 * (f m : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (diverges hf)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hz := hs.const_div_atTop 10
  have hl : Tendsto (fun m => c - 10 / √(2 * (f m : ℝ))) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hz
  have hu : Tendsto (fun m => c + 10 / √(2 * (f m : ℝ))) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 13, hs.eventually (eventually_gt_atTop 0)] with m hm hp
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [(abs_le.mp (he m hm)).1]
  · filter_upwards [eventually_ge_atTop 13, hs.eventually (eventually_gt_atTop 0)] with m hm hp
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith [(abs_le.mp (he m hm)).2]

theorem limit_one {a : ℕ → ℕ} (ha : Reports a) :
    Tendsto (fun m => (a (tri m + 1) : ℝ) / √(2 * (↑(tri m + 1) : ℝ))) atTop (𝓝 1) := by
  apply bounded_error a (fun m => tri m + 1) 1 (fun m => by omega)
  intro m hm
  have h := window (by omega : tri m ≤ tri m + 1) (by omega)
  rw [ha _ _ (short hm), Nat.cast_add (R := ℝ) m 6]
  norm_num only [Nat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

theorem limit_three {a : ℕ → ℕ} (ha : Reports a) :
    Tendsto (fun m => (a (tri (m + 1)) : ℝ) / √(2 * (tri (m + 1) : ℝ))) atTop (𝓝 3) := by
  apply bounded_error a (fun m => tri (m + 1)) 3 (fun m => tri_mono.monotone (by omega))
  intro m hm
  have h := window (tri_mono.monotone (show m ≤ m + 1 by omega)) (by rw [tri]; omega)
  have hl : Stops (tri (m + 1)) (3 * m - 3) := by
    rw [tri]
    exact long (by omega) (by omega) le_rfl
  rw [ha _ _ hl, Nat.cast_sub (by omega : 3 ≤ 3 * m)]
  push_cast
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- No constant can be the limit of the normalized stopping times. -/
theorem no_limit {a : ℕ → ℕ} (ha : Reports a) (c : ℝ) :
    ¬Tendsto (fun n : ℕ => (a n : ℝ) / √(2 * (n : ℝ))) atTop (𝓝 c) := by
  intro h
  have h₁ := diverges (f := fun m => tri m + 1) (fun m => by omega)
  have h₂ := diverges (f := fun m => tri (m + 1)) (fun m => tri_mono.monotone (by omega))
  have hc : c = 1 := tendsto_nhds_unique (h.comp h₁) (limit_one ha)
  have hd : c = 3 := tendsto_nhds_unique (h.comp h₂) (limit_three ha)
  linarith

/-- Take the first failure index when it exists and assign zero otherwise. -/
noncomputable def time (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, Stops n t then h.choose else 0

theorem reports_time : Reports time := by
  intro n t ht
  have h : ∃ k, Stops n k := ⟨t, ht⟩
  unfold time
  rw [dif_pos h]
  exact IsLeast.unique h.choose_spec ht

theorem refutation :
    ¬Tendsto (fun n : ℕ => (time n : ℝ) / √(2 * (n : ℝ))) atTop (𝓝 1) :=
  no_limit reports_time 1

end FirstCollision
