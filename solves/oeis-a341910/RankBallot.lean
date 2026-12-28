import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ballot numbers and rank differences

Integer binomial coefficients keep rank differences signed. For a ≥ b the
ballot number B a b is the gap between consecutive entries at the right
of Pascal's triangle. Its monotonicity will control both reflected tails.
-/

namespace BinaryRanks

def C (m k : ℕ) : ℤ := Nat.choose m k

def F (m i j : ℕ) : ℤ := C m i - C m j

def B (a b : ℕ) : ℤ := F (a + b) a (a + 1)

variable {a b i j m n : ℕ}

@[simp] theorem C_zero (m : ℕ) : C m 0 = 1 := by simp [C]

@[simp] theorem C_self (m : ℕ) : C m m = 1 := by simp [C]

theorem C_nonneg (m k : ℕ) : 0 ≤ C m k := by unfold C; omega

theorem C_pos (h : i ≤ m) : 0 < C m i := by
  unfold C
  exact_mod_cast Nat.choose_pos h

theorem C_vanish (h : m < i) : C m i = 0 := by
  simp [C, Nat.choose_eq_zero_of_lt h]

theorem C_add (m i : ℕ) : C (m + 1) (i + 1) = C m i + C m (i + 1) := by
  simp [C, Nat.choose_succ_succ]

theorem C_symm (h : i + j = m) : C m i = C m j := by
  unfold C
  rw [← Nat.choose_symm (show i ≤ m by omega), show m - i = j by omega]

theorem C_top (i : ℕ) (hm : m ≤ n) : C m i ≤ C n i := by
  unfold C
  exact_mod_cast Nat.choose_le_choose i hm

theorem C_strict_step (h : 2 * i + 2 ≤ m) : C m i < C m (i + 1) := by
  unfold C
  apply Int.ofNat_lt.mpr
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (i + 1))
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

theorem C_strict (h : i < j) (hm : i + j < m) : C m i < C m j := by
  have aux (k : ℕ) (hi : i < k) (hk : 2 * k ≤ m) : C m i < C m k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases (show i ≤ k by omega).eq_or_lt with rfl | lt
      · exact C_strict_step hk
      · exact (ih lt (by omega)).trans (C_strict_step hk)
  by_cases h' : 2 * j ≤ m
  · exact aux j h h'
  rw [C_symm (show j + (m - j) = m by omega)]
  exact aux _ (by omega) (by omega)

theorem C_inner (h : i ≤ j) (hm : i + j ≤ m) : C m i ≤ C m j := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  rcases hm.eq_or_lt with rfl | less
  · exact (C_symm rfl).le
  exact (C_strict lt less).le

theorem C_outer (h : i ≤ j) (hm : m ≤ i + j) : C m j ≤ C m i := by
  by_cases hj : j ≤ m
  · rw [C_symm (show j + (m - j) = m by omega)]
    exact C_inner (by omega) (by omega)
  rw [C_vanish (by omega : m < j)]
  exact C_nonneg _ _

theorem C_outer_strict (h : i < j) (hi : i ≤ m) (hm : m < i + j) : C m j < C m i := by
  by_cases hj : j ≤ m
  · rw [C_symm (show j + (m - j) = m by omega)]
    exact C_strict (by omega) (by omega)
  rw [C_vanish (by omega : m < j)]
  exact C_pos hi
@[simp] theorem B_zero (a : ℕ) : B a 0 = 1 := by
  simp [B, F, C_vanish]

theorem B_pos (hab : b ≤ a) : 0 < B a b := by
  exact sub_pos.mpr (C_outer_strict (by omega) (by omega) (by omega))

theorem B_step (a b : ℕ) : B (a + 1) (b + 1) = B a (b + 1) + B (a + 1) b := by
  unfold B F
  rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, C_add, C_add _ (a + 1),
    show a + 1 + b = a + (b + 1) by omega]
  omega

theorem B_edge (a : ℕ) : B (a + 1) (a + 1) = B (a + 1) a := by
  rw [B_step]
  have h : B a (a + 1) = 0 := sub_eq_zero.mpr (C_symm rfl)
  rw [h, zero_add]

theorem B_up (h : b ≤ a) : B a b ≤ B (a + 1) b := by
  cases b with
  | zero => simp
  | succ b =>
    rw [B_step]
    exact le_add_of_nonneg_right (B_pos (by omega)).le

theorem B_right (h : b < a) : B a b ≤ B a (b + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rcases (show b ≤ a by omega).eq_or_lt with rfl | lt
  · exact (B_edge _).symm.le
  rw [B_step]
  exact le_add_of_nonneg_left (B_pos lt).le

theorem B_left_strict (hb : 0 < b) (h : b ≤ a) (ha : a < m) : B a b < B m b := by
  induction m, ha using Nat.le_induction with
  | base =>
    cases b with
    | zero => omega
    | succ b =>
      rw [B_step]
      exact lt_add_of_pos_right _ (B_pos (by omega))
  | succ m hm ih => exact ih.trans_le (B_up (by omega))

theorem B_le (h : b ≤ a) (ha : a ≤ m) (hb : b ≤ n) (hn : n ≤ m) :
    B a b ≤ B m n := by
  have h₁ : B a b ≤ B m b := by
    by_cases hb : b = 0
    · simp [hb]
    rcases ha.eq_or_lt with rfl | ht
    · exact le_rfl
    exact (B_left_strict (by omega) h ht).le
  induction n, hb using Nat.le_induction with
  | base => exact h₁
  | succ n hn' ih => exact (ih (by omega)).trans (B_right hn)

theorem B_right_strict (hb : b < n) (hn : n < a) : B a b < B a n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [B_step]
  exact lt_of_le_of_lt (B_le (by omega) le_rfl (by omega) (by omega))
    (lt_add_of_pos_left _ (B_pos (by omega)))
private theorem B_central (a : ℕ) :
    (a + 1 : ℤ) * B a a = (Nat.centralBinom a : ℤ) := by
  have h : C (a + a) (a + 1) * (a + 1 : ℤ) = C (a + a) a * a := by
    unfold C
    exact_mod_cast (show (a + a).choose (a + 1) * (a + 1) = (a + a).choose a * a by
      rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel_left])
  unfold B F
  rw [Nat.centralBinom, two_mul]
  change _ = C (a + a) a
  linarith

private lemma diagonal_ratio (a : ℕ) : B (a + 1) (a + 1) < 4 * B a a := by
  have h : (a + 1 : ℤ) * (Nat.centralBinom (a + 1) : ℤ) =
      2 * (2 * a + 1 : ℤ) * (Nat.centralBinom a : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ a
  rw [← B_central, ← B_central] at h
  push_cast at h
  have e : (a + 1 + 1 : ℤ) * B (a + 1) (a + 1) = 2 * (2 * a + 1 : ℤ) * B a a := by
    apply mul_left_cancel₀ (show (a + 1 : ℤ) ≠ 0 by omega)
    rw [h]
    ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (a + 1 + 1 : ℤ) by omega)
  linarith only [e, B_pos (le_refl a)]

/-- Moving three places towards the diagonal more than doubles the entry. -/
theorem B_double {a b : ℕ} (h : b + 3 ≤ a) : 2 * B a b < B a (b + 3) := by
  rcases h.eq_or_lt with rfl | lt
  · have e : B (b + 3) (b + 3) = 2 * B (b + 2) (b + 2) + B (b + 3) b := by
      rw [B_edge, B_step (b + 2) (b + 1), B_step (b + 2) b, ← B_edge (b + 1)]
      ring
    linarith only [e, diagonal_ratio (b + 2)]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [B_step a (b + 2)]
  have e := B_double (show b + 3 ≤ a by omega)
  cases b with
  | zero =>
    simp only [B_zero] at e ⊢
    exact e.trans_le (le_add_of_nonneg_right (B_pos (by omega)).le)
  | succ b =>
    rw [B_step a b, mul_add]
    exact add_lt_add e (B_double (show b + 3 ≤ a + 1 by omega))
termination_by a + b
decreasing_by all_goals omega
@[simp] theorem F_same (m i : ℕ) : F m i i = 0 := sub_self _

theorem F_swap (m i j : ℕ) : F m i j = -F m j i := by unfold F; omega

theorem F_zero (h : i + j = m) : F m i j = 0 := sub_eq_zero.mpr (C_symm h)

theorem F_nonneg (h : i ≤ j) (hm : m ≤ i + j) : 0 ≤ F m i j :=
  sub_nonneg.mpr (C_outer h hm)

theorem F_pos (h : i < j) (hi : i ≤ m) (hm : m < i + j) : 0 < F m i j :=
  sub_pos.mpr (C_outer_strict h hi hm)

theorem F_step (hi : 0 < i) (hj : 0 < j) :
    F (m + 1) i j = F m i j + F m (i - 1) (j - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold F
  rw [C_add, C_add _ j, Nat.succ_sub_one, Nat.succ_sub_one]
  ring

theorem F_rise (hi : 0 < i) (h : i ≤ j) (hm : m ≤ n) (hn : n < i + j) :
    F m i j ≤ F n i j := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [F_step hi (by omega)]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (F_nonneg (by omega) (by omega)))

theorem F_tall (h : j < i) (hm : i + j ≤ m) (hn : m ≤ n) : F m i j ≤ F n i j := by
  by_cases hj : j = 0
  · simp only [hj, F, C_zero]
    exact sub_le_sub (C_top i hn) le_rfl
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rw [F_step (by omega) (by omega : 0 < j)]
    exact ih.trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (C_inner (by omega) (by omega))))

theorem F_peak (hi : 0 < i) (h : i < j) (hm : m < i + j) : F m i j ≤ B (j - 1) i := by
  have h₁ := F_rise hi h.le (show m ≤ j - 1 + i by omega) (by omega)
  have e : F (j - 1 + i) i j = B (j - 1) i := by
    unfold B F
    rw [C_symm (show i + (j - 1) = j - 1 + i by omega), Nat.sub_add_cancel (by omega : 1 ≤ j)]
  exact h₁.trans_eq e

theorem F_edge (h : i < j) (hm : m + 1 = i + j) : F m i j = B (j - 1) i := by
  unfold F B
  rw [C_symm (show i + (j - 1) = m by omega), show m = j - 1 + i by omega]
  simp only [F, Nat.sub_add_cancel (by omega : 1 ≤ j)]

theorem F_gap (h : j < i) (hm : i + j + 1 ≤ m) :
    B (m - j - 1) (j + 1) ≤ F m i j := by
  have t : C m (j + 1) ≤ C m i := C_inner (by omega) (by omega)
  unfold B F
  rw [show m - j - 1 + (j + 1) = m by omega,
    C_symm (show m - j - 1 + (j + 1) = m by omega),
    C_symm (show (m - j - 1 + 1) + j = m by omega)]
  omega

/-- After one reflection the two binomial differences telescope. -/
theorem F_cancel (hi : 0 < i) (hj : 0 < j) (h : j ≤ m + 1) :
    F (m + 1) i j - F m (i - 1) (m + 1 - j) = F m i j := by
  rw [F_step hi hj]
  unfold F
  rw [C_symm (show m + 1 - j + (j - 1) = m by omega)]
  ring

end BinaryRanks
