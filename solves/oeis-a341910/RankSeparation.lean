import RankCuts

/-!
# Separating the ranks

D(t,i,j) counts words below t with i runs, minus those with j ones.
We prove estimates simultaneously by induction on i. The upper and lower
bounds use only a shorter index after one or two reflections.

The sign assertions outside the three central lengths will reduce the
classification of ties to a descent on the binary word itself.
-/

namespace BinaryRanks

variable {d e t x y i j a b : ℕ}

structure Low (i j d t : ℕ) : Prop where
  upper : D t i j ≤ B j i
  tight : D t i j ≤ 2 * B (j - 1) i
  near : d < i + j → 0 ≤ D t i j
  strict : i < d → d < i + j → 0 < D t i j
  middle : d ≤ i + j → -D t i j ≤ B i i
  far : 0 < i → i + j + 2 ≤ d → D t i j < 0
  last : 0 < i → d = i + j + 1 → 2 ^ d - t ≤ 2 ^ (d - 2) → D t i j < 0

structure High (i j d t : ℕ) : Prop where
  lower : -D t i j ≤ B i j
  strictLower : 2 ≤ j → -D t i j < B i j
  near : d ≤ i + j → D t i j ≤ 0
  strict : i < d → d < i + j → D t i j < 0
  far : i + j + 2 ≤ d → 0 < D t i j
  terminal : i + j ≤ d → D t i j ≤ F d i j

structure Same (i d t : ℕ) : Prop where
  upper : D t i i ≤ B (i - 1) (i - 1)
  lower : d ≤ 2 * i → -D t i i ≤ B i i
  strict : d < 2 * i → -D t i i < B i i

structure Bounds (i : ℕ) : Prop where
  low : ∀ {j d t}, Cut d t → i < j → Low i j d t
  high : ∀ {j d t}, Cut d t → j < i → High i j d t
  same : ∀ {d t}, Cut d t → Same i d t

namespace Bounds

theorem cut_of_pos (ht : 0 < t) : ∃ d, Cut d t := by
  rcases (show 1 ≤ t from ht).eq_or_lt with h | h
  · subst t
    exact ⟨1, by constructor <;> decide⟩
  obtain ⟨e, _, c⟩ := depth (Nat.lt_two_pow_self (n := t)).le h
  exact ⟨e, c⟩

theorem up (p : Bounds i) (t : ℕ) (h : i < j) : D t i j ≤ B j i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [D_zero]
    exact (B_pos h.le).le
  obtain ⟨d, c⟩ := cut_of_pos ht
  exact (p.low c h).upper

theorem twice (p : Bounds i) (t : ℕ) (h : i < j) : D t i j ≤ 2 * B (j - 1) i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [D_zero]
    have := B_pos (show i ≤ j - 1 by omega)
    omega
  obtain ⟨d, c⟩ := cut_of_pos ht
  exact (p.low c h).tight

theorem down (p : Bounds i) (t : ℕ) (h : j < i) : -D t i j ≤ B i j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [D_zero, neg_zero]
    exact (B_pos h.le).le
  obtain ⟨d, c⟩ := cut_of_pos ht
  exact (p.high c h).lower

theorem down_lt (p : Bounds i) (t : ℕ) (h : j < i) (hj : 2 ≤ j) : -D t i j < B i j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [D_zero, neg_zero]
    exact B_pos h.le
  obtain ⟨d, c⟩ := cut_of_pos ht
  exact (p.high c h).strictLower hj

theorem diag (p : Bounds i) (t : ℕ) : D t i i ≤ B (i - 1) (i - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [D_zero]
    exact (B_pos le_rfl).le
  obtain ⟨d, c⟩ := cut_of_pos ht
  exact (p.same c).upper

theorem low_sign (p : Bounds i) (h : i < j) (ht : t ≤ 2 ^ d) (hd : d < i + j) :
    0 ≤ D t i j := by
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    exact (p.low c h).near (by omega)
  rw [D, H_out (show t ≤ 2 ^ 0 by simp; omega) (by omega : 0 < j), sub_zero]
  exact rank_nonneg _ _ _

theorem high_sign (p : Bounds i) (h : j < i) (ht : t ≤ 2 ^ d) (hd : d ≤ i + j) :
    D t i j ≤ 0 := by
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    exact (p.high c h).near (by omega)
  rw [D, G_out (show t ≤ 2 ^ 0 by simp; omega) (by omega : 0 < i)]
  exact sub_nonpos.mpr (rank_nonneg _ _ _)

theorem diag_lower (p : Bounds i) (ht : t ≤ 2 ^ d) (hd : d ≤ 2 * i) :
    -D t i i ≤ B i i := by
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    exact (p.same c).lower (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  rw [small_cut (by omega) hi hi, neg_zero]
  exact (B_pos le_rfl).le

theorem diag_lt (p : Bounds i) (ht : t ≤ 2 ^ d) (hd : d < 2 * i) :
    -D t i i < B i i := by
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    exact (p.same c).strict (by omega)
  rw [small_cut (by omega) (by omega) (by omega), neg_zero]
  exact B_pos le_rfl

end Bounds
theorem Bounds.low_middle (p : Bounds i) (h : i < j) (ht : t ≤ 2 ^ d) (hd : d ≤ i + j) :
    -D t i j ≤ B i i := by
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    exact (p.low c h).middle (by omega)
  have := p.low_sign h (show t ≤ 2 ^ 0 by simp; omega) (by omega)
  exact le_trans (neg_nonpos.mpr this) (B_pos le_rfl).le

theorem Bounds.high_end (p : Bounds i) (h : j < i) (ht : t ≤ 2 ^ d) (hd : i + j ≤ d) :
    D t i j ≤ F d i j := by
  have nonneg : 0 ≤ F d i j := sub_nonneg.mpr (C_inner h.le (by omega))
  by_cases h' : 1 < t
  · obtain ⟨e, le, c⟩ := depth ht h'
    rcases le_total e (i + j) with l | r
    · exact ((p.high c h).near l).trans nonneg
    exact ((p.high c h).terminal r).trans (F_tall h r le)
  exact (p.high_sign h (show t ≤ 2 ^ 0 by simp; omega) (by omega)).trans nonneg

private theorem zero_index : Bounds 0 := by
  constructor
  · intro j d t c h
    have h₀ : D t 0 j = 1 - H t j := by rw [D, G_empty c.positive]
    have n : 0 ≤ H t j := rank_nonneg _ _ _
    have s (hd : d < 0 + j) : D t 0 j = 1 := by rw [h₀, H_out c.hi (by omega), sub_zero]
    refine ⟨?_, ?_, fun hd => (s hd).symm ▸ zero_le_one, ?_, ?_, ?_, ?_⟩
    · rw [B_zero]; omega
    · rw [B_zero]; omega
    · intro _ hd
      rw [s hd]
      decide
    · intro hd
      have u := (H_le c.hi j).trans (C_top j (show d ≤ j by omega))
      rw [C_self] at u
      rw [B_zero]
      omega
    · omega
    · omega
  · intro j d t c h
    omega
  · intro d t c
    constructor <;> simp

private theorem high_zero (c : Cut d t) (hi : 0 < i) : High i 0 d t := by
  have h₀ : D t i 0 = G t i - 1 := by rw [D, H_empty c.positive]
  have n : 0 ≤ G t i := rank_nonneg _ _ _
  have u : D t i 0 ≤ F d i 0 := by
    rw [h₀, F, C_zero]
    exact sub_le_sub (G_le c.hi i) le_rfl
  refine ⟨?_, by omega, ?_, by omega, ?_, fun _ => u⟩
  · rw [B_zero]; omega
  · intro hd
    have h := (G_le c.hi i).trans (C_top i (show d ≤ i by omega))
    rw [C_self] at h
    omega
  · intro hd
    have l : C (d - 1) i ≤ G t i := (G_cube _ _).symm.le.trans (rank_mono runs i c.lo)
    have hh := C_strict hi (show 0 + i < d - 1 by omega)
    rw [C_zero] at hh
    omega
/-- Equal indices. On reflection the other weight is d-i. -/
private theorem same_step (c : Cut d t) (hi : 0 < i) (p : Bounds (i - 1)) :
    Same i d t := by
  have u := B_pos (le_refl (i - 1))
  have v := B_pos (le_refl i)
  by_cases h : d < i
  · have z : D t i i = 0 := by rw [D, G_out c.hi h, H_out c.hi h, sub_self]
    constructor <;> omega
  have ht := reflect c hi (show i ≤ d by omega)
  rw [F_same, zero_sub] at ht
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    rcases lt_trichotomy (d - i) (i - 1) with lt | eq | gt
    · exact (p.down _ lt).trans (B_le lt.le le_rfl lt.le le_rfl)
    · rw [eq]
      exact p.diag_lower c.left (by omega)
    · exact p.low_middle gt c.left (by omega)
  · intro hd
    rw [ht, neg_neg]
    rcases lt_trichotomy (d - i) (i - 1) with lt | eq | gt
    · exact (p.high_sign lt c.left (by omega)).trans v.le
    · rw [eq]
      exact (p.diag _).trans (B_le le_rfl (by omega) (by omega) le_rfl)
    · exact (p.up _ gt).trans (B_le gt.le (by omega) (by omega) le_rfl)
  · intro hd
    rw [ht, neg_neg]
    rcases (show d - i ≤ i - 1 by omega).eq_or_lt with eq | lt
    · rw [eq]
      by_cases h₁ : i = 1
      · subst i
        simpa using v
      have e : B (i - 1 - 1) (i - 1 - 1) < B i i := by
        have u' : B (i - 1) (i - 1) < B i (i - 1) :=
          B_left_strict (by omega) le_rfl (by omega)
        exact lt_of_le_of_lt (B_le le_rfl (by omega) (by omega) le_rfl)
          (u'.trans_le (B_le (by omega) le_rfl (by omega) le_rfl))
      exact (p.diag _).trans_lt e
    · exact lt_of_le_of_lt (p.high_sign lt c.left (by omega)) v
lemma cancel_cut (hi : 0 < i) (hj : 0 < j) (hd : j ≤ d) :
    F d i j - F (d - 1) (i - 1) (d - j) = F (d - 1) i j := by
  have e := F_cancel (m := d - 1) hi hj (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e
  exact e

private theorem low_short (c : Cut d t) (hi : 0 < i) (h : i < j) (hd : d < i + j)
    (p : Bounds (i - 1)) : 0 ≤ D t i j ∧ (i < d → 0 < D t i j) := by
  by_cases hj : d < j
  · rw [D, H_out c.hi hj, sub_zero]
    refine ⟨rank_nonneg _ _ _, fun hm => ?_⟩
    have g : C (d - 1) i ≤ G t i := (G_cube _ _).symm.le.trans (rank_mono _ _ c.lo)
    exact lt_of_lt_of_le (C_pos (by omega)) g
  have jle : j ≤ d := by omega
  suffices 0 < D t i j from ⟨this.le, fun _ => this⟩
  rw [reflect c hi jle]
  rcases (show d - j ≤ i - 1 by omega).eq_or_lt with e | l
  · rw [e, F_edge h (by omega)]
    by_cases h₁ : i = 1
    · subst i
      rw [show 1 - 1 = (0 : ℕ) by rfl, diagonal_zero, sub_zero]
      exact B_pos (by omega)
    have b : B (i - 1) (i - 1) < B (j - 1) (i - 1) :=
      B_left_strict (by omega) le_rfl (by omega)
    apply sub_pos.mpr
    exact (p.diag _).trans_lt ((lt_of_le_of_lt
      (B_le le_rfl (by omega) (by omega) le_rfl) b).trans_le
        (B_le (by omega) le_rfl (by omega) (by omega)))
  · have v := p.high_end l c.left (by omega)
    have w := F_pos h (show i ≤ d - 1 by omega) (by omega)
    have eq := cancel_cut hi (by omega) jle
    omega

private theorem high_short (c : Cut d t) (h : j < i) (hd : d ≤ i + j)
    (p : Bounds (i - 1)) : D t i j ≤ 0 ∧ (i < d → d < i + j → D t i j < 0) := by
  rcases hd.eq_or_lt with eq | lt
  · have r := reflect c (show 0 < i by omega) (show j ≤ d by omega)
    rw [F_zero eq.symm, show d - j = i by omega] at r
    have := p.low_sign (show i - 1 < i by omega) c.left (by omega)
    omega
  by_cases hi : d ≤ i
  · refine ⟨?_, by omega⟩
    rw [D]
    rcases hi.eq_or_lt with rfl | e
    · have up := G_le c.hi d
      rw [C_self] at up
      have down : C (d - 1) j ≤ H t j := (H_cube _ _).symm.le.trans (rank_mono _ _ c.lo)
      have := C_pos (show j ≤ d - 1 by omega)
      omega
    rw [G_out c.hi e]
    exact sub_nonpos.mpr (rank_nonneg _ _ _)
  suffices D t i j < 0 from ⟨this.le, fun _ _ => this⟩
  have w := weight_order c.hi (show j ≤ i - 1 by omega) (by omega)
  suffices D t i (i - 1) < 0 by unfold D at *; omega
  rw [reflect c (by omega) (by omega)]
  have e : F d i (i - 1) = -B (i - 1) (d - (i - 1)) := by
    rw [F_swap]
    unfold B
    rw [Nat.add_sub_of_le (show i - 1 ≤ d by omega), Nat.sub_add_cancel (by omega : 1 ≤ i)]
  rw [e]
  rcases (show d - (i - 1) ≤ i - 1 by omega).eq_or_lt with eq | less
  · rw [eq]
    have := p.diag_lt c.left (by omega)
    omega
  · have := p.down_lt (2 ^ d - t) less (by omega)
    omega
/-- Bound the result of the second reflection. The free width m lets us
use the extra half-interval when the word starts with 11. -/
private theorem low_tail {r m : ℕ} (hi : 0 < i) (h : i < j) (hr : i - 1 ≤ r)
    (hm : i - 1 + r ≤ m) (hm' : m < j + r) (hy : y ≤ 2 ^ m)
    (p : Bounds (i - 1)) (q : Bounds (i - 2)) :
    -D y (i - 1) r ≤ F m r (i - 1) + B (j - 1) (i - 1) := by
  by_cases hi' : i = 1
  · subst i
    have := H_le hy r
    have hp : 0 ≤ G y 0 := rank_nonneg _ _ _
    simp only [D, F, Nat.sub_self, C_zero, B_zero]
    omega
  by_cases eq : i - 1 = r
  · subst r
    rw [F_same, zero_add]
    by_cases hsmall : y ≤ 2 ^ (2 * (i - 1))
    · exact (p.diag_lower hsmall le_rfl).trans (B_le le_rfl (by omega) le_rfl (by omega))
    have hp : 1 < y := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) (lt_of_not_ge hsmall)
    obtain ⟨e, he, c⟩ := depth hy hp
    have hf : 2 * (i - 1) < e := by
      by_contra! u
      exact hsmall (c.hi.trans (Nat.pow_le_pow_right (by decide) u))
    rw [reflect c (by omega) (by omega), F_same, zero_sub, neg_neg,
      show i - 1 - 1 = i - 2 by omega]
    exact (q.up _ (show i - 2 < e - (i - 1) by omega)).trans
      (B_le (by omega) (by omega) (by omega) (by omega))
  have n : 0 ≤ F m r (i - 1) := sub_nonneg.mpr (C_inner (by omega) hm)
  have b : 0 < B (j - 1) (i - 1) := B_pos (by omega)
  by_cases hy' : 1 < y
  · obtain ⟨e, he, c⟩ := depth hy hy'
    by_cases ht : e < i - 1 + r
    · have := p.low_sign (show i - 1 < r by omega) c.hi ht
      omega
    rw [reflect c (by omega) (by omega), F_swap, show i - 1 - 1 = i - 2 by omega]
    have a := F_tall (show i - 1 < r by omega) (by omega) he
    have u := q.up (2 ^ e - y) (show i - 2 < e - r by omega)
    have v : B (e - r) (i - 2) ≤ B (j - 1) (i - 1) :=
      B_le (by omega) (by omega) (by omega) (by omega)
    omega
  rw [small_cut (by omega) (by omega) (by omega)]
  omega

private lemma allowance (hi : 0 < i) (h : i < j) :
    B (j - 1) (i - 1) < B j i := by
  by_cases hi' : i = 1
  · subst i
    have q : B j 0 < B j 1 := B_right_strict (by omega) (by omega)
    simp only [Nat.sub_self, B_zero] at q ⊢
    exact q
  have z : B (j - 1) (i - 1) < B j (i - 1) := B_left_strict (by omega) (by omega) (by omega)
  exact z.trans_le (B_le (by omega) le_rfl (by omega) h.le)
private theorem low_long (c : Cut d t) (hi : 0 < i) (h : i < j)
    (hd : i + j ≤ d) (p : Bounds (i - 1)) (q : Bounds (i - 2)) :
    D t i j ≤ F (d - 1) i j + B (j - 1) (i - 1) := by
  have z := low_tail hi h (show i - 1 ≤ d - j by omega) (by omega) (by omega) c.left p q
  have eq := cancel_cut hi (by omega) (show j ≤ d by omega)
  rw [reflect c hi (by omega)]
  rw [F_swap (d - 1)] at z
  omega

private lemma B_difference (hi : 0 < i) (h : i < j) (hd : d = i + j + 1) :
    F (d - 1) (d - j) (i - 1) =
      F (d - 2) (d - j) (i - 1) + B j i := by
  have hs : d - 1 = j + i := by omega
  have hs' : d - 1 = d - 2 + 1 := by omega
  unfold F B
  unfold F
  rw [← hs, C_symm (show j + i = d - 1 by omega),
    C_symm (show j + 1 + (i - 1) = d - 1 by omega), hs',
    show d - j = i + 1 by omega, C_add,
    show C (d - 2 + 1) i = C (d - 2) (i - 1) + C (d - 2) i by
      simpa only [Nat.sub_add_cancel hi] using C_add (d - 2) (i - 1)]
  ring

private theorem low_last (c : Cut d t) (hi : 0 < i) (h : i < j) (hd : d = i + j + 1)
    (ht : 2 ^ d - t ≤ 2 ^ (d - 2)) (p : Bounds (i - 1)) (q : Bounds (i - 2)) :
    D t i j < 0 := by
  have z := low_tail hi h (show i - 1 ≤ d - j by omega) (by omega) (by omega) ht p q
  have eq := cancel_cut hi (by omega) (show j ≤ d by omega)
  rw [F_zero (by omega : i + j = d - 1), F_swap (d - 1), B_difference hi h hd] at eq
  rw [reflect c hi (by omega)]
  have := allowance hi h
  omega

private theorem low_upper (c : Cut d t) (hi : 0 < i) (h : i < j)
    (p : Bounds (i - 1)) (q : Bounds (i - 2)) :
    D t i j ≤ B (j - 1) i + B (j - 1) (i - 1) := by
  have b := B_pos (show i - 1 ≤ j - 1 by omega)
  by_cases hj : d < j
  · rw [D, H_out c.hi hj, sub_zero]
    have w := F_peak hi h (show d < i + j by omega)
    rw [F, C_vanish hj, sub_zero] at w
    exact (G_le c.hi i).trans (w.trans (le_add_of_nonneg_right b.le))
  by_cases hd : d < i + j
  · rw [reflect c hi (by omega)]
    have v := F_peak hi h hd
    rcases (show d - j ≤ i - 1 by omega).eq_or_lt with eq | l
    · rw [eq]
      by_cases he : d - 1 ≤ 2 * (i - 1)
      · have z := p.diag_lower c.left he
        have u : B (i - 1) (i - 1) ≤ B (j - 1) (i - 1) :=
          B_le le_rfl (by omega) le_rfl (by omega)
        omega
      have z := low_tail hi h (r := i - 1) (by omega) (by omega) (by omega) c.left p q
      rw [F_same] at z
      omega
    · have z := p.down (2 ^ d - t) l
      have u : B (i - 1) (d - j) ≤ B (j - 1) (i - 1) :=
        B_le l.le (by omega) l.le (by omega)
      omega
  have u := low_long c hi h (by omega) p q
  by_cases he : d - 1 < i + j
  · have w := F_peak hi h he
    omega
  have v : F (d - 1) i j ≤ 0 := sub_nonpos.mpr (C_inner h.le (by omega))
  have w := B_pos (show i ≤ j - 1 by omega)
  omega
private theorem low_step (c : Cut d t) (hi : 0 < i) (h : i < j)
    (p : Bounds (i - 1)) (q : Bounds (i - 2)) : Low i j d t := by
  have u := low_upper c hi h p q
  have u' : B (j - 1) i + B j (i - 1) = B j i := by
    simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel (show 1 ≤ j by omega)] using
      (B_step (j - 1) (i - 1)).symm
  have v : B (j - 1) (i - 1) ≤ B (j - 1) i := B_le (by omega) le_rfl (by omega) (by omega)
  have w : B (j - 1) (i - 1) ≤ B j (i - 1) := B_le (by omega) (by omega) le_rfl (by omega)
  refine ⟨by omega, by omega, fun hd => (low_short c hi h hd p).1,
    fun lt hd => (low_short c hi h hd p).2 lt, ?_, ?_, ?_⟩
  · intro hd
    rcases hd.eq_or_lt with e | lt
    · rw [reflect c hi (by omega), F_zero e.symm, zero_sub, neg_neg,
        show d - j = i by omega]
      exact (p.up _ (show i - 1 < i by omega)).trans
        (B_le (by omega) le_rfl (by omega) le_rfl)
    exact (neg_nonpos.mpr (low_short c hi h lt p).1).trans (B_pos le_rfl).le
  · intro _ hd
    have t₁ := low_long c hi h (by omega) p q
    have t₂ := F_gap h (show j + i + 1 ≤ d - 1 by omega)
    have t₃ := allowance hi h
    have t₄ : B j i ≤ B (d - 1 - i - 1) (i + 1) :=
      B_le h.le (by omega) (by omega) (by omega)
    rw [F_swap] at t₂
    omega
  · exact fun _ hd ht => low_last c hi h hd ht p q
/-! A second reflection in the high-index case produces a remainder.
For small widths it must fit below the next entry of the ballot triangle.
For large widths it must be smaller than the leading binomial gap. -/

private structure Remainder (i j r : ℕ) (z : ℤ) : Prop where
  small : r ≤ i + 1 → z ≤ B i (j - 1)
  strict : r ≤ i + 1 → 2 ≤ j → z < B i (j - 1)
  large : i + 2 ≤ r → z < B (r - 2) (j + 1)

private lemma Remainder.le {u v : ℤ} {r : ℕ} (a : Remainder i j r v) (h : u ≤ v) :
    Remainder i j r u :=
  ⟨fun s => h.trans (a.small s), fun s b => h.trans_lt (a.strict s b),
    fun s => h.trans_lt (a.large s)⟩

private lemma basic_remainder (h : j < i) (hj : 0 < j) (r : ℕ) :
    Remainder i j r (B (i - 2) (j - 1)) := by
  constructor
  · intro _
    exact B_le (by omega) (by omega) le_rfl (by omega)
  · intro _ _
    exact B_left_strict (by omega) (by omega) (by omega)
  · intro hr
    exact lt_of_le_of_lt (B_le (by omega) (by omega) le_rfl (show j - 1 ≤ r - 2 by omega))
      ((B_right_strict (by omega : j - 1 < j) (by omega)).trans_le (B_right (by omega)))

private lemma high_error {r u : ℕ} (h : j < i) (hj : 0 < j) (hu : u ≤ j - 1)
    (hdepth : e ≤ r + j - 2) (hz : x ≤ 2 ^ e)
    (q : Bounds (i - 2)) (q' : Bounds (i - 3)) :
    Remainder i j r (-D x (i - 2) u) := by
  have base := basic_remainder h hj r
  rcases (show u ≤ i - 2 by omega).eq_or_lt with eq | lt
  · rw [eq]
    by_cases hx : x ≤ 2 ^ (2 * (i - 2))
    · exact base.le ((q.diag_lower hx le_rfl).trans
        (B_le le_rfl le_rfl (by omega) (by omega)))
    by_cases h₀ : i - 2 = 0
    · rw [h₀, diagonal_zero, neg_zero]
      exact base.le (B_pos (by omega)).le
    have h₁ : 1 < x := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) (lt_of_not_ge hx)
    obtain ⟨f, hf, c⟩ := depth hz h₁
    have hf' : 2 * (i - 2) < f := by
      by_contra! v
      exact hx (c.hi.trans (Nat.pow_le_pow_right (by decide) v))
    rw [reflect c (by omega) (by omega), F_same, zero_sub, neg_neg,
      show i - 2 - 1 = i - 3 by omega]
    have lt : i - 3 < f - (i - 2) := by omega
    have early (hr : r ≤ i + 1) :
        D (2 ^ f - x) (i - 3) (f - (i - 2)) < B i (j - 1) := by
      refine (q'.up _ lt).trans_lt ?_
      exact lt_of_le_of_lt (B_le lt.le (by omega : f - (i - 2) ≤ i) le_rfl (by omega))
        (B_right_strict (by omega) (by omega))
    refine ⟨fun hr => (early hr).le, fun hr _ => early hr, ?_⟩
    intro hr
    have upper := q'.twice (2 ^ f - x) lt
    have mono : B (f - (i - 2) - 1) (i - 3) ≤ B (r - 2) (j - 2) :=
      B_le (by omega) (by omega) (by omega) (by omega)
    have twice := B_double (show j - 2 + 3 ≤ r - 2 by omega)
    rw [show j - 2 + 3 = j + 1 by omega] at twice
    omega
  exact base.le ((q.down _ lt).trans (B_le lt.le le_rfl hu (by omega)))
private theorem high_remainder (c : Cut d t) (h : j < i) (hj : 0 < j)
    (hd : i + j - 1 ≤ d) (q : Bounds (i - 2)) (q' : Bounds (i - 3)) :
    Remainder i j (d - j) (-D t i j - F (d - 1) j i) := by
  have r : i - 1 ≤ d - j := by omega
  have m : d - 1 < i - 1 + (d - j) := by omega
  rw [reflect c (by omega) (by omega), F_swap (d - 1), ← cancel_cut (by omega) hj (by omega),
    show -(F d i j - D (2 ^ d - t) (i - 1) (d - j)) -
      -(F d i j - F (d - 1) (i - 1) (d - j)) =
      D (2 ^ d - t) (i - 1) (d - j) - F (d - 1) (i - 1) (d - j) by ring]
  have n := F_nonneg r m.le
  have z := (basic_remainder h hj (d - j)).le (B_pos (by omega)).le
  by_cases ht : 1 < 2 ^ d - t
  · obtain ⟨e, he, cut⟩ := depth c.left ht
    have mono := F_rise (by omega) r he m
    by_cases h' : e < d - j
    · apply z.le
      rw [D, H_out cut.hi h', sub_zero]
      rw [F, C_vanish h'] at mono
      have := G_le cut.hi (i - 1)
      omega
    rw [reflect cut (by omega) (by omega), show i - 1 - 1 = i - 2 by omega]
    apply (high_error (r := d - j) h hj (show e - (d - j) ≤ j - 1 by omega)
      (by omega) cut.left q q').le
    omega
  rw [small_cut (by omega) (by omega) (by omega)]
  exact z.le (by omega)

private theorem high_floor (c : Cut d t) (h : j < i) (hj : 0 < j)
    (p : Bounds (i - 1)) (q : Bounds (i - 2)) (q' : Bounds (i - 3)) :
    -D t i j ≤ B i j ∧ (2 ≤ j → -D t i j < B i j) ∧
      (i + j + 2 ≤ d → 0 < D t i j) := by
  have b := B_pos (show j - 1 ≤ i by omega)
  have pas : B i j = B (i - 1) j + B i (j - 1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega), Nat.sub_add_cancel hj] using
      B_step (i - 1) (j - 1)
  by_cases hd : d < i + j - 1
  · have aux : -D t i j ≤ B (i - 1) j := by
      by_cases l : d < j
      · rw [D, H_out c.hi l, G_out c.hi (by omega), sub_self, neg_zero]
        exact (B_pos (by omega)).le
      rw [reflect c (by omega) (by omega), F_swap]
      have := p.high_sign (show d - j < i - 1 by omega) c.left (by omega)
      have v := F_peak hj h (show d < j + i by omega)
      omega
    omega
  have u := high_remainder c h hj (by omega) q q'
  by_cases w : d ≤ i + j + 1
  · have a := u.small (by omega)
    have l : F (d - 1) j i ≤ B (i - 1) j := by
      rcases (show d - 1 ≤ j + i by omega).eq_or_lt with eq | lt
      · rw [F_zero eq.symm]
        exact (B_pos (by omega)).le
      exact F_peak hj h lt
    refine ⟨by omega, fun hj' => ?_, by omega⟩
    have := u.strict (by omega) hj'
    omega
  have g := F_gap h (show i + j + 1 ≤ d - 1 by omega)
  rw [F_swap, show d - 1 - j - 1 = d - j - 2 by omega] at g
  have l := u.large (by omega)
  have := B_pos h.le
  omega
private theorem high_step (c : Cut d t) (h : j < i)
    (p : Bounds (i - 1)) (q : Bounds (i - 2)) (q' : Bounds (i - 3)) : High i j d t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact high_zero c h
  obtain ⟨lb, sl, far⟩ := high_floor c h hj p q q'
  refine ⟨lb, sl, fun hd => (high_short c h hd p).1,
    fun l u => (high_short c h u.le p).2 l u, far, ?_⟩
  intro hd
  rw [reflect c (by omega) (by omega)]
  exact sub_le_self _ (p.low_sign (by omega) c.left (by omega))

/-- The simultaneous induction uses at most the preceding three indices. -/
theorem separation (i : ℕ) : Bounds i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact zero_index
    have p := ih (i - 1) (by omega)
    have q := ih (i - 2) (by omega)
    have q' := ih (i - 3) (by omega)
    exact ⟨fun c h => low_step c hi h p q, fun c h => high_step c h p q q',
      fun c => same_step c hi p⟩

end BinaryRanks
