import RankSeparation

/-!
# Classifying ties by deleting the leading run

For the word x itself, both ranks count x when we extend the prefix
one more step. The difference therefore reflects without a boundary term.
-/

namespace BinaryRanks

variable {d x i j : ℕ}

structure Word (d x : ℕ) : Prop extends Cut d x where
  lt : x < 2 ^ d

def bar (d x : ℕ) := 2 ^ d - 1 - x

def tie (x : ℕ) := D x (runs x) (weight x) = 0

theorem word_depth (hu : x < 2 ^ d) (hx : 0 < x) : ∃ e ≤ d, Word e x := by
  induction d with
  | zero => simp at hu; omega
  | succ d ih =>
    by_cases h : 2 ^ d ≤ x
    · exact ⟨d+1, le_rfl, ⟨⟨by omega, h, hu.le⟩, hu⟩⟩
    obtain ⟨e, he, w⟩ := ih (by omega)
    exact ⟨e, by omega, w⟩

theorem word_exists (hx : 0 < x) : ∃ d, Word d x := by
  obtain ⟨e, _, w⟩ := word_depth Nat.lt_two_pow_self hx
  exact ⟨e, w⟩

theorem Word.bar_add (h : Word d x) : bar d x + 1 = 2 ^ d - x := by
  have := h.lt
  unfold bar
  omega

theorem Word.bar_lt (h : Word d x) : bar d x < 2 ^ (d - 1) := by
  have := h.left
  rw [← h.bar_add] at this
  exact this

theorem Word.flip (h : Word d x) :
    runs x = runs (bar d x) + 1 ∧ weight x + weight (bar d x) = d := by
  have hd := h.pos
  have ht := h.lt
  have e := BinaryRanks.flip h.lo
    (show x + bar d x + 1 = 2 ^ (d - 1 + 1) by
      rw [Nat.sub_add_cancel hd]
      unfold bar
      omega)
  rwa [Nat.sub_add_cancel hd] at e

theorem Word.ranks (h : Word d x) :
    D x (runs x) (weight x) = F d (runs x) (weight x) -
      D (bar d x) (runs (bar d x)) (weight (bar d x)) := by
  obtain ⟨r, w⟩ := h.flip
  rw [reflect h.toCut (by omega) (by omega), ← h.bar_add,
    show runs x - 1 = runs (bar d x) by omega,
    show d - weight x = weight (bar d x) by omega]
  unfold D G H
  rw [rank_succ, rank_succ, if_pos rfl, if_pos rfl]
  ring

lemma max_runs (h : Word d x) (eq : runs x = d) (lt : weight x < runs x) :
    D x (runs x) (weight x) < 0 := by
  have r := G_le (show x + 1 ≤ 2 ^ d from h.lt) (runs x)
  rw [G, rank_succ, if_pos rfl, eq, C_self] at r
  have w : C (d - 1) (weight x) ≤ H x (weight x) :=
    (H_cube _ _).symm.le.trans (rank_mono _ _ h.lo)
  have := C_pos (show weight x ≤ d - 1 by omega)
  rw [D, G, eq]
  omega
private lemma off_diagonal (h : Word d x) (ht : tie x) (hne : runs x ≠ weight x) :
    d = runs x + weight x ∨ d = runs x + weight x + 1 := by
  have c := h.toCut
  obtain ⟨ri, wj⟩ := size h.lt
  have p := runs_pos c.positive
  unfold tie at ht
  rcases lt_or_gt_of_ne hne with l | r
  · have b := (separation _).low c l
    have n := b.strict (by omega)
    have f := b.far p
    omega
  · have b := (separation _).high c r
    have lt : runs x < d := ri.lt_of_ne (fun e => (max_runs h e r).ne ht)
    have n := b.strict lt
    have f := b.far
    omega

/-- In the last possible low-index case x starts with 10. The first
two reflections have the same binomial term and cancel. -/
private lemma two_steps (h : Word d x) (ht : tie x) (hl : runs x < weight x)
    (e : d = runs x + weight x + 1) :
    ∃ z < 2 ^ (d - 1), tie z ∧ runs z < weight z := by
  have i := runs_pos h.toCut.positive
  have j := weight_pos h.toCut.positive
  have b := (separation _).low h.toCut hl
  have hy : Word (d - 1) (bar d x) := by
    have n : ¬2 ^ d - x ≤ 2 ^ (d - 2) := fun hu => (b.last i e hu).ne ht
    rw [← h.bar_add] at n
    refine ⟨⟨by omega, ?_, h.bar_lt.le⟩, h.bar_lt⟩
    rw [show d - 1 - 1 = d - 2 by omega]
    omega
  let z := bar (d - 1) (bar d x)
  have hz : z < 2 ^ (d - 1) :=
    hy.bar_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  obtain ⟨rx, wx⟩ := h.flip
  obtain ⟨ry, wy⟩ := hy.flip
  refine ⟨z, hz, ?_, by dsimp [z]; omega⟩
  have a := cancel_cut i j (show weight x ≤ d by omega)
  rw [F_zero (by omega : runs x + weight x = d - 1),
    show runs x - 1 = runs (bar d x) by omega,
    show d - weight x = weight (bar d x) by omega] at a
  unfold tie at ht ⊢
  rw [h.ranks, hy.ranks] at ht
  dsimp [z]
  omega

/-- Every tied word has at least as many runs as ones. When they differ
the length is forced. This stronger statement survives descent. -/
theorem shape (h : Word d x) (ht : tie x) :
    weight x ≤ runs x ∧ (weight x ≠ runs x → d = runs x + weight x + 1) := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    have hd := h.pos
    have shorter (z : ℕ) (hz : z < 2 ^ (d - 1)) (tz : tie z) : weight z ≤ runs z := by
      rcases Nat.eq_zero_or_pos z with rfl | pos
      · simp
      obtain ⟨m, le, w⟩ := word_depth hz pos
      exact (ih m (by omega) w tz).1
    by_cases eq : runs x = weight x
    · exact ⟨eq.ge, fun e => (e eq.symm).elim⟩
    rcases off_diagonal h ht eq with mid | last
    · have ty : tie (bar d x) := by
        unfold tie at ht ⊢
        rw [h.ranks, F_zero mid.symm] at ht
        omega
      have := shorter _ h.bar_lt ty
      have := h.flip
      omega
    refine ⟨le_of_not_gt (fun l => ?_), fun _ => last⟩
    obtain ⟨z, hz, tz, lz⟩ := two_steps h ht l last
    exact lz.not_ge (shorter z hz tz)

theorem diagonal (h : Word d x) (ht : tie x) (eq : runs x = weight x) :
    d + 1 = 2 * runs x ∧ tie (bar d x) ∧ runs (bar d x) = weight (bar d x) := by
  have ty : tie (bar d x) := by
    unfold tie at ht ⊢
    rw [h.ranks, show F d (runs x) (weight x) = 0 by rw [eq, F_same]] at ht
    omega
  have hd := h.pos
  have f := h.flip
  rcases Nat.eq_zero_or_pos (bar d x) with z | p
  · rw [z, runs_zero, weight_zero] at f
    exact ⟨by omega, ty, by simp [z]⟩
  obtain ⟨e, le, w⟩ := word_depth h.bar_lt p
  have a := (shape w ty).2
  exact ⟨by omega, ty, by omega⟩
/-- A037481. Append 1 and 2 alternately in base four. -/
def alternating : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * alternating k + (1 + k % 2)

theorem alternate_sum (k : ℕ) :
    alternating (k + 1) + alternating k + 1 = 2 ^ (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [alternating, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      pow_add, ← ih]
    have aux : alternating (k + 1) = 4 * alternating k + (1 + k % 2) := by rw [alternating]
    norm_num
    omega

theorem alternate_small (k : ℕ) : alternating k < 2 ^ (2 * k) := by
  cases k with
  | zero => decide
  | succ k =>
    have := alternate_sum k
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    omega

theorem alternate_word (k : ℕ) : Word (2 * k + 1) (alternating (k + 1)) := by
  have a := alternate_small k
  have b := alternate_sum k
  rw [pow_succ] at b
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · rw [pow_succ]
    omega
  · rw [pow_succ]
    omega

theorem alternate_bar (k : ℕ) : bar (2 * k + 1) (alternating (k + 1)) = alternating k := by
  unfold bar
  rw [← alternate_sum k]
  omega

theorem alternating_tie (k : ℕ) :
    tie (alternating k) ∧ runs (alternating k) = k ∧ weight (alternating k) = k := by
  induction k with
  | zero => simp [alternating, tie]
  | succ k ih =>
    have b := (alternate_word k).flip
    have e := (alternate_word k).ranks
    rw [alternate_bar] at b e
    obtain ⟨t, r, w⟩ := ih
    have r' : runs (alternating (k + 1)) = k + 1 := by omega
    have w' : weight (alternating (k + 1)) = k + 1 := by omega
    refine ⟨?_, r', w'⟩
    unfold tie at t ⊢
    rw [e, r', w', F_same, t, sub_zero]

theorem only_alternating (x : ℕ) (ht : tie x) (eq : runs x = weight x) :
    x = alternating (runs x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · simp [alternating]
    obtain ⟨d, w⟩ := word_exists pos
    obtain ⟨size', t, e⟩ := diagonal w ht eq
    have u := ih (bar d x) (w.bar_lt.trans_le w.lo) t e
    have g := w.flip.1
    have h₁ := alternate_sum (runs (bar d x))
    rw [show 2 * runs (bar d x) + 1 = d by omega, ← g, ← u] at h₁
    have h₂ := w.bar_add
    have h₃ := w.lt
    omega

end BinaryRanks
