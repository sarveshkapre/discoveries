import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Asymptotics of Paul Tek's triangle, OEIS A185290

Use coordinates (r,k) = (row − column, column − 1). Each column is
infinite and the two parents of a noninitial entry are adjacent.
-/

namespace GreedyTriangle

open Finset Filter Topology

/-- In one-based row and column notation, T r k represents T(r+k+1,k+1).
The last two clauses say that every eligible smaller choice was already used. -/
structure Greedy (T : ℕ → ℕ → ℕ) : Prop where
  pos (r k : ℕ) : 0 < T r k
  unique {r k s j : ℕ} : T r k = T s j → r = s ∧ k = j
  sum_le (r k : ℕ) : T r k + T (r + 1) k ≤ T r (k + 1)
  first {r m : ℕ} : 0 < m → m < T r 0 → ∃ i j, i + j < r ∧ T i j = m
  skip {r k m : ℕ} : T r k + T (r + 1) k ≤ m → m < T r (k + 1) →
    ∃ i j, (i + j < r + k + 1 ∨ i + j = r + k + 1 ∧ j < k + 1) ∧ T i j = m

namespace Greedy

variable {T : ℕ → ℕ → ℕ} (h : Greedy T)
include h

theorem column (k : ℕ) : StrictMono (fun r => T r k) := by
  induction k with
  | zero =>
    apply strictMono_nat_of_lt_succ
    intro r
    change T r 0 < T (r + 1) 0
    by_contra! he
    rcases he.eq_or_lt with e | e
    · have := h.unique e
      omega
    obtain ⟨i, j, hi, ht⟩ := h.first (h.pos _ _) e
    have := h.unique ht
    omega
  | succ k ih =>
    apply strictMono_nat_of_lt_succ
    intro r
    change T r (k + 1) < T (r + 1) (k + 1)
    by_contra! he
    rcases he.eq_or_lt with e | e
    · have := h.unique e
      omega
    have hb := h.sum_le (r + 1) k
    have hl : T r k < T (r + 1 + 1) k := ih (by omega : r < r + 1 + 1)
    obtain ⟨i, j, hi, ht⟩ := h.skip (by omega : T r k + T (r + 1) k ≤ _) e
    have := h.unique ht
    omega

private lemma row_lower (r k : ℕ) : T (r + k) 0 + k ≤ T r k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hl := ih (r + 1)
    rw [show r + 1 + k = r + (k + 1) by omega] at hl
    have := h.sum_le r k
    have hp := h.pos r k
    omega

theorem growing (r k : ℕ) : r + k < T r k := by
  have hf : r + k < T (r + k) 0 := by
    generalize r + k = n
    induction n with
    | zero => exact h.pos _ _
    | succ n ih =>
      have := (h.column 0) (Nat.lt_succ_self n)
      exact Nat.lt_of_le_of_lt ih this
  exact hf.trans_le ((Nat.le_add_right ..).trans (h.row_lower r k))

theorem covers (x : ℕ) (hx : 0 < x) : ∃ i j, T i j = x := by
  obtain ⟨i, j, _, he⟩ := h.first hx (by simpa using h.growing x 0)
  exact ⟨i, j, he⟩

theorem doubling (r k : ℕ) : 2 * T r k < T r (k + 1) := by
  have hl : T r k < T (r + 1) k := h.column k (Nat.lt_succ_self r)
  have := h.sum_le r k
  omega

private lemma wide (k : ℕ) : 2 ^ k ≤ T 0 k := by
  induction k with
  | zero => exact h.pos 0 0
  | succ k ih =>
    have := h.doubling 0 k
    rw [pow_succ]
    omega

/-- A first-column value at or above the threshold is an upper bound.
It cannot have been used when this child was assigned. -/
theorem barrier {r k m : ℕ} (hs : T r k + T (r + 1) k ≤ T m 0) :
    T r (k + 1) < T m 0 := by
  have hb := h.row_lower (r + 1) k
  have hp := h.pos r k
  have hrow : r + 1 + k < m :=
    (h.column 0).lt_iff_lt.mp (by change T (r + 1 + k) 0 < T m 0; omega)
  by_contra! he
  rcases he.eq_or_lt with e | e
  · have := h.unique e
    omega
  obtain ⟨i, j, hi, ht⟩ := h.skip hs e
  have := h.unique ht
  omega

omit h in
private def low (T : ℕ → ℕ → ℕ) (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range x) ×ˢ (range x)).filter fun z => T z.1 z.2 ≤ x

private lemma low_iff {x : ℕ} (z : ℕ × ℕ) : z ∈ low T x ↔ T z.1 z.2 ≤ x := by
  have := h.growing z.1 z.2
  simp only [low, mem_filter, mem_product, mem_range]
  omega

private lemma low_card (x : ℕ) : (low T x).card = x := by
  have hc : (Icc 1 x).card = x := by simp
  refine Eq.trans ?_ hc
  refine card_bij (fun z _ => T z.1 z.2) ?_ ?_ ?_
  · exact fun z hz => mem_Icc.mpr ⟨h.pos _ _, (h.low_iff z).mp hz⟩
  · intro z _ w _ e
    exact Prod.ext (h.unique e).1 (h.unique e).2
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_Icc.mp hy
    obtain ⟨i, j, he⟩ := h.covers y ha
    exact ⟨(i, j), (h.low_iff _).mpr (he.trans_le hb), he⟩

omit h in
private def later (T : ℕ → ℕ → ℕ) (x : ℕ) :=
  (low T x).filter fun z => z.2 ≠ 0

private lemma first_count (n : ℕ) :
    n + (later T (T n 0 - 1)).card = T n 0 - 1 := by
  let l := low T (T n 0 - 1)
  have hc : (l.filter (fun z => z.2 = 0)).card = n := by
    refine Eq.trans ?_ (card_range n)
    refine card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      have hh := (h.low_iff z).mp hz
      rw [he] at hh
      have := h.pos n 0
      exact mem_range.mpr ((h.column 0).lt_iff_lt.mp (by change T z.1 0 < T n 0; omega))
    · intro z hz t ht e
      exact Prod.ext e ((mem_filter.mp hz).2.trans (mem_filter.mp ht).2.symm)
    · intro i hi
      have he : T i 0 < T n 0 := h.column 0 (mem_range.mp hi)
      refine ⟨(i, 0), mem_filter.mpr ⟨(h.low_iff _).mpr ?_, rfl⟩, rfl⟩
      change T i 0 ≤ T n 0 - 1
      omega
  have he := card_filter_add_card_filter_not (s := l) (fun z => z.2 = 0)
  rw [hc, h.low_card] at he
  exact he

/-- Each later-column entry has a distinct smaller parent below half. -/
private lemma later_upper (x : ℕ) : (later T x).card ≤ x / 2 := by
  refine le_trans ?_ (h.low_card (x / 2)).le
  refine card_le_card_of_injOn (fun z => (z.1, z.2 - 1)) ?_ ?_
  · intro z hz
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hz
    have h₃ := (h.low_iff z).mp h₁
    have h₄ := h.doubling z.1 (z.2 - 1)
    rw [Nat.sub_add_cancel (by omega)] at h₄
    apply (h.low_iff _).mpr
    change T z.1 (z.2 - 1) ≤ x / 2
    omega
  · intro z hz t ht e
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp ht).2
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj e
    exact Prod.ext h₃ (by omega)

private lemma diagonal (x : ℕ) :
    ((low T x).filter fun z => z.1 = 0).card ≤ Nat.log 2 x + 1 := by
  refine le_trans ?_ (card_range (Nat.log 2 x + 1)).le
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    have hb := (h.low_iff z).mp hz
    rw [he] at hb
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) ((h.wide z.2).trans hb)))
  · intro z hz t ht e
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp ht).2.symm) e

/-- In the other direction, every small entry except a diagonal one is
the larger parent of a distinct child below the first-column cutoff. -/
private lemma later_lower (n : ℕ) (x : ℕ) (hx : 2 * x ≤ T n 0) :
    x ≤ Nat.log 2 x + 1 + (later T (T n 0 - 1)).card := by
  have hc := card_filter_add_card_filter_not (s := low T x) (fun z => z.1 = 0)
  rw [h.low_card] at hc
  refine le_trans hc.ge (Nat.add_le_add (h.diagonal x) ?_)
  refine card_le_card_of_injOn (fun z => (z.1 - 1, z.2 + 1)) ?_ ?_
  · intro z hz
    obtain ⟨hl, he⟩ := mem_filter.mp hz
    have hl' := (h.low_iff z).mp hl
    have hs : T (z.1 - 1) z.2 < T z.1 z.2 := h.column z.2 (by omega : z.1 - 1 < z.1)
    have hb : T (z.1 - 1) z.2 + T (z.1 - 1 + 1) z.2 ≤ T n 0 := by
      rw [Nat.sub_add_cancel (by omega)]
      omega
    have ht := h.barrier hb
    refine mem_filter.mpr ⟨(h.low_iff _).mpr ?_, Nat.succ_ne_zero _⟩
    change T (z.1 - 1) (z.2 + 1) ≤ T n 0 - 1
    omega
  · intro z hz t ht e
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp ht).2
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj e
    exact Prod.ext (by omega) (by omega)

/-- The leading column is within a logarithmic error of twice its index. -/
theorem leading (n : ℕ) :
    T n 0 ≤ 2 * n + 1 ∧ 2 * n ≤ T n 0 + 2 * Nat.log 2 (T n 0) + 1 := by
  have hp := h.pos n 0
  have he := h.first_count n
  have hu := h.later_upper (T n 0 - 1)
  have hl := h.later_lower n (T n 0 / 2) (by omega)
  have hlog := Nat.log_mono_right (b := 2) (Nat.div_le_self (T n 0) 2)
  omega

/-- First-column entries bound every jump over already used numbers. -/
theorem overshoot (r k : ℕ) :
    let s := T r k + T (r + 1) k
    T r (k + 1) ≤ s + 2 * Nat.log 2 s + 3 := by
  intro s
  have hex : ∃ i, s ≤ T i 0 := ⟨s, by have := h.growing s 0; omega⟩
  let m := Nat.find hex
  have hm : s ≤ T m 0 := Nat.find_spec hex
  have ht : T r (k + 1) < T m 0 := h.barrier hm
  have hu := (h.leading m).1
  by_cases e : m = 0
  · omega
  have h₁ : T (m - 1) 0 < s := lt_of_not_ge (Nat.find_min hex (by change m - 1 < m; omega))
  have h₂ := (h.leading (m - 1)).2
  have h₃ := Nat.log_mono_right (b := 2) h₁.le
  omega

omit h in
private lemma scaled_log {x n a : ℕ} (hx : 0 < x) (hb : x ≤ 2 ^ a * n) :
    Nat.log 2 x ≤ a + Nat.log 2 n := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hu := Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 2 ^ a)
  rw [← pow_add] at hu
  have := Nat.log_lt_of_lt_pow hx.ne' (hb.trans_lt hu)
  omega

private lemma coarse (n r k : ℕ) (hr : r + k < n) :
    T r k ≤ 2 ^ (4 * k + 1) * n := by
  induction k generalizing r with
  | zero =>
    have := (h.leading r).1
    norm_num
    omega
  | succ k ih =>
    have hl := ih r (by omega)
    have hu := ih (r + 1) (by omega)
    have he := h.overshoot r k
    have hs := Nat.log_le_self 2 (T r k + T (r + 1) k)
    have hp := h.pos r k
    dsimp only at he
    rw [show 4 * (k + 1) + 1 = 4 * k + 1 + 4 by omega, pow_add, Nat.mul_right_comm]
    omega

/-- The comparison is uniform over all columns and all rows up to n.
The subtracted linear correction in the upper estimate absorbs the
accumulated greedy overshoots at earlier levels. -/
theorem uniform (n r k : ℕ) (hr : r + k < n) :
    2 ^ k * (2 * r + k) ≤ T r k + 2 ^ k * (2 * Nat.log 2 n + 3) ∧
    T r k + (8 * k + 2 * Nat.log 2 n + 15) ≤
      2 ^ k * (2 * r + k + 2 * Nat.log 2 n + 16) := by
  induction k generalizing r with
  | zero =>
    obtain ⟨hu, hl⟩ := h.leading r
    have := scaled_log (h.pos r 0) (h.coarse n r 0 hr)
    simp only [pow_zero, one_mul, Nat.mul_zero, zero_add, Nat.add_zero] at *
    omega
  | succ k ih =>
    obtain ⟨l₁, u₁⟩ := ih r (by omega)
    obtain ⟨l₂, u₂⟩ := ih (r + 1) (by omega)
    have hs : T r k + T (r + 1) k ≤ 2 ^ (4 * k + 2) * n := by
      have := h.coarse n r k (by omega)
      have h' := h.coarse n (r + 1) k (by omega)
      rw [pow_succ 2 (4 * k + 1), Nat.mul_right_comm]
      omega
    have hp := h.pos r k
    have hj := scaled_log (show 0 < T r k + T (r + 1) k by omega) hs
    have ht := h.overshoot r k
    dsimp only at ht
    rw [pow_succ]
    constructor
    · linarith only [l₁, l₂, h.sum_le r k]
    · linarith only [u₁, u₂, ht, hj]

end Greedy

abbrev Cell := ℕ × ℕ

/-- Read by rows, from the first column to the diagonal. -/
def rank (z : Cell) := (z.1 + z.2) ^ 2 + z.2

private lemma earlier (i j r k : ℕ) : rank (i, j) < rank (r, k) ↔
    i + j < r + k ∨ i + j = r + k ∧ j < k := by
  simp only [rank]
  rcases lt_trichotomy (i + j) (r + k) with h | h | h
  · have he : (i + j + 1) ^ 2 ≤ (r + k) ^ 2 := Nat.pow_le_pow_left h 2
    exact iff_of_true (by nlinarith) (Or.inl h)
  · rw [h]
    omega
  · have he : (r + k + 1) ^ 2 ≤ (i + j) ^ 2 := Nat.pow_le_pow_left h 2
    exact iff_of_false (by nlinarith) (by omega)

private def legal (f : Cell → ℕ) (z : Cell) (m : ℕ) : Prop :=
  0 < m ∧ (∀ k, z.2 = k + 1 → f (z.1, k) + f (z.1 + 1, k) ≤ m) ∧
    ∀ w, rank w < rank z → f w ≠ m

private lemma available (f : Cell → ℕ) (z : Cell) : ∃ m, legal f z m := by
  let n := z.1 + z.2 + 1
  let M := (range n ×ˢ range n).sup f
  have small (i j : ℕ) (hs : i + j < n) : f (i, j) ≤ M :=
    le_sup (f := f) (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)
  refine ⟨M + M + 1, by omega, ?_, ?_⟩
  · intro k he
    have hl := small z.1 k (by unfold n; omega)
    have hr := small (z.1 + 1) k (by unfold n; omega)
    omega
  · rintro ⟨i, j⟩ hw
    have ht := (earlier i j z.1 z.2).mp hw
    have := small i j (by unfold n; omega)
    omega

private lemma agree {f g : Cell → ℕ} {z : Cell}
    (h : ∀ w, rank w < rank z → f w = g w) (m : ℕ) :
    legal f z m ↔ legal g z m := by
  unfold legal
  have hl (k : ℕ) (hk : z.2 = k + 1) : f (z.1, k) = g (z.1, k) :=
    h _ ((earlier _ _ z.1 z.2).mpr (by omega))
  have hr (k : ℕ) (hk : z.2 = k + 1) : f (z.1 + 1, k) = g (z.1 + 1, k) :=
    h _ ((earlier _ _ z.1 z.2).mpr (by omega))
  constructor
  · rintro ⟨hp, hb, hu⟩
    exact ⟨hp, fun k hk => by rw [← hl k hk, ← hr k hk]; exact hb k hk,
      fun w hw => by rw [← h w hw]; exact hu w hw⟩
  · rintro ⟨hp, hb, hu⟩
    exact ⟨hp, fun k hk => by rw [hl k hk, hr k hk]; exact hb k hk,
      fun w hw => by rw [h w hw]; exact hu w hw⟩

open scoped Classical in
private noncomputable def select (z : Cell) (prev : ∀ w, rank w < rank z → ℕ) :=
  Nat.find (available (fun w => if h : rank w < rank z then prev w h else 0) z)

private noncomputable def fill : Cell → ℕ :=
  (measure rank).wf.fix (C := fun _ => ℕ) select

private lemma choice (z : Cell) : IsLeast {m | legal fill z m} (fill z) := by
  classical
  let f := fun w => if rank w < rank z then fill w else 0
  have eq : fill z = Nat.find (available f z) := by
    unfold fill
    rw [WellFounded.fix_eq]
    rfl
  have e : ∀ m, legal fill z m ↔ legal f z m :=
    agree (fun w hw => by simp [f, hw])
  rw [eq]
  exact ⟨(e _).mpr (Nat.find_spec _), fun m hm => Nat.find_min' _ ((e m).mp hm)⟩

/-- The actual triangle built by least unused choices. -/
noncomputable def triangle (r k : ℕ) := fill (r, k)

theorem greedy : Greedy triangle where
  pos r k := (choice (r, k)).1.1
  unique := by
    intro r k s j e
    rcases lt_trichotomy (rank (r, k)) (rank (s, j)) with h | h | h
    · exact False.elim ((choice (s, j)).1.2.2 _ h e)
    · have hl := (earlier r k s j).not.mp (not_lt.mpr h.ge)
      have hu := (earlier s j r k).not.mp (not_lt.mpr h.le)
      omega
    · exact False.elim ((choice (r, k)).1.2.2 _ h e.symm)
  sum_le r k := (choice (r, k + 1)).1.2.1 k rfl
  first := by
    intro r m hm ht
    by_contra! h
    refine ht.not_ge ((choice (r, 0)).2 ⟨hm, by simp, ?_⟩)
    rintro ⟨i, j⟩ he
    exact h i j (by have := (earlier _ _ _ _).mp he; omega)
  skip := by
    intro r k m hs ht
    by_contra! h
    refine ht.not_ge ((choice (r, k + 1)).2 ⟨?_, ?_, ?_⟩)
    · have hpos : 0 < triangle r k := (choice (r, k)).1.1
      omega
    · rintro j hj
      have : k = j := Nat.succ.inj hj
      subst j
      exact hs
    · rintro ⟨i, j⟩ he
      exact h i j (by have := (earlier _ _ _ _).mp he; omega)

/-- A competing injective positive triangle obeying the source inequality
cannot choose a smaller value at the first disagreement. -/
theorem lexicographic (g : Cell → ℕ) (hp : ∀ z, 0 < g z) (hi : Function.Injective g)
    (hb : ∀ r k, g (r, k) + g (r + 1, k) ≤ g (r, k + 1)) (z : Cell)
    (he : ∀ w, rank w < rank z → triangle w.1 w.2 = g w) :
    triangle z.1 z.2 ≤ g z := by
  refine (choice z).2 ((agree (f := fill) he _).mpr ⟨hp z, ?_, ?_⟩)
  · intro k hk
    simpa only [← hk, Prod.mk.eta] using hb z.1 k
  · exact fun w hw e => hw.ne (congrArg rank (hi e))

/-- The one-based entry in row n and column k, for 1 ≤ k ≤ n. -/
noncomputable def entry (n k : ℕ) := triangle (n - k) (k - 1)

theorem estimate {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    |(entry n k : ℝ) / (2 : ℝ) ^ k - ((n : ℝ) - (k + 1) / 2)| ≤
      Nat.log 2 n + (8 : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨hl, hu⟩ := greedy.uniform n (n - (j + 1)) j (by omega)
  have h₁ : (2 : ℝ) ^ j * (2 * ↑(n - (j + 1)) + j) ≤
      (entry n (j + 1) : ℝ) + 2 ^ j * (2 * (Nat.log 2 n : ℝ) + 3) := by
    unfold entry
    exact_mod_cast hl
  have h₂ : (entry n (j + 1) : ℝ) ≤
      2 ^ j * (2 * ↑(n - (j + 1)) + j + 2 * (Nat.log 2 n : ℝ) + 16) := by
    unfold entry
    exact_mod_cast (Nat.le_add_right ..).trans hu
  rw [Nat.cast_sub hn, Nat.cast_succ] at h₁ h₂
  rw [abs_le, pow_succ, Nat.cast_succ]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith [show 0 < (2 : ℝ) ^ j from by positivity]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith

private lemma error_limit : Tendsto
    (fun n : ℕ => ((Nat.log 2 n : ℝ) + 8) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n : ℕ => (Real.log n / Real.log 2 + 8) / n) atTop (𝓝 0) := by
    have ht := (hl.div_const (Real.log 2)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8)
    convert ht using 1
    · ext n
      ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (by positivity)
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')

/-- The correction remains valid even when the column varies with n. -/
theorem moving (c : ℕ → ℕ) (hc : ∀ᶠ n in atTop, 1 ≤ c n ∧ c n ≤ n) :
    Tendsto (fun n => (entry n (c n) : ℝ) / (n * (2 : ℝ) ^ c n) +
      (↑(c n) + 1) / (2 * (n : ℝ))) atTop (𝓝 1) := by
  have lo := (tendsto_const_nhds (x := (1 : ℝ))).sub error_limit
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).add error_limit
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [hc] with n hn
    obtain ⟨h₁, h₂⟩ := abs_le.mp (estimate hn.1 hn.2)
    have hp : (0 : ℝ) < n := by exact_mod_cast hn.1.trans hn.2
    rw [mul_comm (n : ℝ), ← div_div, ← div_div, ← add_div]
  · rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

/-- Tek's conjecture with its original one-based indexing. -/
theorem fixed_column (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (entry n k : ℝ) / (n * (2 : ℝ) ^ k)) atTop (𝓝 1) := by
  have hm := moving (fun _ => k) (by
    filter_upwards [eventually_ge_atTop k] with n hn using ⟨hk, hn⟩)
  have hc : Tendsto (fun n : ℕ => ((k : ℝ) + 1) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  simpa using hm.sub hc

theorem diagonal_limit :
    Tendsto (fun n : ℕ => (entry n n : ℝ) / (n * (2 : ℝ) ^ n)) atTop (𝓝 (1 / 2)) := by
  have hm := moving id (by
    filter_upwards [eventually_ge_atTop 1] with n hn using ⟨hn, le_rfl⟩)
  have hc : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1 / 2)).const_add (1 / 2)
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [id_eq, add_sub_cancel_right, he] using hm.sub hc

end GreedyTriangle
