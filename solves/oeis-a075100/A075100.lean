import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mallows's doubling conjecture for binary concatenation programs

A program is its finite set of charged intermediate words. A split into
two nonempty factors of strictly smaller length is a local certificate.
Ordering by length therefore gives an executable straight-line program.
-/

namespace BinaryProgram

open Finset

abbrev Word := List Bool
abbrev Pool := Finset Word

def words : ℕ → Pool
  | 0 => {[]}
  | n + 1 => (words n).image (false :: ·) ∪ (words n).image (true :: ·)

@[simp] theorem mem_words {w : Word} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

@[simp] theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj (b : Bool) : Function.Injective (b :: · : Word → Word) := by
      intro x y h
      exact (List.cons.inj h).2
    rw [words, card_union_of_disjoint, card_image_of_injective _ (inj false),
      card_image_of_injective _ (inj true), ih, pow_succ, mul_two]
    rw [disjoint_left]
    rintro _ h h'
    obtain ⟨_, _, rfl⟩ := mem_image.mp h
    obtain ⟨_, _, he⟩ := mem_image.mp h'
    simp at he

def Ready (s : Pool) (w : Word) : Prop := w.length = 1 ∨ w ∈ s

def Split (s : Pool) (w : Word) : Prop :=
  ∃ u v, Ready s u ∧ Ready s v ∧ u ++ v = w

structure Program (n : ℕ) (s : Pool) : Prop where
  size : ∀ w ∈ s, 2 ≤ w.length ∧ w.length < n
  build : ∀ w ∈ s, Split s w
  output : ∀ w : Word, w.length = n → 2 ≤ n → Split s w

variable {n : ℕ} {s t : Pool} {w : Word}

theorem Ready.mono (h : Ready s w) (hst : s ⊆ t) : Ready t w :=
  h.imp_right (fun hw => hst hw)

theorem Split.mono (h : Split s w) (hst : s ⊆ t) : Split t w := by
  obtain ⟨u, v, hu, hv, eq⟩ := h
  exact ⟨u, v, hu.mono hst, hv.mono hst, eq⟩

private theorem cut (w : Word) (i j : ℕ) (hw : w.length = i + j) :
    ∃ u v : Word, u.length = i ∧ v.length = j ∧ u ++ v = w := by
  refine ⟨w.take i, w.drop i, ?_, ?_, List.take_append_drop _ _⟩
  · simp [hw]
  · simp [hw]

/-- Retain the completed length n layer for a larger program.
    Single letters are already free. -/
def keep (n : ℕ) (s : Pool) := if 2 ≤ n then s ∪ words n else s

private theorem layer (hs : Program n s) (hn : 1 ≤ n) :
    (∀ w ∈ keep n s, 2 ≤ w.length ∧ w.length ≤ n ∧ Split (keep n s) w) ∧
    (∀ w : Word, w.length = n → Ready (keep n s) w) := by
  by_cases h : 2 ≤ n
  · rw [keep, if_pos h]
    have sub : s ⊆ s ∪ words n := subset_union_left
    constructor
    · intro w hw
      rcases mem_union.mp hw with ht | ht
      · exact ⟨(hs.size w ht).1, (hs.size w ht).2.le, (hs.build w ht).mono sub⟩
      · have e := mem_words.mp ht
        exact ⟨by omega, e.le, (hs.output w e h).mono sub⟩
    · exact fun w e => Or.inr (mem_union_right _ (mem_words.mpr e))
  · rw [keep, if_neg h]
    constructor
    · exact fun w hw => ⟨(hs.size w hw).1, (hs.size w hw).2.le, hs.build w hw⟩
    · exact fun w e => Or.inl (by omega)

theorem small (hn : n ≤ 2) : Program n ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  intro w hw hn'
  obtain ⟨u, v, hu, hv, eq⟩ := cut w 1 1 (by omega)
  exact ⟨u, v, Or.inl hu, Or.inl hv, eq⟩

private theorem exists_pool (n : ℕ) : ∃ s, Program n s := by
  induction n with
  | zero => exact ⟨∅, small (by decide)⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases hn : 1 ≤ n
    · obtain ⟨hb, hr⟩ := layer hs hn
      refine ⟨keep n s, fun w hw => ⟨(hb w hw).1, Nat.lt_succ_of_le (hb w hw).2.1⟩,
        fun w hw => (hb w hw).2.2, ?_⟩
      intro w hw _
      obtain ⟨u, v, hu, hv, eq⟩ := cut w n 1 hw
      exact ⟨u, v, hr u hu, Or.inl hv, eq⟩
    · exact ⟨∅, small (by omega)⟩

private theorem exists_cost (n : ℕ) : ∃ c, ∃ s, Program n s ∧ s.card = c := by
  obtain ⟨s, hs⟩ := exists_pool n
  exact ⟨s.card, s, hs, rfl⟩

open scoped Classical

/-- A075100. -/
noncomputable def cost (n : ℕ) := Nat.find (exists_cost n)

theorem optimal (n : ℕ) : ∃ s, Program n s ∧ s.card = cost n :=
  Nat.find_spec (exists_cost n)

theorem Program.bound (hs : Program n s) : cost n ≤ s.card :=
  Nat.find_min' (exists_cost n) ⟨s, hs, rfl⟩

theorem free (hn : n ≤ 2) : cost n = 0 :=
  Nat.eq_zero_of_le_zero (small hn).bound

theorem even_upper (hn : 2 ≤ n) : cost (2 * n) ≤ cost n + 2 ^ n := by
  obtain ⟨s, hs, eq⟩ := optimal n
  obtain ⟨hb, hr⟩ := layer hs (by omega)
  have he : Program (2 * n) (keep n s) := by
    refine ⟨?_, fun w hw => (hb w hw).2.2, ?_⟩
    · intro w hw
      have := hb w hw
      omega
    · intro w hw _
      obtain ⟨u, v, hu, hv, e⟩ := cut w n n (by omega)
      exact ⟨u, v, hr u hu, hr v hv, e⟩
  refine he.bound.trans ?_
  rw [keep, if_pos hn, ← eq, ← card_words]
  exact card_union_le _ _

/-- At odd length 2n+1 keep the (n+1)-words ending in false or starting
    in true. The middle letter determines which side takes the extra step. -/
def extra (n : ℕ) : Pool :=
  (words n).image (· ++ [false]) ∪ (words (n - 1)).image (fun w => true :: w ++ [true])

private theorem extra_length (hn : 1 ≤ n) (hw : w ∈ extra n) : w.length = n + 1 := by
  rcases mem_union.mp hw with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    simp [mem_words.mp hu]
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    simp [mem_words.mp hu, Nat.sub_add_cancel hn]

private theorem extra_left (hw : w.length = n) : w ++ [false] ∈ extra n :=
  mem_union_left _ (mem_image.mpr ⟨w, mem_words.mpr hw, rfl⟩)

private theorem extra_right (hn : 1 ≤ n) (hw : w.length = n) : true :: w ∈ extra n := by
  induction w using List.reverseRecOn with
  | nil => simp at hw; omega
  | append_singleton u b _ =>
    simp only [List.length_append, List.length_singleton] at hw
    cases b with
    | false => exact extra_left (w := true :: u) hw
    | true => exact mem_union_right _ (mem_image.mpr ⟨u, mem_words.mpr (by omega), rfl⟩)

theorem odd_program (hs : Program n s) (hn : 1 ≤ n) :
    Program (2 * n + 1) (keep n s ∪ extra n) := by
  obtain ⟨hb, hr⟩ := layer hs hn
  have sub : keep n s ⊆ keep n s ∪ extra n := subset_union_left
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with h | h
    · have := hb w h
      omega
    · have := extra_length hn h
      omega
  · intro w hw
    rcases mem_union.mp hw with h | h
    · exact (hb w h).2.2.mono sub
    · obtain ⟨u, v, hu, hv, eq⟩ := cut w n 1 (extra_length hn h)
      exact ⟨u, v, (hr u hu).mono sub, Or.inl hv, eq⟩
  · intro w hw _
    obtain ⟨u, v, hu, hv, rfl⟩ := cut w n (n + 1) (by omega)
    cases v with
    | nil => simp at hv
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
      cases b with
      | false =>
        exact ⟨u ++ [false], v, Or.inr (mem_union_right _ (extra_left hu)),
          (hr v hv).mono sub, by simp⟩
      | true =>
        exact ⟨u, true :: v, (hr u hu).mono sub,
          Or.inr (mem_union_right _ (extra_right hn hv)), rfl⟩

theorem odd_upper (hn : 1 ≤ n) :
    cost (2 * n + 1) ≤ (if 2 ≤ n then cost n + 2 ^ n else 0) + 2 ^ n + 2 ^ (n - 1) := by
  obtain ⟨s, hs, eq⟩ := optimal n
  have h : (keep n s).card ≤ if 2 ≤ n then cost n + 2 ^ n else 0 := by
    unfold keep
    split
    · rw [← eq, ← card_words]
      exact card_union_le _ _
    · rw [eq, free (by omega)]
  refine (odd_program hs hn).bound.trans ((card_union_le _ _).trans ?_)
  rw [add_assoc]
  apply Nat.add_le_add h
  refine (card_union_le _ _).trans ?_
  rw [← card_words n, ← card_words (n - 1)]
  exact Nat.add_le_add card_image_le card_image_le

private theorem odd_estimate (hk : 2 ≤ n) :
    4 * cost (2 * n + 1) ≤ 4 * cost n + 10 * 2 ^ n := by
  have hu := odd_upper (n := n) (by omega)
  rw [if_pos hk] at hu
  have hp : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

private theorem three : cost 3 ≤ 3 := by
  simpa using odd_upper (n := 1) (by decide)

private theorem power_even (k : ℕ) : 2 ^ (2 * k) = (2 ^ k : ℕ) ^ 2 := by
  rw [mul_comm 2 k, pow_mul]

private theorem power_odd (k : ℕ) : 2 ^ (2 * k + 1) = (2 ^ k : ℕ) ^ 2 * 2 := by
  rw [pow_succ, power_even]

theorem coarse (n : ℕ) : 4 * cost n ≤ 2 ^ n + 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · simp [free h]
    by_cases h₃ : n = 3
    · subst n
      have := three
      omega
    let k := n / 2
    have hk : 2 ≤ k := by unfold k; omega
    have hi := ih k (by unfold k; omega)
    rcases show n = 2 * k ∨ n = 2 * k + 1 by unfold k; omega with he | ho
    · rw [he, power_even]
      by_cases h₂ : k = 2
      · rw [h₂]
        have hu := even_upper (n := 2) (by decide)
        rw [free (n := 2) (by decide)] at hu
        omega
      have hp : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 2 > 0) (show 3 ≤ k by omega)
      nlinarith [even_upper hk]
    · rw [ho, power_odd]
      by_cases h₂ : k = 2
      · rw [h₂]
        have hu := odd_estimate (n := 2) (by decide)
        rw [free (n := 2) (by decide)] at hu
        omega
      have hp : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 2 > 0) (show 3 ≤ k by omega)
      nlinarith [odd_estimate hk]

private theorem square_even {c x : ℕ} (hx : 4 ≤ x) (hc : 4 * c ≤ 5 * x + 8) :
    c ^ 2 + 3 < 4 * x ^ 2 + 2 * c := by
  have h : 4 * c ≤ 7 * x := by omega
  nlinarith [Nat.mul_le_mul h h]

private theorem square_odd {c x : ℕ} (hx : 16 ≤ x) (hc : 4 * c ≤ 11 * x + 8) :
    c ^ 2 + 3 < 4 * (x ^ 2 * 2) + 2 * c := by
  have h : 16 * c ≤ 45 * x + 16 := by omega
  have ht : 16 * c * (16 * c) + 16 * (45 * x) ≤
      (45 * x + 16) * (16 * c) + 16 * (45 * x) := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  nlinarith [Nat.mul_le_mul_left (45 * x) h]

/-- Just enough slack to rule out a missing central word. -/
theorem square_bound (hn : 3 ≤ n) :
    cost n ^ 2 + 3 < 4 * 2 ^ n + 2 * cost n := by
  by_cases h₃ : n = 3
  · subst n
    nlinarith [three]
  let k := n / 2
  have hk : 2 ≤ k := by unfold k; omega
  have hi := coarse k
  rcases show n = 2 * k ∨ n = 2 * k + 1 by unfold k; omega with he | ho
  · rw [he, power_even]
    exact square_even (Nat.pow_le_pow_right (by decide : 2 > 0) hk) (by linarith [even_upper hk])
  · rw [ho, power_odd]
    have hu := odd_estimate hk
    by_cases h₂ : k = 2
    · rw [h₂, free (n := 2) (by decide)] at hu
      rw [h₂]
      nlinarith
    by_cases h₄ : k = 3
    · rw [h₄] at hu ⊢
      have : cost (2 * 3 + 1) ≤ 23 := by linarith [three]
      nlinarith
    exact square_odd (Nat.pow_le_pow_right (by decide : 2 > 0) (show 4 ≤ k by omega)) (by omega)

/-- Maximum number of available short words at a fixed length. -/
def cap (s : ℕ) : ℕ := if s ≤ 4 then max 2 s else s - 1

/-- Spare capacity needed when m central words are absent. -/
private def gap (N c s K m : ℤ) := m * (2 * N - m) - 2 * K * (c + m - 1 - s)

private theorem endpoints {N c s K : ℤ} (hN : 8 ≤ N) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hk : K = 2 ∨ K = 3 ∧ 3 ≤ s ∨ K = 4 ∧ 4 ≤ s ∨ K + 1 ≤ s)
    (h₁ : 4 * c ≤ N + 8) (h₂ : 4 * c ≤ 2 * N - 4)
    (h₃ : c ^ 2 + 3 < 4 * N + 2 * c) :
    0 < gap N c s K 1 ∧ 0 < gap N c s K N := by
  unfold gap
  rcases hk with rfl | ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ | h
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  have lost := mul_le_mul_of_nonneg_left h hK
  constructor
  · linarith [sq_nonneg (c - 1 - 2 * K)]
  · have h₄ : (4 * (c + N - 2)) ^ 2 ≤ (5 * N) ^ 2 := by
      have h₅ : 0 ≤ 4 * (c + N - 2) := by omega
      exact pow_le_pow_left₀ h₅ (by linarith) 2
    nlinarith [sq_nonneg (c + N - 2 - 2 * K)]

/-- A concave quadratic is positive between two positive endpoints. -/
private theorem gap_pos {N c s K m : ℤ} (hN : 8 ≤ N) (h₀ : 1 ≤ m) (hm : m ≤ N)
    (h : 0 < gap N c s K 1 ∧ 0 < gap N c s K N) :
    0 < gap N c s K m := by
  by_cases he : m = N
  · exact he.symm ▸ h.2
  have h₁ := mul_pos (sub_pos.mpr (lt_of_le_of_ne hm he)) h.1
  have h₂ := mul_nonneg (sub_nonneg.mpr h₀) h.2.le
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ N - 1 by omega)
    (sub_nonneg.mpr hm)) (sub_nonneg.mpr h₀)
  apply pos_of_mul_pos_right _ (show 0 ≤ N - 1 by omega)
  unfold gap at *
  linarith only [h₁, h₂, h₃]

private theorem short_cost (hn : 3 ≤ n) {s l r : ℕ} (hr : r < 2 ^ n)
    (cover : (2 ^ n) ^ 2 ≤ r ^ 2 + 2 * cap s * l) :
    cost n + 2 ^ n ≤ s + r + l := by
  have hN : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 2 > 0) hn
  have h₁ := coarse n
  have h₂ : 4 * cost n + 4 ≤ 2 * 2 ^ n := by
    by_cases he : n = 3
    · subst n
      have := three
      omega
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 2 > 0) (show 4 ≤ n by omega)
    omega
  have hk : cap s = 2 ∨ cap s = 3 ∧ 3 ≤ s ∨ cap s = 4 ∧ 4 ≤ s ∨ cap s + 1 ≤ s := by
    unfold cap
    split <;> omega
  have ep := endpoints (N := (2 : ℤ) ^ n) (c := cost n) (s := s) (K := cap s)
    (by exact_mod_cast hN) (by omega) (by omega) (by omega) (by exact_mod_cast hk)
    (by exact_mod_cast h₁) (by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast h₂) (by exact_mod_cast square_bound hn)
  have hN' : 8 ≤ (2 : ℤ) ^ n := by exact_mod_cast hN
  have hr' : (r : ℤ) < 2 ^ n := by exact_mod_cast hr
  have gp := gap_pos (m := 2 ^ n - r) hN' (by omega) (by omega) ep
  have hc : ((2 : ℤ) ^ n) ^ 2 ≤ (r : ℤ) ^ 2 + 2 * cap s * l := by exact_mod_cast cover
  unfold gap at gp
  by_contra! bad
  have hu : (s : ℤ) + r + l < cost n + 2 ^ n := by exact_mod_cast bad
  have hl : (l : ℤ) ≤ cost n + (2 ^ n - (r : ℤ)) - 1 - s := by omega
  linarith only [gp, hc, mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg (cap s))]

def short (n : ℕ) (s : Pool) : Pool := s.filter (fun w => w.length < n)
def middle (n : ℕ) (s : Pool) : Pool := s.filter (fun w => w.length = n)
def long (n : ℕ) (s : Pool) : Pool := s.filter (fun w => n < w.length)

private theorem partition (n : ℕ) (s : Pool) :
    (short n s).card + (middle n s).card + (long n s).card = s.card := by
  have h₁ := card_filter_add_card_filter_not (s := s) (fun w => w.length < n)
  have h₂ := card_filter_add_card_filter_not
    (s := s.filter (fun w => ¬w.length < n)) (fun w => w.length = n)
  have hm : (s.filter (fun w => ¬w.length < n)).filter (fun w => w.length = n) =
      middle n s := by
    ext w
    simp only [middle, mem_filter, and_assoc]
    exact and_congr_right fun _ => by omega
  have hl : (s.filter (fun w => ¬w.length < n)).filter (fun w => ¬w.length = n) =
      long n s := by
    ext w
    simp only [long, mem_filter, and_assoc]
    exact and_congr_right fun _ => by omega
  rw [hm, hl] at h₂
  unfold short
  omega

private theorem positive (hs : Program (2 * n) s) (hw : Ready s w) : 1 ≤ w.length := by
  rcases hw with h | h
  · omega
  · have := hs.size w h
    omega

private theorem restrict (hs : Program (2 * n) s) (hw : w ∈ s) (hl : w.length ≤ n) :
    Split (short n s) w := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.build w hw
  have := positive hs hu
  have := positive hs hv
  rw [List.length_append] at hl
  exact ⟨u, v, hu.imp_right (fun h => mem_filter.mpr ⟨h, by omega⟩),
    hv.imp_right (fun h => mem_filter.mpr ⟨h, by omega⟩), rfl⟩

private theorem complete (hs : Program (2 * n) s) (hm : words n ⊆ middle n s) :
    Program n (short n s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    obtain ⟨hw, hl⟩ := mem_filter.mp h
    exact ⟨(hs.size w hw).1, hl⟩
  · intro w h
    obtain ⟨hw, hl⟩ := mem_filter.mp h
    exact restrict hs hw hl.le
  · intro w hw _
    exact restrict hs (mem_filter.mp (hm (mem_words.mpr hw))).1 hw.le

/-- Possible partners of length j for a long word. -/
def partners (n : ℕ) (s : Pool) (j : ℕ) : Pool :=
  if j = 1 then words 1 else middle j (short n s)

private theorem layer_strict (hs : Program (2 * n) s) {j : ℕ} (hj : 3 ≤ j)
    (hne : (middle j (short n s)).Nonempty) :
    (middle j (short n s)).card < (short n s).card := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ht, hw⟩ := mem_filter.mp hw
  obtain ⟨hw', hn⟩ := mem_filter.mp ht
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.build w hw'
  have h₁ := positive hs hu
  have h₂ := positive hs hv
  rw [List.length_append] at hw hn
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro sub
  by_cases h : u.length = 1
  · have hv' : v ∈ s := hv.resolve_left (by omega)
    have := (mem_filter.mp (sub (mem_filter.mpr ⟨hv', by omega⟩))).2
    omega
  · have hu' : u ∈ s := hu.resolve_left h
    have := (mem_filter.mp (sub (mem_filter.mpr ⟨hu', by omega⟩))).2
    omega

private theorem partner_bound (hs : Program (2 * n) s) (j : ℕ) :
    (partners n s j).card ≤ cap (short n s).card := by
  unfold partners cap
  split
  · rw [card_words]
    split <;> omega
  · have sub : middle j (short n s) ⊆ words j :=
      fun _ h => mem_words.mpr (mem_filter.mp h).2
    have hc : (middle j (short n s)).card ≤ (short n s).card := card_filter_le _ _
    split
    · omega
    · by_cases h : j ≤ 2
      · have h₁ := card_le_card sub
        rw [card_words] at h₁
        have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 2 > 0) h
        omega
      · by_cases he : 0 < (middle j (short n s)).card
        · have := layer_strict hs (by omega : 3 ≤ j) (card_pos.mp he)
          omega
        · omega

private def fromLong (n : ℕ) (s : Pool) (w : Word) : Pool :=
  let p := partners n s (2 * n - w.length)
  p.image (· ++ w) ∪ p.image (w ++ ·)

private theorem unbalanced {u v : Word} (hu : Ready s u) (hv : Ready s v)
    (hv' : n < v.length) (h : u.length + v.length = 2 * n) :
    v ∈ long n s ∧ u ∈ partners n s (2 * n - v.length) := by
  refine ⟨mem_filter.mpr ⟨hv.resolve_left (by omega), hv'⟩, ?_⟩
  unfold partners
  split
  · exact mem_words.mpr (by omega)
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu.resolve_left (by omega), by omega⟩, by omega⟩

private theorem cover (hs : Program (2 * n) s) (hn : 2 ≤ n) :
    words (2 * n) ⊆ ((middle n s ×ˢ middle n s).image fun p => p.1 ++ p.2) ∪
      (long n s).biUnion (fromLong n s) := by
  intro w hw
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.output w (mem_words.mp hw) (by omega)
  have h := mem_words.mp hw
  rw [List.length_append] at h
  by_cases h₁ : n < v.length
  · obtain ⟨hl, hp⟩ := unbalanced hu hv h₁ h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨v, hl, mem_union_left _ (mem_image.mpr ⟨u, hp, rfl⟩)⟩)
  by_cases h₂ : n < u.length
  · obtain ⟨hl, hp⟩ := unbalanced hv hu h₂ (by omega)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u, hl, mem_union_right _ (mem_image.mpr ⟨v, hp, rfl⟩)⟩)
  have hum : u ∈ middle n s := mem_filter.mpr ⟨hu.resolve_left (by omega), by omega⟩
  have hvm : v ∈ middle n s := mem_filter.mpr ⟨hv.resolve_left (by omega), by omega⟩
  exact mem_union_left _ (mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hum, hvm⟩, rfl⟩)

/-- Charge a balanced cut to its ordered pair, and any other cut to its
    longer factor, the shorter partner of fixed length and a side. -/
theorem count (hs : Program (2 * n) s) (hn : 2 ≤ n) :
    (2 ^ n) ^ 2 ≤ (middle n s).card ^ 2 + 2 * cap (short n s).card * (long n s).card := by
  have h := (card_le_card (cover hs hn)).trans (card_union_le _ _)
  rw [card_words, power_even] at h
  refine h.trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_product, sq]
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _w ∈ long n s, 2 * cap (short n s).card := by
        apply sum_le_sum
        intro w _
        unfold fromLong
        rw [two_mul (cap _)]
        exact (card_union_le _ _).trans (Nat.add_le_add
          (card_image_le.trans (partner_bound hs _)) (card_image_le.trans (partner_bound hs _)))
      _ = _ := by rw [sum_const, mul_comm _ (long n s).card]; rfl

theorem even_lower (hs : Program (2 * n) s) (hn : 3 ≤ n) :
    cost n + 2 ^ n ≤ s.card := by
  have sub : middle n s ⊆ words n := fun _ hw => mem_words.mpr (mem_filter.mp hw).2
  rw [← partition n s]
  by_cases h : words n ⊆ middle n s
  · have hm := card_le_card h
    rw [card_words] at hm
    have := (complete hs h).bound
    omega
  · have hr := card_lt_card (show middle n s ⊂ words n from ⟨sub, h⟩)
    rw [card_words] at hr
    exact short_cost hn hr (count hs (by omega))

private theorem four (hs : Program (2 * 2) s) : 4 ≤ s.card := by
  have h := count hs (by decide)
  have z : short 2 s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hw
    exact Nat.not_lt.mpr (hs.size w h₁).1 h₂
  rw [z, card_empty] at h
  have part := partition 2 s
  rw [z, card_empty] at part
  norm_num [cap] at h
  by_contra! hc
  have : (middle 2 s).card ≤ 3 := by omega
  nlinarith

/-- The intermediate-word version, A075100. The n = 1 exception is real. -/
theorem doubling (hn : 2 ≤ n) : cost (2 * n) = cost n + 2 ^ n := by
  apply le_antisymm (even_upper hn)
  obtain ⟨s, hs, eq⟩ := optimal (2 * n)
  rw [← eq]
  by_cases he : n = 2
  · subst n
    rw [free (n := 2) (by decide)]
    exact four hs
  exact even_lower hs (by omega)

theorem first : cost (2 * 1) ≠ cost 1 + 2 ^ 1 := by
  rw [free (by decide), free (by decide)]
  decide

/-- Count every multiplication, including the distinct final outputs. -/
noncomputable def total (n : ℕ) := if 2 ≤ n then cost n + 2 ^ n else 0

/-- The total-multiplication version, A075099. -/
theorem total_doubling (hn : 1 ≤ n) : total (2 * n) = total n + 2 ^ (2 * n) := by
  by_cases he : n = 1
  · subst n
    simp [total, free (n := 2) (by decide)]
  rw [total, if_pos (by omega), total, if_pos (by omega), doubling (by omega)]

end BinaryProgram
