import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Range
import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra

/-!
# Halving decimal substrings (A389140 and A389141)

A move chooses a nonzero-leading even block and writes its half
without leading zeros. We allow an idle step for an invalid choice.
It does not change the reflexive transitive closure.
-/

namespace Halving

open Relation

/-- Try the final w+1 digits. The lower bound on the block rules out
leading zeros. The replacement has either w digits or w+1 digits. -/
def cut (n w : ℕ) : ℕ :=
  let b := 10 ^ (w + 1)
  let z := n % b
  let q := z / 2
  if 10 ^ w ≤ z ∧ z % 2 = 0 then
    (if q < 10 ^ w then 10 ^ w else b) * (n / b) + q
  else n

/-- Save s trailing digits, including zeros, then restore them. -/
def move (n w : ℕ) : ℕ → ℕ
  | 0 => cut n w
  | s + 1 => 10 * move (n / 10) w s + n % 10

def Step (n m : ℕ) : Prop := ∃ w s, move n w s = m

abbrev Reach := ReflTransGen Step

variable {n m t : ℕ}

theorem append_digit (h : Reach n m) (d : ℕ) (hd : d < 10) :
    Reach (10 * n + d) (10 * m + d) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨w, s, rfl⟩ := e
    refine ih.tail ⟨w, s + 1, ?_⟩
    rw [move, show (10 * a + d) / 10 = a by omega, show (10 * a + d) % 10 = d by omega]

theorem halve (hn : 0 < n) (he : n % 2 = 0) : Reach n (n / 2) := by
  refine .single ⟨Nat.log 10 n, 0, ?_⟩
  have hl := Nat.pow_log_le_self 10 hn.ne'
  have hu := Nat.lt_pow_succ_log_self (b := 10) (by decide) n
  simp [move, cut, Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu, hl, he]

private theorem cut_small (w : ℕ) (h : n < 10 ^ w) : cut n w = n := by
  have := Nat.mod_le n (10 ^ (w + 1))
  simp [cut, show ¬ 10 ^ w ≤ n % 10 ^ (w + 1) by omega]

private theorem move_small (n w s : ℕ) (h : n < 10 ^ w ∨ n < 10 ^ s) :
    move n w s = n := by
  induction s generalizing n with
  | zero =>
    rw [move, cut_small]
    have : 0 < 10 ^ w := Nat.pow_pos (by decide)
    simp only [Nat.pow_zero] at h
    omega
  | succ s ih =>
    rw [Nat.pow_succ] at h
    rw [move, ih (n / 10) (by omega)]
    omega

/-- Information about the last two digits of a changed block. -/
private def Ends (n m : ℕ) : Prop :=
  0 < m ∧ m < n ∧ n % 10 = 2 * m % 10 ∧
  (m % 10 = 0 → n % 100 = 2 * m % 100) ∧
  (m = 5 → n = 10) ∧ (m = 10 → n = 20)

private theorem cut_ends (n w : ℕ) : cut n w = n ∨ Ends n (cut n w) := by
  unfold cut
  dsimp only
  split
  · right
    unfold Ends
    have hn := Nat.div_add_mod n (10 ^ (w + 1))
    have hz := Nat.mod_lt n (show 0 < 10 ^ (w + 1) from Nat.pow_pos (by decide))
    match w with
    | 0 | 1 => simp only [Nat.reducePow, Nat.reduceAdd] at *; split <;> omega
    | w + 2 =>
      have h : 0 < 10 ^ w := Nat.pow_pos (by decide)
      split <;> simp only [Nat.pow_succ, Nat.mul_right_comm _ 10 (n / _)] at * <;> omega
  · exact .inl rfl

private theorem shapes (h : Step n m) :
    m = n ∨ Ends n m ∨
    (∃ a b d : ℕ, d < 10 ∧ Ends a b ∧ n = 10 * a + d ∧ m = 10 * b + d) ∨
    (100 ≤ m ∧ m < n ∧ n % 100 = m % 100) := by
  obtain ⟨w, s, rfl⟩ := h
  induction s generalizing n with
  | zero =>
    rcases cut_ends n w with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | succ s ih =>
    rw [move]
    rcases @ih (n / 10) with h | h | ⟨a, b, d, hd, he, ha, hb⟩ | h
    · left
      omega
    · exact .inr (.inr (.inl ⟨_, _, n % 10, by omega, h, by omega, rfl⟩))
    · right; right; right
      unfold Ends at he
      omega
    · right; right; right
      omega

/-- Necessary decimal endings for a path to 5. -/
def allowsFive (n : ℕ) : Prop :=
  n = 5 ∨ n = 10 ∨ (n % 20 = 0 ∧ n % 100 ≠ 0)

private theorem restrictions (h : Step n m) :
    (0 < n → 0 < m) ∧ (n % 5 = 0 → m % 5 = 0) ∧
    (allowsFive m → allowsFive n) ∧
    (n % 2 = 1 ∧ n > 1 → m % 2 = 1 ∧ m > 1) ∧
    (n % 100 = 75 → m % 100 = 75) := by
  unfold allowsFive
  rcases shapes h with rfl | h | ⟨a, b, d, hd, h, ha, hb⟩ | h
  · tauto
  · unfold Ends at h
    omega
  · unfold Ends at h
    omega
  · omega

theorem to_five (h : Reach n 5) : allowsFive n := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | head e _ ih => exact (restrictions e).2.2.1 ih

theorem to_one (h : Reach n 1) (hn : 1 < n) : n % 2 = 0 := by
  by_contra hodd
  have hh : n % 2 = 1 ∧ n > 1 := by omega
  have locked (x : ℕ) (p : Reach n x) : x % 2 = 1 ∧ x > 1 := by
    induction p with
    | refl => exact hh
    | tail _ e ih => exact (restrictions e).2.2.2.1 ih
  exact (lt_irrefl 1) (locked 1 h).2

theorem to_fifteen (h : Reach n 15) : n % 100 ≠ 75 := by
  intro h₀
  have locked (x : ℕ) (p : Reach n x) : x % 100 = 75 := by
    induction p with
    | refl => exact h₀
    | tail _ e ih => exact (restrictions e).2.2.2.2 ih
  have := locked 15 h
  omega

def goal (n : ℕ) : ℕ := if n % 25 = 0 then 15 else if n % 5 = 0 then 5 else 1

/-- All endpoints are at least the claimed minimum, including paths
which stop before the last legal move. -/
theorem lower (hn : 0 < n) (h : Reach n m) : goal n ≤ m := by
  have pos : 0 < m := by
    induction h with
    | refl => exact hn
    | tail _ e ih => exact (restrictions e).1 ih
  have mult : n % 5 = 0 → m % 5 = 0 := by
    intro h₅
    clear pos
    induction h with
    | refl => exact h₅
    | tail _ e ih => exact (restrictions e).2.1 ih
  have can : allowsFive m → allowsFive n := by
    intro hm
    clear pos mult
    induction h with
    | refl => exact hm
    | tail _ e ih => exact ih ((restrictions e).2.2.1 hm)
  unfold goal
  unfold allowsFive at can
  split_ifs <;> omega

theorem lower_multiple {k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : Reach (k * n) m) :
    goal n ≤ m := by
  have hp := lower (Nat.mul_pos hk hn) h
  have divs (d : ℕ) (hd : n % d = 0) : k * n % d = 0 := by
    rw [Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod]
  have := divs 5
  have := divs 25
  unfold goal at *
  split_ifs at * <;> omega

/-- The exceptional even inputs coprime to five. -/
def exceptions : List ℕ :=
  [6, 12, 14, 18, 22, 24, 28, 36, 42, 44, 48, 56,
    66, 72, 74, 78, 82, 84, 88, 96, 106, 206, 406, 806]

def eligible (n : ℕ) : Bool :=
  n == 1 || (n % 2 == 0 && n % 5 != 0 && !exceptions.contains n)

private theorem eligible_iff (n : ℕ) :
    eligible n ↔ n = 1 ∨ (n % 2 = 0 ∧ n % 5 ≠ 0 ∧ n ∉ exceptions) := by
  simp [eligible, and_assoc]

private theorem large (hn : 806 < n) (he : n % 2 = 0) (hf : n % 5 ≠ 0) :
    eligible n := by
  have hb : ∀ i ∈ exceptions, i ≤ 806 := by decide
  exact (eligible_iff n).mpr (.inr ⟨he, hf, fun h => (not_le.mpr hn) (hb _ h)⟩)

/-- For small inputs certify just one decreasing move, not a tree of paths. -/
private def reduces (f : ℕ → Bool) (n : ℕ) : Bool :=
  (List.range 4).any fun w => (List.range 4).any fun s =>
    let m := move n w s
    decide (m < n) && f m

private theorem reduced {f : ℕ → Bool} (h : reduces f n) :
    ∃ m < n, f m ∧ Step n m := by
  simp only [reduces, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, _, s, _, hl, hf⟩ := h
  exact ⟨_, hl, hf, w, s, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem base_one : (List.range 1614).all
    (fun n => !eligible n || n == 1 || reduces eligible n) = true := by
  decide +kernel

private theorem descend (hn : 1614 ≤ n) (he : n % 2 = 0) (hf : n % 5 ≠ 0) :
    ∃ m < n, 806 < m ∧ m % 2 = 0 ∧ m % 5 ≠ 0 ∧ Reach n m := by
  by_cases h : n % 4 = 0
  · exact ⟨n / 2, by omega, by omega, by omega, by omega, halve (by omega) he⟩
  by_cases hp : n / 10 % 2 = 0
  · have e := append_digit (halve (n := n / 10) (by omega) hp) (n % 10) (by omega)
    rw [Nat.div_add_mod] at e
    exact ⟨_, by omega, by omega, by omega, by omega, e⟩
  have hu : n % 10 = 4 ∨ n % 10 = 8 := by omega
  refine ⟨10 * (n / 10) + n % 10 / 2, by omega, by omega, by omega, by omega,
    .single ⟨0, 0, ?_⟩⟩
  rcases hu with h | h <;> simp [move, cut, h]

theorem one_of_eligible (h : eligible n) : Reach n 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1614
    · have hb := List.all_eq_true.mp base_one n (List.mem_range.mpr hn)
      simp only [h, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with rfl | hr
      · exact .refl
      obtain ⟨m, hm, ha, e⟩ := reduced hr
      exact .head e (ih m hm ha)
    rcases (eligible_iff n).mp h with he | ⟨he, hf, _⟩
    · omega
    obtain ⟨m, hm, hb, h₂, h₅, e⟩ := descend (by omega) he hf
    exact e.trans (ih m hm (large hb h₂ h₅))

theorem large_one (hn : 806 < n) (he : n % 2 = 0) (hf : n % 5 ≠ 0) :
    Reach n 1 := one_of_eligible (large hn he hf)

/-- A finite invariant. The four possible block lengths and suffix lengths
suffice because every state is below 10000. -/
private def closed (l : List ℕ) : Bool :=
  l.all fun n => decide (n < 10000) && (List.range 4).all fun w =>
    (List.range 4).all fun s => l.contains (move n w s)

private theorem stays {l : List ℕ} (hc : closed l) (hn : n ∈ l) (h : Reach n m) :
    m ∈ l := by
  induction h with
  | refl => exact hn
  | @tail a _ _ e ih =>
    obtain ⟨w, s, rfl⟩ := e
    have hi := List.all_eq_true.mp hc a ih
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at hi
    by_cases hs : w < 4 ∧ s < 4
    · exact hi.2 w hs.1 s hs.2
    have hp (j : ℕ) (hj : 4 ≤ j) : a < 10 ^ j :=
      lt_of_lt_of_le hi.1 (Nat.pow_le_pow_right (by decide : 0 < 10) hj)
    rw [move_small a w s (by
      by_cases hw : w < 4
      · exact .inr (hp _ (by omega))
      · exact .inl (hp _ (by omega)))]
    exact ih

private def trap : List ℕ :=
  exceptions ++ [3, 7, 9, 11, 21, 33, 37, 39, 41, 53, 63, 71, 81, 93, 103, 203, 403, 803]

private theorem three (h : n ∈ exceptions) : Reach n 3 := by
  have check : exceptions.all (reduces (fun x => x == 3 || exceptions.contains x)) = true := by
    decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm, ok, e⟩ := reduced (List.all_eq_true.mp check n h)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with rfl | he
    · exact .single e
    · exact .head e (ih _ hm he)

/-- A389140 for every even positive input not divisible by five,
including the exact list of exceptions to reaching one. -/
theorem even_minimum (he : n % 2 = 0) (hf : n % 5 ≠ 0) :
    IsLeast {m | Reach n m} (if n ∈ exceptions then 3 else 1) := by
  split
  next h =>
    have ht : n ∈ trap := List.mem_append_left _ h
    have hb : ∀ x ∈ trap, 3 ≤ x := by decide
    have hc : closed trap := by decide +kernel
    exact ⟨three h, fun _ hr => hb _ (stays hc ht hr)⟩
  next h =>
    refine ⟨one_of_eligible ((eligible_iff n).mpr (.inr ⟨he, hf, h⟩)), ?_⟩
    intro m hr
    have := lower (n := n) (m := m) (by omega) hr
    unfold goal at this
    split_ifs at this <;> omega

private theorem ends25 (q : ℕ) (h : q ∉ [1, 2, 4, 7, 8]) :
    Reach (100 * q + 25) 15 := by
  have e : eligible (10 * q + 2) := by
    by_cases hq : 81 ≤ q
    · exact large (by omega) (by omega) (by omega)
    have check : ∀ i : Fin 81, i.val ∉ [1, 2, 4, 7, 8] → eligible (10 * i.val + 2) := by
      decide +kernel
    exact check ⟨q, by omega⟩ h
  rw [show 100 * q + 25 = 10 * (10 * q + 2) + 5 by omega]
  exact append_digit (one_of_eligible e) 5 (by decide)

private theorem ends50 (q : ℕ) (h : q ∉ [1, 2, 4, 7, 8]) :
    Reach (100 * q + 50) 15 := by
  refine .head ⟨1, 0, ?_⟩ (ends25 q h)
  simp [move, cut, show (100 * q + 50) / 100 = q by omega]

private def excludedHundreds : List ℕ := [3, 5, 6, 9, 10, 20, 40, 80]

private theorem hundreds (q : ℕ) (hq : 0 < q) (h : q ∉ excludedHundreds) :
    Reach (100 * q) 15 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h₁ : q = 12
    · subst q
      exact .head ⟨0, 2, rfl⟩ (ih 11 (by decide) (by decide) (by decide))
    by_cases h₂ : q = 18
    · subst q
      exact .head ⟨0, 2, rfl⟩ (ih 14 (by decide) (by decide) (by decide))
    by_cases h₃ : q = 160
    · subst q
      exact .head ⟨0, 3, rfl⟩ (ih 130 (by decide) (by decide) (by decide))
    by_cases h₄ : q = 15
    · subst q
      exact .head ⟨2, 0, rfl⟩ (ends50 12 (by decide))
    by_cases h₅ : q = 17
    · subst q
      exact .head ⟨2, 0, rfl⟩ (ends50 13 (by decide))
    have step := halve (n := 100 * q) (by omega) (by omega)
    simp [excludedHundreds] at h
    by_cases he : q % 2 = 0
    · rw [show 100 * q / 2 = 100 * (q / 2) by omega] at step
      exact step.trans (ih _ (by omega) (by omega) (by simp [excludedHundreds]; omega))
    · rw [show 100 * q / 2 = 100 * (q / 2) + 50 by omega] at step
      exact step.trans (ends50 _ (by simp; omega))

private theorem large_fifteen (hn : 8000 < n) (hd : n % 25 = 0) (hl : n % 100 ≠ 75) :
    Reach n 15 := by
  let q := n / 100
  have hq : 80 ≤ q := by unfold q; omega
  have h : q ∉ [1, 2, 4, 7, 8] := by simp; omega
  rcases show n % 100 = 0 ∨ n % 100 = 25 ∨ n % 100 = 50 by omega with h₀ | h₀ | h₀
  · rw [show n = 100 * q by unfold q; omega]
    exact hundreds _ (by omega) (by simp [excludedHundreds, q]; omega)
  · rw [show n = 100 * q + 25 by unfold q; omega]
    exact ends25 q h
  · rw [show n = 100 * q + 50 by unfold q; omega]
    exact ends50 q h

private theorem append_zero (h : Reach n 1) : Reach (10 * n) 5 := by
  have e := append_digit h 0 (by decide)
  rw [Nat.add_zero] at e
  exact e.tail ⟨1, 0, rfl⟩

private theorem large_five (hn : 8060 < n ∨ n = 8040) (hd : n % 20 = 0)
    (hl : n % 25 ≠ 0) : Reach n 5 := by
  have h : eligible (n / 10) := by
    rcases hn with h | rfl
    · exact large (by omega) (by omega) (by omega)
    · decide
  simpa only [show 10 * (n / 10) = n by omega] using append_zero (one_of_eligible h)

/-- A final value admits no change. An invalid choice is an idle step. -/
def Final (x : ℕ) : Prop := ∀ y, Step x y → y = x

private theorem final_of_closed (h : closed [n]) : Final n := by
  intro y e
  exact List.mem_singleton.mp (stays h (List.mem_singleton_self _) (.single e))

theorem final_goal (n : ℕ) : Final (goal n) := by
  unfold goal
  split_ifs <;> exact final_of_closed (by decide)

def Works (n k : ℕ) : Prop := 0 < k ∧ Reach (k * n) (goal n)

def First (n k : ℕ) : Prop := IsLeast {j | Works n j} k

def Ready (n : ℕ) : Prop :=
  n % 100 = 25 ∨ n % 100 = 50 ∨ (n % 2 = 0 ∧ n % 20 ≠ 10)

theorem ready (hn : 8060 < n) (hr : Ready n) : Reach n (goal n) := by
  unfold Ready at hr
  unfold goal
  split_ifs
  · exact large_fifteen (by omega) (by omega) (by omega)
  · exact large_five (.inl hn) (by omega) (by omega)
  · exact large_one (by omega) (by omega) (by omega)

private theorem scale {k : ℕ} (hp : 0 < k) (hb : 8060 < k * n) (hr : Ready (k * n))
    (he : goal (k * n) = goal n) : Works n k :=
  ⟨hp, he ▸ ready hb hr⟩

private theorem multiple_34 (hn : n % 5 ≠ 0) : Reach (34 * n) 1 := by
  have check : ∀ m ∈ exceptions, m % 34 ≠ 0 := by decide
  exact one_of_eligible ((eligible_iff _).mpr (.inr
    ⟨by omega, by omega, fun h => check _ h (by omega)⟩))

/-- One multiplier suffices for every input, including all powers of five. -/
theorem universal (hn : 0 < n) : Works n 68 := by
  refine ⟨by decide, ?_⟩
  unfold goal
  split_ifs with h₂₅ h₅
  · rw [show 68 * n = 100 * (17 * (n / 25)) by omega]
    exact hundreds _ (by omega) (by simp [excludedHundreds]; omega)
  · rw [show 68 * n = 10 * (34 * (n / 5)) by omega]
    exact append_zero (multiple_34 (by omega))
  · rw [show 68 * n = 34 * (2 * n) by omega]
    exact multiple_34 (by omega)

private def trapFive : List ℕ :=
  [15, 25, 30, 35, 45, 55, 60, 65, 70, 75, 85, 90, 95, 105, 110, 115, 120, 125, 135, 140,
    145, 165, 175, 180, 185, 195, 205, 210, 220, 235, 240, 265, 280, 315, 325, 330, 335,
    345, 355, 360, 370, 390, 410, 420, 435, 440, 465, 480, 710, 720, 740, 780, 915, 930, 960]

/-- Inputs 1, 3, and 15 together obstruct every smaller fixed multiplier. -/
theorem least_universal : IsLeast {k | ∀ n, 0 < n → Works n k} 68 := by
  refine ⟨fun _ hn => universal hn, ?_⟩
  intro k hk
  by_contra! h
  have hp := (hk 1 (by decide)).1
  have h₁ : Reach k 1 := by simpa [goal] using (hk 1 (by decide)).2
  have h₃ : Reach (k * 3) 1 := (hk 3 (by decide)).2
  have h₁₅ : Reach (k * 15) 5 := (hk 15 (by decide)).2
  have e := to_five h₁₅
  unfold allowsFive at e
  have check : ∀ j : Fin 68, 0 < j.val → j.val % 4 = 0 → j.val % 5 ≠ 0 →
      j.val ∈ trap ∨ j.val * 3 ∈ trap ∨ j.val * 15 ∈ trapFive := by decide +kernel
  have c : closed trap := by decide +kernel
  have f : closed trapFive := by decide +kernel
  rcases check ⟨k, h⟩ hp (show k % 4 = 0 by omega) (show k % 5 ≠ 0 by omega) with a | a | a
  · exact (by decide : 1 ∉ trap) (stays c a h₁)
  · exact (by decide : 1 ∉ trap) (stays c a h₃)
  · exact (by decide : 5 ∉ trapFive) (stays f a h₁₅)

theorem minimum (hn : 0 < n) :
    IsLeast {m | Final m ∧ ∃ k, 0 < k ∧ Reach (k * n) m} (goal n) := by
  refine ⟨⟨final_goal _, 68, universal hn⟩, ?_⟩
  rintro m ⟨_, k, hk, h⟩
  exact lower_multiple hn hk h

/-- The three threshold statements use strict lower bounds just as
in von Brömssen's comment on A389141. -/
theorem first_one (hn : 8060 < n) (hr : Ready n) : First n 1 := by
  refine ⟨⟨by decide, by rw [Nat.one_mul]; exact ready hn hr⟩, ?_⟩
  intro k hk
  exact hk.1

def DoubleClass (n : ℕ) : Prop :=
  (n % 2 = 1 ∧ n % 10 ≠ 5) ∨ n % 100 ∈ [10, 30, 70, 75, 90]

private theorem works_two (hn : 4030 < n) (hr : DoubleClass n) : Works n 2 := by
  simp [DoubleClass] at hr
  refine scale (by decide) (by omega) (by unfold Ready; omega) ?_
  unfold goal
  split_ifs <;> omega

theorem first_two (hn : 4030 < n) (hr : DoubleClass n) : First n 2 := by
  refine ⟨works_two hn hr, ?_⟩
  intro k hk
  obtain ⟨hp, e⟩ := hk
  by_contra! h
  rw [show k = 1 by omega, Nat.one_mul] at e
  simp [DoubleClass] at hr
  unfold goal at e
  split_ifs at e
  · have := to_fifteen e
    omega
  · have := to_five e
    unfold allowsFive at this
    omega
  · have := to_one e (by omega)
    omega

private theorem works_four (hn : 2015 < n) : Works n 4 := by
  refine scale (by decide) (by omega) (by unfold Ready; omega) ?_
  unfold goal
  split_ifs <;> omega

theorem first_four (hn : 2015 < n) (he : n % 10 = 5) (hf : n % 25 ≠ 0) :
    First n 4 := by
  refine ⟨works_four hn, ?_⟩
  rintro k ⟨hk, e⟩
  rw [show goal n = 5 by simp [goal, hf, show n % 5 = 0 by omega]] at e
  have := to_five e
  unfold allowsFive at this
  by_contra! h
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl <;> omega

private def trapFifteen : List ℕ :=
  [35, 65, 75, 115, 125, 150, 215, 225, 250, 500, 1000, 2000, 4000, 8000]

theorem at_4000 : First 4000 3 := by
  refine ⟨⟨by decide, large_fifteen (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro k ⟨hk, e⟩
  by_contra! h
  have hc : closed trapFifteen := by decide +kernel
  have ha : k * 4000 ∈ trapFifteen := by
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl <;> decide
  exact (by decide : goal 4000 ∉ trapFifteen) (stays hc ha e)

private theorem two_if_three (hn : 4000 < n) (h : Works n 3) : Works n 2 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_, e⟩ := h
  unfold goal at e ⊢
  split_ifs at *
  · exact large_fifteen (by omega) (by omega) (by omega)
  · have := to_five e
    unfold allowsFive at this
    exact large_five (by omega) (by omega) (by omega)
  · exact large_one (by omega) (by omega) (by omega)

theorem after_4000 (hn : 4000 < n) : First n 1 ∨ First n 2 ∨ First n 4 := by
  by_cases h₁ : Works n 1
  · exact .inl ⟨h₁, fun _ h => h.1⟩
  right
  by_cases h₂ : Works n 2
  · left
    refine ⟨h₂, ?_⟩
    intro k hk
    have hp := hk.1
    by_contra! h
    exact h₁ ((show k = 1 by omega) ▸ hk)
  right
  refine ⟨works_four (by omega), ?_⟩
  intro k hk
  have hp := hk.1
  by_contra! h
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl
  · exact h₁ hk
  · exact h₂ hk
  · exact h₂ (two_if_three hn hk)

/-- Restatement without assuming the value of the minimum in the definition
of a successful multiplier. -/
theorem first_iff {k : ℕ} (hn : 0 < n) :
    First n k ↔ IsLeast {j | 0 < j ∧ ∃ t, Reach (j * n) t ∧
      IsLeast {m | Final m ∧ ∃ i, 0 < i ∧ Reach (i * n) m} t} k := by
  have he : {j | Works n j} = {j | 0 < j ∧ ∃ t, Reach (j * n) t ∧
      IsLeast {m | Final m ∧ ∃ i, 0 < i ∧ Reach (i * n) m} t} := by
    ext j
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨hj, _, h, minimum hn⟩
    · rintro ⟨hj, t, h, ht⟩
      rw [ht.unique (minimum hn)] at h
      exact ⟨hj, h⟩
  rw [First, he]

theorem exists_first (hn : 0 < n) : ∃ k ≤ 68, First n k := by
  classical
  have hw : ∃ k, Works n k := ⟨68, universal hn⟩
  exact ⟨Nat.find hw, Nat.find_min' hw (universal hn),
    Nat.find_spec hw, fun _ h => Nat.find_min' hw h⟩

end Halving
