import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A dense enough family of divisible prefix deficits

A082396 lists n with 2n - A082851(n) dividing n. We build at least
2^(7b) distinct such integers below 2^(13b) at every sufficiently large
scale b, proving Paolo Xausa's zero-limit prediction.
-/

namespace RulerSums

open Finset Filter Topology

/-- Cloitre's word A082850 at finite depth. -/
def word : ℕ → List ℕ
  | 0 => []
  | m + 1 => word m ++ word m ++ [m + 1]

private lemma length_word (m : ℕ) : (word m).length + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [word, List.length_append, List.length_cons, List.length_nil, pow_succ]
    omega

private lemma mass_word (m : ℕ) : (word m).sum + m = 2 * (word m).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [word, List.length_append, List.sum_append, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil]
    omega

private lemma word_prefix (n m k : ℕ) (h : n < 2 ^ m) (hm : m ≤ k) :
    (word k).take n = (word m).take n := by
  induction k, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h' : n ≤ (word k).length := by
      have := length_word k
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    rw [word, List.append_assoc, List.take_append_of_le_length h', ih]

/-- A082851, including the empty prefix. -/
def total (n : ℕ) := ((word n).take n).sum

private lemma total_at {n m : ℕ} (h : n < 2 ^ m) : total n = ((word m).take n).sum := by
  unfold total
  rw [← word_prefix n n (n + m) Nat.lt_two_pow_self (by omega),
    word_prefix n m _ h (by omega)]

private lemma total_step (j r : ℕ) (hr : r < 2 ^ j) :
    total (2 ^ j - 1 + r) = (word j).sum + total r := by
  have hl := length_word j
  rw [total_at (m := j + 1) (by rw [pow_succ]; omega), total_at hr, word,
    List.append_assoc, show 2 ^ j - 1 = (word j).length by omega,
    List.take_length_add_append, List.take_append_of_le_length (by omega), List.sum_append]

private lemma bounds (m n : ℕ) (h : n < 2 ^ m) :
    total n ≤ 2 * n ∧ 2 * n ≤ total n + m ^ 2 := by
  induction m generalizing n with
  | zero =>
    rw [show n = 0 by simpa using h]
    decide
  | succ m ih =>
    rw [pow_succ] at h
    by_cases small : n < 2 ^ m
    · have := ih n small
      exact ⟨this.1, this.2.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _)⟩
    have hl := length_word (m + 1)
    by_cases full : n = (word (m + 1)).length
    · subst n
      rw [total_at (m := m + 1) (by omega), List.take_length]
      have := mass_word (m + 1)
      have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    rw [pow_succ] at hl
    have h' : ∃ r, n = 2 ^ m - 1 + r ∧ r < 2 ^ m := ⟨n - (2 ^ m - 1), by omega, by omega⟩
    obtain ⟨r, rfl, hr⟩ := h'
    rw [total_step m r hr]
    have := length_word m
    have hm := mass_word m
    have h₁ := (ih r hr).1
    have h₂ := (ih r hr).2
    rw [show 2 ^ m - 1 = (word m).length by omega]
    rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
    omega

def gap (n : ℕ) := 2 * n - total n

theorem gap_bound (m n : ℕ) (h : n < 2 ^ m) : gap n ≤ m ^ 2 :=
  Nat.sub_le_iff_le_add'.mpr (bounds m n h).2

private lemma gap_step (j r : ℕ) (hr : r < 2 ^ j) :
    gap (2 ^ j - 1 + r) = j + gap r := by
  unfold gap
  rw [total_step j r hr]
  have := length_word j
  have := mass_word j
  have := (bounds j r hr).1
  omega

def value (s : Finset ℕ) := ∑ j ∈ s, 2 ^ j
def weight (s : Finset ℕ) := ∑ j ∈ s, j

private lemma recover (s : Finset ℕ) : (value s).bitIndices.toFinset = s := by
  unfold value
  conv_lhs =>
    rw [← s.sort_toFinset (· ≤ ·), List.sum_toFinset _ (s.sort_nodup _),
      Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, s.sort_toFinset]

private lemma ceiling (s : Finset ℕ) {a m : ℕ} (h : a ≤ m)
    (lo : ∀ i ∈ s, a ≤ i) (hi : ∀ i ∈ s, i < m) : value s + 2 ^ a ≤ 2 ^ m := by
  induction s using Finset.induction_on_max generalizing m with
  | empty => simpa [value] using Nat.pow_le_pow_right (by decide : 0 < 2) h
  | insert j s hj ih =>
    have hl := lo j (mem_insert_self ..)
    have hu := hi j (mem_insert_self ..)
    have hh := ih hl (fun i h => lo i (mem_insert_of_mem h)) hj
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    rw [pow_succ] at le
    have hn : j ∉ s := fun h => lt_irrefl _ (hj j h)
    unfold value at *
    rw [sum_insert hn]
    omega

/-- Each high bit contributes its exponent and adds one to the residual
argument. Leave enough space below the lowest bit to avoid a carry. -/
theorem binary (s : Finset ℕ) (a x : ℕ) (lo : ∀ i ∈ s, a ≤ i)
    (space : x + s.card < 2 ^ a) :
    gap (value s + x) = weight s + gap (x + s.card) := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp [value, weight]
  | insert j s hj ih =>
    have hn : j ∉ s := fun h => lt_irrefl _ (hj j h)
    have hl := lo j (mem_insert_self ..)
    have low : ∀ i ∈ s, a ≤ i := fun i h => lo i (mem_insert_of_mem h)
    rw [card_insert_of_notMem hn] at space ⊢
    have top := ceiling s hl low hj
    have eq : value (insert j s) + x = 2 ^ j - 1 + (value s + (x + 1)) := by
      rw [show value (insert j s) = 2 ^ j + value s by simp [value, hn]]
      omega
    rw [eq, gap_step _ _ (by omega), ih _ low (by omega),
      show x + 1 + s.card = x + (s.card + 1) by omega]
    simp [weight, hn, add_assoc]

/-- A short consecutive interval with one gap realizes any required sum
in the middle range, using a fixed number of bits. -/
private lemma padding (b R : ℕ) (hb : 4000 ≤ b) (hl : 104 * b ≤ R) (hu : R ≤ 275 * b) :
    ∃ p : Finset ℕ, p.card = 400 ∧ weight p = R ∧ ∀ i ∈ p, b / 8 ≤ i ∧ i < b := by
  let u := (R - 79800) / 400
  let v := (R - 79800) % 400
  let t := (range 401).image (fun i => u + i)
  let j := u + (400 - v)
  have inj : Function.Injective (fun i => u + i) := by intro i k e; dsimp at e; omega
  have hj : j ∈ t :=
    mem_image.mpr ⟨400 - v, mem_range.mpr (by omega), rfl⟩
  refine ⟨t.erase j, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem hj, card_image_of_injective _ inj, card_range]
  · have eq : weight t = 401 * u + 80200 := by
      unfold weight t
      rw [sum_image inj.injOn, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id]
    have h := add_sum_erase t (fun i => i) hj
    change j + weight (t.erase j) = weight t at h
    unfold j v u at *
    omega
  · intro i hi
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_of_mem_erase hi)
    rw [mem_range] at hc
    unfold u
    omega

private def start (b i : ℕ) := b + 12 * i
private def quota (t i : ℕ) := if i < t then 8 else 3
private def baseline (b t m : ℕ) := ∑ i ∈ range m, start b i * quota t i

private lemma one_block (b t m : ℕ) :
    ∃ C : Finset (Finset ℕ), 128 ≤ C.card ∧
      ∀ s ∈ C, (∀ j ∈ s, start b m ≤ j ∧ j < start b (m + 1)) ∧ s.card ≤ 8 ∧
        start b m * quota t m ≤ weight s ∧ weight s ≤ start b m * quota t m + 88 := by
  let I := Ico (start b m) (start b (m + 1))
  have len : I.card = 12 := by rw [Nat.card_Ico]; unfold start; omega
  have q : quota t m = 3 ∨ quota t m = 8 := by unfold quota; split <;> simp
  refine ⟨I.powersetCard (quota t m), ?_, ?_⟩
  · rw [card_powersetCard, len]
    rcases q with h | h <;> rw [h] <;> decide
  · intro s hs
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
    have within := fun j hj => mem_Ico.mp (sub (show j ∈ s from hj))
    have lb := sum_le_sum (s := s) (f := fun _ => start b m) (g := fun j => j)
      (fun j hj => (within j hj).1)
    have ub := sum_le_card_nsmul s (fun j => j) (start b m + 11) (by
      intro j hj
      have := (within j hj).2
      unfold start at *
      omega)
    rw [sum_const, smul_eq_mul, size, Nat.mul_comm] at lb
    rw [smul_eq_mul, size, Nat.mul_comm, Nat.add_mul] at ub
    exact ⟨within, by omega, lb, by unfold weight; omega⟩

private lemma undo {a b : Finset ℕ} {k : ℕ} (lo : ∀ j ∈ a, j < k)
    (hi : ∀ j ∈ b, k ≤ j) : ((a ∪ b).filter (· < k), (a ∪ b).filter (k ≤ ·)) = (a, b) := by
  have p : ∀ j ∈ a, ¬k ≤ j := fun j hj => not_le.mpr (lo j hj)
  have q : ∀ j ∈ b, ¬j < k := fun j hj => not_lt.mpr (hi j hj)
  rw [filter_union, filter_union, filter_true_of_mem lo, filter_true_of_mem hi,
    filter_false_of_mem p, filter_false_of_mem q, union_empty, empty_union]

/-- Independent blocks of twelve bits give seven free binary choices each. -/
private lemma high_sets (b t m : ℕ) :
    ∃ C : Finset (Finset ℕ), 128 ^ m ≤ C.card ∧
      ∀ s ∈ C, (∀ j ∈ s, b ≤ j ∧ j < start b m) ∧ s.card ≤ 8 * m ∧
        baseline b t m ≤ weight s ∧ weight s ≤ baseline b t m + 88 * m := by
  induction m with
  | zero => exact ⟨{∅}, by simp, by simp [weight, baseline]⟩
  | succ m ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, hB, hb⟩ := one_block b t m
    let join := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2
    have inj : Set.InjOn join ↑(A ×ˢ B) := by
      rintro ⟨a, c⟩ h ⟨d, f⟩ h' eq
      obtain ⟨a₁, c₁⟩ := mem_product.mp h
      obtain ⟨d₁, f₁⟩ := mem_product.mp h'
      have recover_pair {x y} (hx : x ∈ A) (hy : y ∈ B) :=
        undo (k := start b m) (a := x) (b := y)
          (fun j h => ((ha x hx).1 j h).2) (fun j h => ((hb y hy).1 j h).1)
      change a ∪ c = d ∪ f at eq
      rw [← recover_pair a₁ c₁, ← recover_pair d₁ f₁, eq]
    refine ⟨(A ×ˢ B).image join, ?_, ?_⟩
    · rw [card_image_iff.mpr inj, card_product, pow_succ]
      exact Nat.mul_le_mul hA hB
    · intro s hs
      obtain ⟨⟨a, c⟩, h, rfl⟩ := mem_image.mp hs
      obtain ⟨a₁, c₁⟩ := mem_product.mp h
      obtain ⟨pa, ca, la, ua⟩ := ha a a₁
      obtain ⟨pc, cc, lc, uc⟩ := hb c c₁
      have dis : Disjoint a c := disjoint_left.mpr fun j h₁ h₂ =>
        not_lt_of_ge (pc j h₂).1 (pa j h₁).2
      change (∀ j ∈ a ∪ c, _) ∧ (a ∪ c).card ≤ _ ∧ _ ≤ weight (a ∪ c) ∧ weight (a ∪ c) ≤ _
      rw [card_union_of_disjoint dis, show weight (a ∪ c) = weight a + weight c from sum_union dis,
        show baseline b t (m + 1) = baseline b t m + start b m * quota t m from
          sum_range_succ _ _]
      refine ⟨?_, by omega, by omega, by omega⟩
      intro j hj
      rcases mem_union.mp hj with h | h
      · have := pa j h
        unfold start at *
        omega
      · have := pc j h
        unfold start at *
        omega

private lemma baseline_step {t b : ℕ} (h : t < b) :
    baseline b (t + 1) b = baseline b t b + 5 * start b t := by
  have eq (i : ℕ) : start b i * quota (t + 1) i =
      start b i * quota t i + if i = t then 5 * start b i else 0 := by
    unfold quota
    split_ifs <;> omega
  unfold baseline
  simp only [eq, sum_add_distrib, sum_ite_eq', mem_range, h, if_true]

private lemma bracket (b P : ℕ) (hb : 4000 ≤ b) (hl : 24 * b ^ 2 ≤ P)
    (hu : P ≤ 48 * b ^ 2) :
    ∃ t, baseline b t b + 210 * b ≤ P ∧ P ≤ baseline b t b + 275 * b := by
  have mass (m : ℕ) : (∑ i ∈ range m, start b i) + 6 * m = m * b + 6 * m ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, start]
      nlinarith
  have low : baseline b 0 b = (∑ i ∈ range b, start b i) * 3 := by
    simp [baseline, quota, sum_mul]
  have high : baseline b b b = (∑ i ∈ range b, start b i) * 8 := by
    rw [baseline, sum_mul]
    exact sum_congr rfl (fun i hi => by simp [quota, mem_range.mp hi])
  let ok (t : ℕ) := baseline b t b + 210 * b ≤ P
  have first : ok 0 := by
    unfold ok
    rw [low]
    nlinarith [mass b]
  have last : ¬ok b := by
    unfold ok
    rw [high]
    nlinarith [mass b]
  let t := Nat.findGreatest ok b
  have ht : ok t := Nat.findGreatest_spec (Nat.zero_le b) first
  have lt : t < b := lt_of_le_of_ne (Nat.findGreatest_le _) (fun e => last (e ▸ ht))
  have hnext : ¬ok (t + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self t) lt
  refine ⟨t, ht, ?_⟩
  unfold ok at hnext
  rw [baseline_step lt, start] at hnext
  omega

private lemma space_bits (b : ℕ) (hb : 4000 ≤ b) : 48 * b ^ 2 < 2 ^ (b / 8) := by
  have aux (k : ℕ) (h : 50 ≤ k) : 48 * (8 * k + 8) ^ 2 < 2 ^ k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2 : ℕ) k]
      nlinarith [Nat.mul_le_mul_right k hk]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (aux (b / 8) (by omega))

/-- A082396. We require a positive denominator. -/
def Hit (n : ℕ) : Prop := 0 < n ∧ 0 < gap n ∧ gap n ∣ n

/-- Reading the high bits recovers the original free choice, even though
the low bits used to complete it depend on that choice. -/
private def high (b n : ℕ) := n.bitIndices.toFinset.filter (b ≤ ·)

private lemma complete (b : ℕ) (hb : 4000 ≤ b) (q : ℕ)
    (hp : 2 ^ q ≤ 48 * b ^ 2) (s : Finset ℕ)
    (loc : ∀ i ∈ s, b ≤ i ∧ i < 13 * b) (size : s.card ≤ 8 * b)
    (below : weight s + 122 * b ≤ 2 ^ q) (above : 2 ^ q ≤ weight s + 275 * b) :
    ∃ n, n < 2 ^ (13 * b) ∧ Hit n ∧ high b n = s := by
  let K := s.card + 400
  have small : gap K ≤ 18 * b := by
    unfold gap K
    omega
  let R := 2 ^ q - weight s - gap K
  obtain ⟨p, pc, pw, hp'⟩ := padding b R hb (by unfold R; omega) (by unfold R; omega)
  have dis : Disjoint p s := disjoint_left.mpr fun j hj h =>
    not_lt_of_ge (loc j h).1 (hp' j hj).2
  have loc' (i : ℕ) (h : i ∈ p ∪ s) : b / 8 ≤ i ∧ i < 13 * b := by
    rcases mem_union.mp h with h | h
    · have := hp' i h
      omega
    · have := loc i h
      omega
  have room := space_bits b hb
  have kp : K < 2 ^ (b / 8) := by
    have : 8 * b + 400 ≤ 48 * b ^ 2 := by nlinarith
    unfold K
    omega
  have card : (p ∪ s).card = K := by rw [card_union_of_disjoint dis, pc, add_comm]
  have lo := fun i h => (loc' i h).1
  have hgap : gap (value (p ∪ s)) = 2 ^ q := by
    have g := binary (p ∪ s) (b / 8) 0 lo (by omega)
    rw [Nat.add_zero, zero_add, card, show weight (p ∪ s) = weight p + weight s
      from sum_union dis, pw] at g
    unfold R at g
    omega
  refine ⟨value (p ∪ s), ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := ceiling (p ∪ s) (a := b / 8) (m := 13 * b) (by omega) lo
      (fun i h => (loc' i h).2)
    omega
  · have h := Nat.two_pow_pos q
    unfold gap at hgap
    omega
  · rw [hgap]
    positivity
  · rw [hgap]
    have qle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hp.trans room.le)
    exact dvd_sum fun i hi => pow_dvd_pow 2 (qle.trans (lo i hi))
  · rw [high, recover]
    exact congrArg Prod.snd (undo (fun i h => (hp' i h).2) (fun i h => (loc i h).1))

instance : DecidablePred Hit := fun n => by unfold Hit; infer_instance

theorem abundance (b : ℕ) (hb : 4000 ≤ b) : 2 ^ (7 * b) ≤ Nat.count Hit (2 ^ (13 * b)) := by
  let q := Nat.log 2 (24 * b ^ 2) + 1
  have lower : 24 * b ^ 2 ≤ 2 ^ q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have upper : 2 ^ q ≤ 48 * b ^ 2 := by
    unfold q
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show 24 * b ^ 2 ≠ 0 by positivity)
    omega
  obtain ⟨t, lb, ub⟩ := bracket b (2 ^ q) hb lower upper
  obtain ⟨C, card, hc⟩ := high_sets b t b
  rw [Nat.count_eq_card_filter_range, pow_mul]
  refine card.trans (le_trans (card_le_card (t := ((range (2 ^ (13 * b))).filter Hit).image
    (high b)) ?_) card_image_le)
  intro s hs
  obtain ⟨loc, size, h₁, h₂⟩ := hc s hs
  rw [show start b b = 13 * b by unfold start; omega] at loc
  obtain ⟨n, hn, ok, eq⟩ := complete b hb q upper s loc size (by omega) (by omega)
  exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr hn, ok⟩, eq⟩

theorem infinite : (Set.ofPred Hit).Infinite := by
  intro h
  let b := h.toFinset.card + 4000
  have := (abundance b (by unfold b; omega)).trans (Nat.count_le_card h _)
  have := Nat.lt_two_pow_self (n := 7 * b)
  unfold b at *
  omega

/-- A082396 uses one-based indices. -/
noncomputable def term (k : ℕ) := Nat.nth Hit (k - 1)

theorem hit_term (k : ℕ) : Hit (term k) := Nat.nth_mem_of_infinite infinite _

theorem rate (j k : ℕ) (hk : 128 ^ (4000 + j) ≤ k) : 2 ^ j * term k < k ^ 2 := by
  let b := Nat.log 128 k
  have hb : 4000 + j ≤ b := Nat.le_log_of_pow_le (by decide) hk
  have pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  have lower : 128 ^ b ≤ k := Nat.pow_log_le_self 128 pos.ne'
  have upper : k < 2 ^ (7 * (b + 1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 128) _
  have bound : term k < 2 ^ (13 * (b + 1)) := by
    exact Nat.nth_lt_of_lt_count ((Nat.sub_le k 1).trans_lt
      (upper.trans_le (abundance (b + 1) (by omega))))
  calc
    _ < 2 ^ j * 2 ^ (13 * (b + 1)) := Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos _)
    _ = 2 ^ (j + 13 * (b + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (7 * b * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (128 ^ b) ^ 2 := by rw [pow_mul, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left lower _

theorem zero_limit : Tendsto (fun k : ℕ => (term k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun k =>
    lt_of_lt_of_le ha (by positivity), ?_⟩
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (128 ^ (4000 + j))] with k hk
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  refine lt_trans ?_ hj
  have h : ((j : ℝ) + 1) * term k < (k : ℝ) ^ 2 := by
    exact_mod_cast lt_of_le_of_lt
      (Nat.mul_le_mul_right (term k) (Nat.lt_two_pow_self (n := j))) (rate j k hk)
  field_simp
  nlinarith

/-- The extra logarithm in A082851 still leaves a vanishing error. -/
theorem normalized :
    Tendsto (fun n : ℕ => (gap n : ℝ) * Real.log n / Real.sqrt n) atTop (𝓝 0) := by
  let m := Nat.log 2
  have grows : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2 ^ k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hr : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  have vanishes := ((tendsto_pow_const_div_const_pow_of_one_lt 3 hr).comp grows).const_mul
    (8 * Real.log 2)
  rw [mul_zero] at vanishes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    exact div_nonneg (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hm : (1 : ℝ) ≤ m n := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ 1 ≤ n by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have top : n < 2 ^ (m n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hgap : (gap n : ℝ) ≤ ((m n : ℝ) + 1) ^ 2 := by
    exact_mod_cast gap_bound _ _ top
  have hlog : Real.log n ≤ ((m n : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < n by linarith)
      (show (n : ℝ) ≤ 2 ^ (m n + 1) by exact_mod_cast top.le)
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using h
  have hroot : Real.sqrt 2 ^ m n ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hp := Real.log_nonneg hn'
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  calc
    _ ≤ (((m n : ℝ) + 1) ^ 2 * (((m n : ℝ) + 1) * Real.log 2)) / Real.sqrt 2 ^ m n :=
      div_le_div₀ (by positivity) (mul_le_mul hgap hlog hp (by positivity)) (by positivity) hroot
    _ = ((m n : ℝ) + 1) ^ 3 * Real.log 2 / Real.sqrt 2 ^ m n := by ring
    _ ≤ (2 * (m n : ℝ)) ^ 3 * Real.log 2 / Real.sqrt 2 ^ m n := by
      gcongr
      linarith
    _ = _ := by simp only [Function.comp_apply]; ring

theorem discrepancy :
    Tendsto (fun n : ℕ => (2 - (total n : ℝ) / n) * Real.sqrt n * Real.log n)
      atTop (𝓝 0) := by
  refine normalized.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hn'
  have he := Real.sq_sqrt hn'.le
  have hu := (bounds n n Nat.lt_two_pow_self).1
  simp only [gap, Nat.cast_sub hu, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  rw [he]
  ring

end RulerSums
