import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-!
# Maximal sum along a chain of multiplicity multisets

A325413, Gus Wiseman. A partition is a multiset of positive integers.
After two steps the sum of the parts is the original number of distinct
parts. The triangular lower bound on their total lets us induct on mass.
-/

namespace MultiplicitySum

open Multiset

variable {p : Multiset ℕ} {x : ℕ}

def Positive (p : Multiset ℕ) : Prop := ∀ x ∈ p, 0 < x

/-- Take one count for each distinct entry. Equal counts are retained. -/
def step (p : Multiset ℕ) : Multiset ℕ := p.dedup.map (fun x => p.count x)

@[simp] theorem step_card (p : Multiset ℕ) : (step p).card = p.dedup.card := card_map _ _

@[simp] theorem step_sum (p : Multiset ℕ) : (step p).sum = p.card := by
  simpa only [step, Finset.sum_eq_multiset_sum, toFinset_val] using toFinset_sum_count_eq p

theorem step_positive (p : Multiset ℕ) : Positive (step p) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact count_pos.mpr (mem_dedup.mp hy)

private theorem min_sum (hp : Positive p) : p.card ≤ p.sum := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    have hx := hp x (mem_cons_self ..)
    specialize ih (fun y hy => hp y (mem_cons_of_mem hy))
    rw [sum_cons, card_cons]
    omega

private theorem zero_excess (hp : Positive p) (he : p.sum = p.card) :
    ∀ x ∈ p, x = 1 := by
  intro x hx
  have := min_sum (p := p.erase x) (fun y hy => hp y (mem_of_mem_erase hy))
  have eq := congrArg Multiset.sum (cons_erase hx)
  rw [sum_cons] at eq
  rw [card_erase_of_mem hx, Nat.pred_eq_sub_one] at this
  have := hp _ hx
  omega

private theorem largest (hp : Positive p) (hd : p.Nodup) (hc : 0 < p.card) :
    ∃ x ∈ p, p.card ≤ x := by
  by_contra! h
  have sub : p.toFinset ⊆ (Finset.range p.card).erase 0 := by
    intro x hx
    have hx' := mem_toFinset.mp hx
    exact Finset.mem_erase.mpr ⟨(hp x hx').ne', Finset.mem_range.mpr (h x hx')⟩
  have := Finset.card_le_card sub
  rw [card_toFinset, dedup_eq_self.mpr hd, Finset.card_erase_of_mem (Finset.mem_range.mpr hc),
    Finset.card_range] at this
  omega

private theorem triangular (hp : Positive p) (hd : p.Nodup) :
    p.card * (p.card + 1) ≤ 2 * p.sum := by
  induction p using Multiset.strongInductionOn with
  | ih p ih =>
    rcases Nat.eq_zero_or_pos p.card with e|e
    · simp [e]
    obtain ⟨x, hx, he⟩ := largest hp hd e
    have ht := ih (p.erase x) (erase_lt.mpr hx)
      (fun y hy => hp y (mem_of_mem_erase hy)) (hd.erase x)
    have eq := congrArg Multiset.sum (cons_erase hx)
    rw [sum_cons] at eq
    have hpred : p.card.pred + 1 = p.card := Nat.succ_pred_eq_of_pos e
    rw [card_erase_of_mem hx, hpred] at ht
    nlinarith

/-- With r distinct sizes, the excess over the length is at least r(r-1)/2. -/
private theorem budget (hp : Positive p) :
    p.dedup.card * (p.dedup.card + 1) + 2 * p.card ≤ 2 * p.sum + 2 * p.dedup.card := by
  obtain ⟨t, eq⟩ := exists_add_of_le (dedup_le p)
  have ht := min_sum (p := t) (fun x hx => hp x (by rw [eq]; exact mem_add.mpr (.inr hx)))
  have hd := triangular (p := p.dedup) (fun x hx => hp x (mem_dedup.mp hx)) (nodup_dedup _)
  have h₁ := congrArg Multiset.sum eq
  have h₂ := congrArg Multiset.card eq
  rw [sum_add] at h₁
  rw [card_add] at h₂
  omega

private theorem decreases (hp : Positive p) (hl : 2 ≤ p.card) :
    (step p).sum + (step p).card < p.sum + p.card := by
  rw [step_sum, step_card]
  have := budget hp
  have := card_le_card (dedup_le p)
  have := min_sum hp
  by_cases h : 2 ≤ p.dedup.card
  · nlinarith
  · omega

/-- Total length up to and including the singleton. The empty partition scores zero. -/
def score (p : Multiset ℕ) : ℕ :=
  if _h : 2 ≤ p.card ∧ 0 ∉ p then p.card + score (step p) else p.card
termination_by p.sum + p.card
decreasing_by
  exact decreases (fun x hx => Nat.pos_of_ne_zero (fun e => _h.2 (e ▸ hx))) _h.1

theorem score_step (hp : Positive p) (hl : 2 ≤ p.card) :
    score p = p.card + score (step p) := by
  rw [score, dif_pos ⟨hl, fun h => (hp 0 h).false⟩]

private theorem terminal (hl : p.card ≤ 1) : score p = p.card := by
  rw [score, dif_neg (by omega)]

/-- At the minimum cost for four distinct sizes only ones may repeat.
The next partition then has at most two distinct entries. -/
private theorem exact_cost (hp : Positive p) (hr : p.dedup.card = 4)
    (he : p.sum = p.card + 6) : (step p).dedup.card ≤ 2 := by
  obtain ⟨t, eq⟩ := exists_add_of_le (dedup_le p)
  have pos : Positive t := fun x hx => hp x (by rw [eq]; exact mem_add.mpr (.inr hx))
  have hd := triangular (p := p.dedup) (fun x hx => hp x (mem_dedup.mp hx)) (nodup_dedup _)
  rw [hr] at hd
  have h₁ := congrArg Multiset.sum eq
  have h₂ := congrArg Multiset.card eq
  rw [sum_add] at h₁
  rw [card_add] at h₂
  have hz := min_sum pos
  have same := zero_excess pos (by omega)
  have sub : (step p).toFinset ⊆ ({1, p.count 1} : Finset ℕ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (show x ∈ p.dedup.map (fun a => p.count a) from
      mem_toFinset.mp hx)
    by_cases hy1 : y = 1
    · simp [hy1]
    have hyt : y ∉ t := fun h => hy1 (same _ h)
    have one : p.count y = 1 := by
      have hc := congrArg (count y) eq
      rw [count_add, count_eq_one_of_mem (nodup_dedup _) hy, count_eq_zero_of_notMem hyt] at hc
      exact hc
    simp [one]
  have h := Finset.card_le_card sub
  rw [card_toFinset] at h
  exact h.trans (Finset.card_le_two)

private theorem distinct_parts (hl : 2 ≤ p.card)
    (hd : p.dedup.card = p.card) : score (step p) = p.card + 1 := by
  have hl' : (step p).card = p.card := (step_card p).trans hd
  have same := zero_excess (step_positive p) (by rw [step_sum, hl'])
  have hs : (step (step p)).card ≤ 1 := by
    have sub : (step p).toFinset ⊆ ({1} : Finset ℕ) :=
      fun x hx => Finset.mem_singleton.mpr (same _ (mem_toFinset.mp hx))
    simpa only [step_card, card_toFinset, Finset.card_singleton] using Finset.card_le_card sub
  have hs' : 0 < (step (step p)).card := by
    by_contra! h
    have := card_eq_zero.mp (show (step (step p)).card = 0 by omega)
    have := congrArg Multiset.sum this
    simp only [step_sum, sum_zero, hl'] at this
    omega
  rw [score_step (step_positive p) (by omega), terminal hs, hl']
  omega

/-- The exact maximum, with the small values separated. -/
def best (n : ℕ) : ℕ :=
  if n ≤ 1 then n else if n ≤ 3 then 2 * n - 1 else if n ≤ 6 then n + 4 else n + 5

private theorem bounds (n : ℕ) : n ≤ best n ∧ best n ≤ n + 5 := by
  unfold best
  split_ifs <;> omega

/-- Two steps replace the original mass by the number of distinct parts. -/
theorem upper (n : ℕ) (hp : Positive p) (he : p.sum = n) : score p ≤ best n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hsize := min_sum hp
    have hcost := budget hp
    have hcard := card_le_card (dedup_le p)
    have hb := (bounds n).1
    by_cases hl : p.card ≤ 1
    · rw [terminal hl]; omega
    rw [score_step hp (by omega)]
    by_cases hr : p.dedup.card ≤ 1
    · rw [terminal (by rw [step_card]; omega), step_card]
      unfold best
      split_ifs <;> omega
    have hr' : p.dedup.card < n := by nlinarith
    have hs := ih p.dedup.card hr' (step_positive (step p)) (by rw [step_sum, step_card])
    rw [score_step (step_positive p) (by rw [step_card]; omega), step_card]
    rcases lt_trichotomy p.dedup.card 4 with small|four|large
    · by_cases two : p.dedup.card = 2
      · rw [two] at hs hcost ⊢
        change score (step (step p)) ≤ 3 at hs
        by_cases low : n ≤ 3
        · have le : score (step p) = p.card + 1 := distinct_parts (by omega) (by omega)
          rw [score_step (step_positive p) (by rw [step_card]; omega), step_card, two] at le
          rw [show n = 3 by omega, show best 3 = 5 by decide]
          omega
        unfold best
        split_ifs <;> omega
      have three : p.dedup.card = 3 := by omega
      rw [three] at hs hcost ⊢
      change score (step (step p)) ≤ 5 at hs
      by_cases low : n ≤ 6
      · have le : score (step p) = p.card + 1 := distinct_parts (by omega) (by omega)
        rw [score_step (step_positive p) (by rw [step_card]; omega), step_card, three] at le
        rw [show n = 6 by omega, show best 6 = 10 by decide]
        omega
      · unfold best; split_ifs <;> omega
    · rw [four] at hs hcost ⊢
      change score (step (step p)) ≤ 8 at hs
      have hn : best n = n + 5 := by unfold best; split_ifs <;> omega
      rw [hn]
      by_cases spare : p.card + 6 < n
      · omega
      have hq := exact_cost hp four (by omega)
      rw [← step_card (step p)] at hq
      by_cases term : (step (step p)).card ≤ 1
      · rw [terminal term]; omega
      have h₂ := ih 2 (by omega) (step_positive (step (step p))) (by rw [step_sum]; omega)
      change score (step (step (step p))) ≤ 3 at h₂
      rw [score_step (step_positive _) (by omega)]
      omega
    · have wide : p.card + 2 * p.dedup.card ≤ n := by nlinarith
      have := (bounds p.dedup.card).2
      unfold best
      split_ifs <;> omega


private theorem pair_score (hx : 2 ≤ x) : score (1 ::ₘ {x}) = 5 := by
  have pos : Positive (1 ::ₘ {x}) := by
    intro y hy
    simp at hy
    omega
  have len : (1 ::ₘ {x}).card = 2 := by simp
  rw [score_step pos len.ge, distinct_parts len.ge, len]
  simp [show 1 ≠ x by omega]

private theorem repeated (hx : 2 ≤ x) : score (1 ::ₘ 1 ::ₘ {x}) = 8 := by
  have pos : Positive (1 ::ₘ 1 ::ₘ {x}) := by
    intro y hy
    simp at hy
    omega
  have h : step (1 ::ₘ 1 ::ₘ {x}) = 1 ::ₘ {(2 : ℕ)} := by
    rw [step, dedup_cons_of_mem (by simp), dedup_cons_of_notMem (by simp; omega)]
    simp [count_cons, show x ≠ 1 by omega, show 1 ≠ x by omega]
    exact cons_swap 2 1 0
  rw [score_step pos (by simp), h, pair_score le_rfl]
  simp

private theorem ones (hx : 1 ≤ x) : (replicate x 1).dedup = ({1} : Multiset ℕ) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  clear hx
  induction y with
  | zero => simp
  | succ y ih =>
    rw [replicate_succ, dedup_cons_of_mem, ih]
    simp

/-- The eventual extremizer has one 3, one 2, and n - 5 ones. -/
theorem attained (n : ℕ) : ∃ p, Positive p ∧ p.sum = n ∧ score p = best n := by
  by_cases large : 7 ≤ n
  · let k := n - 5
    have hk : 2 ≤ k := by unfold k; omega
    let p := 3 ::ₘ 2 ::ₘ replicate k 1
    have pos : Positive p := by
      intro x hx
      simp [p, mem_replicate] at hx
      omega
    have eq : step p = 1 ::ₘ 1 ::ₘ {k} := by
      rw [step, show p = 3 ::ₘ 2 ::ₘ replicate k 1 by rfl,
        dedup_cons_of_notMem (by simp [mem_replicate]),
        dedup_cons_of_notMem (by simp [mem_replicate]), ones (by omega)]
      simp [count_cons, count_replicate]
    refine ⟨p, pos, ?_, ?_⟩
    · simp [p, k]; omega
    · rw [score_step pos (by simp [p]), eq, repeated hk]
      simp [p, k, best, show ¬n ≤ 6 by omega, show ¬n ≤ 3 by omega, show ¬n ≤ 1 by omega]
      omega
  by_cases mid : 4 ≤ n
  · let k := n - 2
    have hk : 2 ≤ k := by unfold k; omega
    let p := 2 ::ₘ replicate k 1
    have pos : Positive p := by
      intro x hx
      simp [p, mem_replicate] at hx
      omega
    have eq : step p = 1 ::ₘ {k} := by
      rw [step, show p = 2 ::ₘ replicate k 1 by rfl,
        dedup_cons_of_notMem (by simp [mem_replicate]), ones (by omega)]
      simp [count_cons, count_replicate]
    refine ⟨p, pos, ?_, ?_⟩
    · simp [p, k]; omega
    · rw [score_step pos (by simp [p]; omega), eq, pair_score hk]
      simp [p, k, best, show n ≤ 6 by omega, show ¬n ≤ 3 by omega, show ¬n ≤ 1 by omega]
      omega
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases c with rfl|rfl|rfl|rfl
  · exact ⟨0, by simp [Positive], by simp, by rw [terminal (by simp)]; rfl⟩
  · exact ⟨{1}, by simp [Positive], by simp, by rw [terminal (by simp)]; rfl⟩
  · have pos : Positive (1 ::ₘ {1}) := by simp [Positive]
    refine ⟨1 ::ₘ {1}, pos, by simp, ?_⟩
    rw [score_step pos (by simp), terminal (by simp)]
    simp [best]
  · exact ⟨1 ::ₘ {2}, by simp [Positive], by simp, pair_score le_rfl⟩

def IsMaximum (n s : ℕ) : Prop :=
  (∃ p, Positive p ∧ p.sum = n ∧ score p = s) ∧ ∀ q, Positive q → q.sum = n → score q ≤ s

theorem maximum (n s : ℕ) : IsMaximum n s ↔ s = best n := by
  constructor
  · rintro ⟨⟨p, hp, he, rfl⟩, h⟩
    obtain ⟨q, hq, hsum, hs⟩ := attained n
    exact (upper n hp he).antisymm (hs ▸ h q hq hsum)
  · rintro rfl
    exact ⟨attained n, fun _ hp he => upper n hp he⟩

/-- The complete set of omissions conjectured in A325413. -/
theorem range_iff (s : ℕ) :
    (∃ n, IsMaximum n s) ↔ s ∉ ([2, 4, 6, 7, 11] : List ℕ) := by
  simp only [maximum, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨n, rfl⟩
    unfold best
    split_ifs <;> omega
  · intro h
    by_cases large : 12 ≤ s
    · exact ⟨s - 5, by unfold best; split_ifs <;> omega⟩
    by_cases mid : 8 ≤ s
    · exact ⟨s - 4, by unfold best; split_ifs <;> omega⟩
    have : s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩


end MultiplicitySum
