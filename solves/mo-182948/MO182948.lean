import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Uniform balanced words with at least one full window

MathOverflow 182948 asks for two probabilities. We count the words in
each event by a finite recurrence on multiplicities and capped ages.
The state detects a first occurrence even if windows overlap.
-/

namespace FullWindows

open Finset

variable {a : ℕ}

def words (a : ℕ) : ℕ → Finset (List (Fin a))
  | 0 => {[]}
  | n + 1 => univ.biUnion fun x => (words a n).image fun w => w ++ [x]

theorem mem_words (n : ℕ) (w : List (Fin a)) : w ∈ words a n ↔ w.length = n := by
  induction w using List.reverseRecOn generalizing n with
  | nil =>
    cases n <;> simp [words]
  | append_singleton w x ih =>
    cases n with
    | zero => simp [words]
    | succ n =>
      simp only [words, mem_biUnion, mem_univ, true_and, mem_image, List.length_append,
        List.length_singleton, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨y, u, hu, eq⟩
        rw [List.append_inj_left' eq rfl] at hu
        exact (ih n).mp hu
      · exact fun h => ⟨x, w, (ih n).mpr h, rfl⟩

private theorem sum_extend (n : ℕ) (f : List (Fin a) → ℕ) :
    ∑ w ∈ words a (n + 1), f w = ∑ x : Fin a, ∑ w ∈ words a n, f (w ++ [x]) := by
  rw [words, sum_biUnion]
  · refine sum_congr rfl fun x _ => sum_image ?_
    exact fun _ _ _ _ e => List.append_cancel_right e
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro _ hi hj
  obtain ⟨s, _, rfl⟩ := mem_image.mp hi
  obtain ⟨t, _, eq⟩ := mem_image.mp hj
  have h := List.append_inj_right eq (by
    have h := congrArg List.length eq
    simpa using h)
  exact hij (by simpa using h.symm)

/-- A window must have its full prescribed length. -/
def Window (m : ℕ) (test : List (Fin a) → Prop) (w : List (Fin a)) : Prop :=
  ∃ i : ℕ, i + m ≤ w.length ∧ test ((w.drop i).take m)

def Covers (w : List (Fin a)) : Prop := ∀ x, x ∈ w

theorem short_iff (w : List (Fin a)) : Window a List.Nodup w ↔ Window a Covers w := by
  have key (u : List (Fin a)) (h : u.length = a) : u.Nodup ↔ Covers u := by
    have t : u.toFinset.card = u.length ↔ u.Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
      rfl
    rw [← t, h.trans (Fintype.card_fin a).symm, card_eq_iff_eq_univ]
    simp [Covers, Finset.eq_univ_iff_forall]
  unfold Window
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply key
  rw [List.length_take, List.length_drop]
  omega

private theorem window_cons (m : ℕ) (x : Fin a) (w : List (Fin a)) :
    Window m Covers (x :: w) ↔
      Window m Covers w ∨ (m ≤ w.length + 1 ∧ Covers ((x :: w).take m)) := by
  constructor
  · rintro ⟨_ | i, h, sub⟩
    · exact .inr ⟨by simpa using h, sub⟩
    · exact .inl ⟨i, by simp only [List.length_cons] at h; omega, by simpa using sub⟩
  · rintro (⟨i, h, sub⟩ | ⟨h, sub⟩)
    · exact ⟨i + 1, by simp; omega, by simpa using sub⟩
    · exact ⟨0, by simpa using h, sub⟩

/-- Information needed from the suffix already generated, scanning right to left. -/
structure State (a : ℕ) where
  len : ℕ
  used : Fin a → ℕ
  age : Fin a → ℕ
  hit : Bool

def start (a m : ℕ) : State a := ⟨0, fun _ => 0, fun _ => m, false⟩

def after (m : ℕ) (s : State a) (x y : Fin a) : ℕ :=
  if x = y then 0 else min m (s.age y + 1)

def step (m : ℕ) (s : State a) (x : Fin a) : State a where
  len := s.len + 1
  used y := s.used y + if x = y then 1 else 0
  age := after m s x
  hit := s.hit || decide (m ≤ s.len + 1 ∧ ∀ y, after m s x y < m)

/-- The age of a letter specifies exactly which prefixes of length at most m see it. -/
structure Represents (m : ℕ) (s : State a) (w : List (Fin a)) : Prop where
  length_eq : s.len = w.length
  count_eq : ∀ x, s.used x = w.count x
  age_lt : ∀ x j, j ≤ m → (s.age x < j ↔ x ∈ w.take j)
  hit_iff : s.hit = true ↔ Window m Covers w

theorem initial {m : ℕ} (hm : 0 < m) : Represents m (start a m) [] := by
  constructor
  · rfl
  · simp [start]
  · intro x j hj
    simp [start, not_lt.mpr hj]
  · simp [start, Window, hm.ne']

theorem transition {m : ℕ} {s : State a} {w : List (Fin a)}
    (h : Represents m s w) (x : Fin a) : Represents m (step m s x) (x :: w) := by
  have ages (y : Fin a) (j : ℕ) (hj : j ≤ m) :
      after m s x y < j ↔ y ∈ (x :: w).take j := by
    cases j with
    | zero => simp
    | succ j =>
      by_cases he : x = y
      · simp [he, after]
      · simp [after, he, Ne.symm he, not_lt.mpr hj, h.age_lt y j (by omega)]
  constructor
  · simp [step, h.length_eq]
  · intro y
    simp [step, List.count_cons, h.count_eq]
  · exact ages
  · simp only [step, Bool.or_eq_true, decide_eq_true_eq, h.hit_iff, h.length_eq, window_cons]
    simp only [Covers, ages _ m le_rfl]

/-- Evaluation on a finite state graph. Equal states at equal depth share continuations. -/
def ways (m : ℕ) (score : State a → ℕ) : ℕ → State a → ℕ
  | 0, s => score s
  | n + 1, s => ∑ x : Fin a, ways m score n (step m s x)

/-- A counting identity valid for any terminal score read from the state. -/
theorem counts {m : ℕ} (score : State a → ℕ) (f : List (Fin a) → ℕ)
    (agree : ∀ s w, Represents m s w → score s = f w)
    (n : ℕ) (s : State a) (w : List (Fin a)) (h : Represents m s w) :
    ways m score n s = ∑ u ∈ words a n, f (u ++ w) := by
  induction n generalizing s w with
  | zero => simp [ways, words, agree s w h]
  | succ n ih =>
    rw [ways, sum_extend]
    refine sum_congr rfl fun x _ => ?_
    simpa using ih _ _ (transition h x)

def Balanced (b : ℕ) (w : List (Fin a)) : Prop := ∀ x, w.count x = b

instance (b : ℕ) (w : List (Fin a)) : Decidable (Balanced b w) := by
  unfold Balanced
  infer_instance

def sample (a b : ℕ) := (words a (a * b)).filter (Balanced b)

theorem mem_sample (b : ℕ) (w : List (Fin a)) :
    w ∈ sample a b ↔ w.length = a * b ∧ ∀ x, w.count x = b := by
  simp [sample, mem_words, Balanced]

private theorem blocks (b : ℕ) (u : List (Fin a)) :
    (u.flatMap (List.replicate b)).length = u.length * b ∧
      ∀ x, (u.flatMap (List.replicate b)).count x = u.count x * b := by
  induction u with
  | nil => simp
  | cons y w ih =>
    constructor
    · simp [ih.1, Nat.succ_mul, add_comm]
    intro x
    by_cases he : y = x <;>
      simp [List.count_replicate, ih.2, he, Nat.succ_mul, add_comm]

theorem sample_pos (a b : ℕ) : 0 < (sample a b).card := by
  let u := (univ : Finset (Fin a)).toList
  refine card_pos.mpr ⟨u.flatMap (List.replicate b), (mem_sample b _).mpr ⟨?_, ?_⟩⟩
  · simp [(blocks b u).1, u]
  intro x
  have h : u.count x = 1 := List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [u])
  rw [(blocks b u).2, h, one_mul]

/-- Select either all balanced words or only those with a full window. -/
def payoff (b : ℕ) (onlyHits : Bool) (s : State a) : ℕ :=
  if (∀ x, s.used x = b) ∧ (onlyHits = true → s.hit = true) then 1 else 0

def total (a b m : ℕ) (onlyHits : Bool) : ℕ :=
  ways m (payoff b onlyHits) (a * b) (start a m)

open scoped Classical in
noncomputable def event (a b m : ℕ) (test : List (Fin a) → Prop) :=
  (sample a b).filter (Window m test)

theorem count_all (a b : ℕ) {m : ℕ} (hm : 0 < m) :
    total a b m false = (sample a b).card := by
  have h := counts (payoff b false) (fun w : List (Fin a) => if Balanced b w then 1 else 0)
    (m := m) (by
      intro s w hw
      simp [payoff, Balanced, hw.count_eq]) (a * b) _ _ (initial hm)
  simpa [total, sample, card_filter] using h

theorem count_hits (a b : ℕ) {m : ℕ} (hm : 0 < m) :
    total a b m true = (event a b m Covers).card := by
  classical
  have h := counts (payoff b true)
    (fun w : List (Fin a) => if Balanced b w ∧ Window m Covers w then 1 else 0)
    (m := m) (by
      intro s w hw
      have eq : (∀ x, s.used x = b) ↔ Balanced b w := by simp [Balanced, hw.count_eq]
      simp [payoff, eq, hw.hit_iff]) (a * b) _ _ (initial hm)
  simpa [total, event, sample, filter_filter, card_filter] using h

/-- Uniform probability on words of prescribed multiplicity. -/
noncomputable def probability (a b m : ℕ) (test : List (Fin a) → Prop) : ℚ :=
  (event a b m test).card / ((sample a b).card : ℚ)

def ratio (a b m : ℕ) : ℚ :=
  total a b m true / (total a b m false : ℚ)

theorem denominator_pos (a b : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < total a b m false := by rw [count_all a b hm]; exact sample_pos a b

/-- The two answers for every positive alphabet size. This includes b = 1,
when the second requested window would be longer than the word. -/
theorem both {a : ℕ} (ha : 0 < a) (b : ℕ) :
    probability a b a List.Nodup = ratio a b a ∧
    probability a b (2 * a) Covers = ratio a b (2 * a) := by
  have h (m : ℕ) (hm : 0 < m) : probability a b m Covers = ratio a b m := by
    rw [ratio, count_all a b hm, count_hits a b hm]
    rfl
  have he : event a b a List.Nodup = event a b a Covers := by
    ext w
    simp only [event, mem_filter, short_iff]
  refine ⟨?_, h _ (by omega)⟩
  rw [← h a ha, probability, probability, he]

/-! ## State compression by relabeling -/

def rename (σ : Equiv.Perm (Fin a)) (s : State a) : State a :=
  ⟨s.len, s.used ∘ σ, s.age ∘ σ, s.hit⟩

private theorem step_rename (m : ℕ) (σ : Equiv.Perm (Fin a)) (s : State a) (x : Fin a) :
    step m (rename σ s) x = rename σ (step m s (σ x)) := by
  have age : after m (rename σ s) x = after m s (σ x) ∘ σ := by
    funext y
    simp [after, rename]
  have test : (∀ y, after m (rename σ s) x y < m) ↔ ∀ y, after m s (σ x) y < m := by
    rw [age]
    exact (σ.surjective.forall (p := fun y => after m s (σ x) y < m)).symm
  have use : (fun y => (rename σ s).used y + if x = y then 1 else 0) =
      (fun y => s.used y + if σ x = y then 1 else 0) ∘ σ := by
    funext y
    simp [rename]
  simp only [step, test]
  rw [use, age]
  rfl

/-- Memoization can use a sorted multiset of (used, age) pairs. The sum must
still count each possible next letter, including ties between identical pairs. -/
theorem invariant (m b : ℕ) (onlyHits : Bool) (σ : Equiv.Perm (Fin a)) (n : ℕ) (s : State a) :
    ways m (payoff b onlyHits) n (rename σ s) = ways m (payoff b onlyHits) n s := by
  induction n generalizing s with
  | zero =>
    have hz : (∀ x, (rename σ s).used x = b) ↔ ∀ x, s.used x = b :=
      (σ.surjective.forall (p := fun x => s.used x = b)).symm
    simp only [ways, payoff, hz]
    rfl
  | succ n ih =>
    rw [ways, ways]
    simp only [step_rename, ih]
    exact Equiv.sum_comp σ (fun x => ways m (payoff b onlyHits) n (step m s x))

end FullWindows
