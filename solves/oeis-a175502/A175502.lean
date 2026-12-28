import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push

/-!
# Quet's permutation with distinct unordered divisor-count pairs

The occurrence bound is valid for arbitrary colors, as long as the greedy
construction continues. Powers of two guarantee continuation for divisor counts.
Lean index 0 is the first term of A175502.
-/

open Finset

namespace GreedyPairs

/-- Either order of a pair counts as a repetition. Loops are allowed once. -/
def Repeats (u v x y : ℕ) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Legal continuation of the prefix through index i. -/
def Legal (c a : ℕ → ℕ) (i x : ℕ) : Prop :=
  0 < x ∧ (∀ j ≤ i, a j ≠ x) ∧
    ∀ j < i, ¬ Repeats (c (a j)) (c (a (j + 1))) (c (a i)) (c x)

structure Greedy (c a : ℕ → ℕ) : Prop where
  seed : a 0 = 1
  step (i : ℕ) : IsLeast {x | Legal c a i x} (a (i + 1))

variable {c a : ℕ → ℕ} {m n : ℕ}

lemma Greedy.positive (h : Greedy c a) (i : ℕ) : 0 < a i := by
  cases i with
  | zero => simp [h.seed]
  | succ i => exact (h.step i).1.1

lemma Greedy.injective (h : Greedy c a) : Function.Injective a := by
  have diff {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (h.step j).1.2.1 i (by omega)
  intro i j he
  rcases lt_trichotomy i j with l | e | r
  · exact (diff l he).elim
  · exact e
  · exact (diff r he.symm).elim

def edge (c a : ℕ → ℕ) (i : ℕ) := (c (a i), c (a (i + 1)))

lemma Greedy.edges (h : Greedy c a) : Function.Injective (edge c a) := by
  have diff {i j : ℕ} (hij : i < j) : edge c a i ≠ edge c a j := by
    intro he
    exact (h.step j).1.2.2 i hij (.inl (Prod.mk.inj he))
  intro i j he
  rcases lt_trichotomy i j with l | e | r
  · exact (diff l he).elim
  · exact e
  · exact (diff r he.symm).elim

/-- If the target m is still missing, any occurrence of its color had to
use a smaller integer. Substitution preserves every unordered-pair test. -/
lemma same_color (h : Greedy c a) (hm : 0 < m) (miss : ∀ j ≤ n, a j ≠ m)
    {i : ℕ} (hi : i ≤ n) (hc : c (a i) = c m) : a i < m := by
  apply lt_of_le_of_ne _ (miss i hi)
  cases i with
  | zero => rw [h.seed]; exact hm
  | succ i =>
    apply (h.step i).2
    refine ⟨hm, fun j hj => miss j (by omega), ?_⟩
    rw [← hc]
    exact (h.step i).1.2.2

def small (a : ℕ → ℕ) (m n : ℕ) := (range (n + 1)).filter fun i => a i < m

/-- Colors immediately before or after a smaller integer in the prefix.
Truncated subtraction and the neighbor after the prefix only enlarge this set. -/
def neighbors (c a : ℕ → ℕ) (m n : ℕ) :=
  (small a m n).image (fun i => c (a (i - 1))) ∪
    (small a m n).image (fun i => c (a (i + 1)))

lemma neighbor_count (h : Greedy c a) :
    (neighbors c a m n).card ≤ 2 * (m - 1) := by
  have hs : (small a m n).card ≤ (Ico 1 m).card := by
    apply card_le_card_of_injOn a _ h.injective.injOn
    intro i hi
    exact mem_Ico.mpr ⟨h.positive i, (mem_filter.mp hi).2⟩
  rw [Nat.card_Ico] at hs
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans hs))

/-- Each current color belongs to the small neighborhood. Either m is legal
and the next choice is smaller, or an earlier edge to its color blocks m. -/
lemma mem_neighbors (h : Greedy c a) (hm : 0 < m) (miss : ∀ j ≤ n, a j ≠ m)
    {i : ℕ} (hi : i < n) : c (a i) ∈ neighbors c a m n := by
  have prev (j : ℕ) (hj : j < n) (hs : a (j + 1) < m) :
      c (a j) ∈ neighbors c a m n := by
    apply mem_union_left
    exact mem_image.mpr ⟨j + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩, rfl⟩
  by_cases hl : Legal c a i m
  · exact prev i hi (lt_of_le_of_ne ((h.step i).2 hl) (miss _ hi))
  have hx : ¬ ∀ j < i, ¬ Repeats (c (a j)) (c (a (j + 1))) (c (a i)) (c m) :=
    fun e => hl ⟨hm, fun j hj => miss j (by omega), e⟩
  push Not at hx
  obtain ⟨j, hj, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ := hx
  · rw [← hp]
    exact prev j (by omega) (same_color h hm miss (by omega) hq)
  · apply mem_union_right
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega),
      same_color h hm miss (by omega) hp⟩, hq⟩

/-- A target m occurs by position (2(m−1))² + 3 using one-based indexing. -/
theorem deadline (h : Greedy c a) (hm : 0 < m) :
    ∃ i ≤ (2 * (m - 1)) ^ 2 + 2, a i = m := by
  by_contra! miss
  let r := (2 * (m - 1)) ^ 2
  let S := neighbors c a m (r + 2)
  have bound : (range (r + 1)).card ≤ (S ×ˢ S).card := by
    apply card_le_card_of_injOn (edge c a) _ h.edges.injOn
    intro i hi
    have hi' : i < r + 1 := mem_range.mp hi
    change ∀ j ≤ r + 2, a j ≠ m at miss
    exact mem_product.mpr ⟨mem_neighbors h hm miss (show i < r + 2 by omega),
      mem_neighbors h hm miss (show i + 1 < r + 2 by omega)⟩
  have hs : S.card ≤ 2 * (m - 1) := neighbor_count h
  rw [card_range, card_product, ← pow_two] at bound
  exact (Nat.lt_succ_self r).not_ge (bound.trans (Nat.pow_le_pow_left hs 2))

/-! ## Existence of the infinite divisor-count walk -/

def tau (n : ℕ) := n.divisors.card

lemma available (a : ℕ → ℕ) (i : ℕ) : ∃ x, Legal tau a i x := by
  let k := (range (i + 1)).sup (fun j => tau (a j))
  have ht : tau (2 ^ k) = k + 1 := by
    rw [tau, Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  have hs (j : ℕ) (hj : j ≤ i) : tau (a j) < tau (2 ^ k) := by
    rw [ht]
    exact Nat.lt_succ_of_le (le_sup (f := fun j => tau (a j)) (mem_range.mpr (by omega)))
  refine ⟨2 ^ k, Nat.pow_pos (by decide), fun j hj e => (hs j hj).ne (congrArg tau e), ?_⟩
  rintro j hj (⟨_, he⟩ | ⟨he, _⟩)
  · exact (hs (j + 1) hj).ne he
  · exact (hs j hj.le).ne he

lemma legal_congr {a' : ℕ → ℕ} {i : ℕ} (eq : ∀ j ≤ i, a j = a' j) (x : ℕ) :
    Legal c a i x ↔ Legal c a' i x := by
  unfold Legal
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [eq j hj]
  · exact forall_congr' fun j => forall_congr' fun hj => by
      rw [eq j (by omega), eq (j + 1) hj, eq i le_rfl]

open Classical in
noncomputable def extend : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | n + 1 => Function.update (extend n) (n + 1) (Nat.find (available (extend n) n))

noncomputable def sequence (i : ℕ) := extend i i

lemma stable {i j : ℕ} (h : j ≤ i) : extend i j = sequence j := by
  induction i with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ i ih =>
    rcases h.eq_or_lt with e | hl
    · rw [e]
      rfl
    rw [extend, Function.update_of_ne hl.ne]
    exact ih (by omega)

theorem construction : Greedy tau sequence := by
  classical
  refine ⟨rfl, fun i => ?_⟩
  have he : sequence (i + 1) = Nat.find (available (extend i) i) := by
    rw [sequence, extend, Function.update_apply, if_pos rfl]
  rw [he]
  have eq (x : ℕ) := legal_congr (c := tau) (a := extend i) (a' := sequence)
    (i := i) (fun _ h => stable h) x
  exact ⟨(eq _).mp (Nat.find_spec _), fun x hx => Nat.find_min' _ ((eq x).mpr hx)⟩

/-- Quet's A175502 visits exactly the positive integers, each once. -/
theorem permutation :
    (∀ i, 0 < sequence i) ∧ ∀ m : ℕ, 0 < m → ∃! i, sequence i = m := by
  refine ⟨construction.positive, fun m hm => ?_⟩
  obtain ⟨i, _, hi⟩ := deadline construction hm
  exact ⟨i, hi, fun j hj => construction.injective (hj.trans hi.symm)⟩

/-- The minimum rule fixes the sequence independently of its construction. -/
theorem unique (h : Greedy tau a) : a = sequence := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h.seed.trans construction.seed.symm
    | succ i =>
      have he (x : ℕ) := legal_congr (c := tau) (a := a) (a' := sequence)
        (i := i) (fun j hj => ih j (by omega)) x
      exact le_antisymm ((h.step i).2 ((he _).mpr (construction.step i).1))
        ((construction.step i).2 ((he _).mp (h.step i).1))

end GreedyPairs
