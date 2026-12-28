import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify

/-!
# Hardin's center-zero rule for binary arrays (A207169)

The column encoding and its vertical proofs are reused from our
A207453 (PR #207). The horizontal rule, padded words and recurrences
here concern a different pair of forbidden triples.
-/

namespace CenteredGrid

variable {n k : ℕ}

abbrev Column (n : ℕ) := Fin (n + 1) → Bool

/-- The first row is free. Below it the pair 01 is forbidden, regardless
of the preceding bit. This excludes exactly 001 and 101 vertically. -/
def Vertical (c : Column n) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → c i.succ = false → c j.succ = false

private theorem zeros {c : Column n} (h : Vertical c) (i j : Fin n)
    (e : c i.succ = false) (hij : i.val ≤ j.val) : c j.succ = false := by
  obtain ⟨j, hj⟩ := j
  change i.val ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact e
  | succ j _ ih => exact h ⟨j, by omega⟩ _ rfl (ih (by omega))

/-- A mark records the first zero below the top. -/
private def lower (y : Option (Fin n)) (i : Fin n) : Bool :=
  match y with
  | none => true
  | some d => decide (i < d)

private def fill (x : Option (Fin 1)) (y : Option (Fin n)) : Column n :=
  Fin.cons x.isNone (lower y)

private theorem vertical_fill (x : Option (Fin 1)) (y : Option (Fin n)) :
    Vertical (fill x y) := by
  intro i j hij hi
  cases y <;> simp [fill, lower] at hi ⊢
  omega

private theorem fill_inj {x x' : Option (Fin 1)} {y y' : Option (Fin n)}
    (e : fill x y = fill x' y') : x = x' ∧ y = y' := by
  constructor
  · have h := congrFun e 0
    cases x <;> cases x' <;> simp [fill, Subsingleton.elim (_ : Fin 1) 0] at h ⊢
  · have h (i : Fin n) : lower y i = lower y' i := by simpa [fill] using congrFun e i.succ
    cases y with
    | none =>
      cases y' with
      | none => rfl
      | some d => simpa [lower] using h d
    | some d =>
      cases y' with
      | none => simpa [lower] using h d
      | some f =>
        have hd := h d
        have hf := h f
        simp [lower] at hd hf
        exact congrArg some (le_antisymm hf hd)

private theorem fill_surjective (c : Column n) (hc : Vertical c) :
    ∃ (x : Option (Fin 1)) (y : Option (Fin n)), fill x y = c := by
  obtain ⟨x, hx⟩ : ∃ x : Option (Fin 1), x.isNone = c 0 := by
    cases h : c 0
    · exact ⟨some 0, rfl⟩
    · exact ⟨none, rfl⟩
  refine ⟨x, ?_⟩
  let s := Finset.univ.filter fun i : Fin n => c i.succ = false
  by_cases h : s.Nonempty
  · let d := s.min' h
    have hd : c d.succ = false := (Finset.mem_filter.mp (s.min'_mem h)).2
    refine ⟨some d, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      by_cases hi : i < d
      · have e : c i.succ ≠ false := fun q => (not_le.mpr hi)
          (s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q⟩))
        simp [fill, lower, hi, Bool.eq_true_of_not_eq_false e]
      · simp [fill, lower, hi, zeros hc d i hd (le_of_not_gt hi)]
  · refine ⟨none, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      have e : c i.succ ≠ false := fun q => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q⟩⟩
      simp [fill, lower, Bool.eq_true_of_not_eq_false e]

abbrev Mark (n : ℕ) := Option (Fin n)
abbrev Letters (n k : ℕ) := Fin k → Mark n

/-- A central zero must have different neighbors. -/
def Triple (a b c : Mark n) : Prop :=
  ∀ i, lower b i = false → lower a i ≠ lower c i

@[simp] private theorem blank (a c : Mark n) : Triple a none c := by simp [Triple, lower]

@[simp] private theorem both_empty (j : Fin n) : ¬Triple none (some j) none :=
  fun h => h j (by simp [lower]) rfl

@[simp] private theorem both_full (i j l : Fin n) :
    ¬Triple (some i) (some j) (some l) := by
  intro h
  have eq := h (max i (max j l)) (by simp [lower])
  simp [lower] at eq

@[simp] private theorem left_pair (i j : Fin n) :
    Triple (some i) (some j) none ↔ i ≤ j := by
  constructor
  · intro h
    simpa [lower] using h j (by simp [lower])
  · intro e r h
    simp [lower] at h ⊢
    exact e.trans h

@[simp] private theorem right_pair (j l : Fin n) :
    Triple none (some j) (some l) ↔ l ≤ j := by
  constructor
  · intro h
    simpa [lower] using h j (by simp [lower])
  · intro e r h
    simp [lower] at h ⊢
    exact e.trans h

def Valid (x : Letters n k) : Prop :=
  ∀ i j l, j.val = i.val + 1 → l.val = j.val + 1 → Triple (x i) (x j) (x l)

abbrev Word (n k : ℕ) := {x : Letters n k // Valid x}

def put (a : Mark n) (x : Letters n k) : Letters n (k + 1) := Fin.cons a x

private theorem put_inj {a b : Mark n} {x y : Letters n k} :
    put a x = put b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa [put] using congrFun h 0,
      funext fun i => by simpa [put] using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem peel (x : Letters n (k + 1)) : ∃ a y, x = put a y := by
  obtain ⟨⟨a, y⟩, h⟩ := (Fin.consEquiv (fun _ : Fin (k + 1) => Mark n)).surjective x
  exact ⟨a, y, h.symm⟩

private theorem valid_put (a b c : Mark n) (x : Letters n k) :
    Valid (put a (put b (put c x))) ↔ Triple a b c ∧ Valid (put b (put c x)) := by
  constructor
  · intro h
    exact ⟨h 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) rfl rfl,
      fun i j l e f => by simpa [put] using h i.succ j.succ l.succ (by simp [e]) (by simp [f])⟩
  · rintro ⟨ht, hv⟩ i j l e f
    cases i using Fin.cases with
    | zero =>
      have hj : j = Fin.succ 0 := Fin.ext e
      subst j
      have hl : l = Fin.succ (Fin.succ 0) := Fin.ext f
      subst l
      exact ht
    | succ i =>
      cases j using Fin.cases <;> cases l using Fin.cases <;> simp [put] at e f ⊢
      exact hv _ _ _ e f

/-- A word following a blank, with no imposed condition at the far end. -/
abbrev After (n k : ℕ) := {x : Letters n k // Valid (put none x)}

private theorem head_blank (a : Mark n) (x : Letters n k) :
    Valid (put a (put none x)) ↔ Valid (put none x) := by
  cases k with
  | zero => exact ⟨fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega⟩
  | succ k =>
    obtain ⟨b, y, rfl⟩ := peel x
    simp [valid_put]

private theorem dom (i : Fin n) (b c : Mark n) (x : Letters n k) :
    Valid (put none (put (some i) (put b (put c x)))) ↔
      b = some i ∧ c = none ∧ Valid (put none x) := by
  cases b with
  | none => simp [valid_put]
  | some j =>
    cases c with
    | some l => simp [valid_put]
    | none =>
      simp only [valid_put, right_pair, left_pair, head_blank, Option.some.injEq,
        true_and]
      exact ⟨fun ⟨h, h', t⟩ => ⟨le_antisymm h h', t⟩, by rintro ⟨rfl, h⟩; exact ⟨le_rfl, le_rfl, h⟩⟩

private def paddedJoin : After n (k + 2) ⊕ (Fin n × After n k) → After n (k + 3)
  | .inl y => ⟨put none y.val, (head_blank ..).mpr y.property⟩
  | .inr (i, y) => ⟨put (some i) (put (some i) (put none y.val)),
      (dom ..).mpr ⟨rfl, rfl, y.property⟩⟩

private theorem padded_bij : Function.Bijective (paddedJoin (n := n) (k := k)) := by
  constructor
  · rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) <;> simp [paddedJoin, Subtype.ext_iff, put_inj]
  · rintro ⟨x, hx⟩
    obtain ⟨a, y, rfl⟩ := peel x
    cases a with
    | none => exact ⟨.inl ⟨y, (head_blank ..).mp hx⟩, rfl⟩
    | some i =>
      obtain ⟨b, z, rfl⟩ := peel y
      obtain ⟨c, t, rfl⟩ := peel z
      obtain ⟨rfl, rfl, hv⟩ := (dom ..).mp hx
      exact ⟨.inr (i, ⟨t, hv⟩), rfl⟩

noncomputable def padded (n k : ℕ) := Nat.card (After n k)

theorem padded_step (n k : ℕ) :
    padded n (k + 3) = padded n (k + 2) + n * padded n k := by
  unfold padded
  rw [← Nat.card_congr (Equiv.ofBijective paddedJoin padded_bij), Nat.card_sum,
    Nat.card_prod, Nat.card_fin]

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private def asSigma : Pair n ≃ (i : Fin n) × Fin (i.val + 1) where
  toFun p := ⟨p.val.2, ⟨p.val.1, Nat.lt_succ_of_le p.property⟩⟩
  invFun p := ⟨(⟨p.2, by omega⟩, p.1), Nat.le_of_lt_succ p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_count (n : ℕ) : 2 * Nat.card (Pair n) = n * (n + 1) := by
  rw [Nat.card_congr asSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
  have h := Finset.sum_range_id_mul_two n
  change 2 * ((∑ i ∈ Finset.range n, i) + n * 1) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at h
    linarith

private def fullJoin :
    After n (k + 2) ⊕ (Fin n × After n (k + 1)) ⊕ (Pair n × After n k) → Word n (k + 3)
  | .inl x => ⟨put none x.val, x.property⟩
  | .inr (.inl (i, x)) => ⟨put (some i) (put none x.val), (head_blank ..).mpr x.property⟩
  | .inr (.inr (p, x)) =>
    ⟨put (some p.val.1) (put (some p.val.2) (put none x.val)),
      (valid_put ..).mpr ⟨(left_pair ..).mpr p.property, (head_blank ..).mpr x.property⟩⟩

private theorem full_bij : Function.Bijective (fullJoin (n := n) (k := k)) := by
  constructor
  · rintro (x | ⟨i, x⟩ | ⟨⟨⟨i, j⟩, h⟩, x⟩) (y | ⟨u, y⟩ | ⟨⟨⟨u, v⟩, e⟩, y⟩) <;>
      simp [fullJoin, Subtype.ext_iff, put_inj, and_assoc]
  · rintro ⟨x, hx⟩
    obtain ⟨a, y, rfl⟩ := peel x
    cases a with
    | none => exact ⟨.inl ⟨y, hx⟩, rfl⟩
    | some i =>
      obtain ⟨b, z, rfl⟩ := peel y
      cases b with
      | none => exact ⟨.inr (.inl (i, ⟨z, (head_blank ..).mp hx⟩)), rfl⟩
      | some j =>
        obtain ⟨c, t, rfl⟩ := peel z
        cases c with
        | some l => exact (both_full i j l ((valid_put ..).mp hx).1).elim
        | none =>
          obtain ⟨he, hv⟩ := (valid_put ..).mp hx
          exact ⟨.inr (.inr (⟨(i, j), (left_pair ..).mp he⟩,
            ⟨t, (head_blank ..).mp hv⟩)), rfl⟩

noncomputable def ways (n k : ℕ) := Nat.card (Word n k)

theorem boundary (n k : ℕ) :
    ways n (k + 3) = padded n (k + 2) + n * padded n (k + 1) +
      Nat.card (Pair n) * padded n k := by
  unfold ways padded
  rw [← Nat.card_congr (Equiv.ofBijective fullJoin full_bij), Nat.card_sum,
    Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, add_assoc]

theorem ways_step (n k : ℕ) :
    ways n (k + 6) = ways n (k + 5) + n * ways n (k + 3) := by
  simp only [boundary, padded_step]
  ring

private def shortJoin : Mark n ⊕ Pair n → After n 2
  | .inl a => ⟨put none (put a Fin.elim0), (valid_put ..).mpr
      ⟨blank _ _, fun _ _ _ _ _ => by omega⟩⟩
  | .inr p => ⟨put (some p.val.2) (put (some p.val.1) Fin.elim0),
      (valid_put ..).mpr ⟨(right_pair ..).mpr p.property, fun _ _ _ _ _ => by omega⟩⟩

private theorem short_bij : Function.Bijective (shortJoin (n := n)) := by
  constructor
  · rintro (x | ⟨⟨i, j⟩, h⟩) (y | ⟨⟨u, v⟩, e⟩) <;>
      simp [shortJoin, Subtype.ext_iff, put_inj, and_comm]
  · rintro ⟨x, hx⟩
    obtain ⟨a, y, rfl⟩ := peel x
    obtain ⟨b, z, rfl⟩ := peel y
    have hz : z = Fin.elim0 := funext fun i => i.elim0
    subst z
    cases a with
    | none => exact ⟨.inl b, rfl⟩
    | some i =>
      have h := ((valid_put ..).mp hx).1
      cases b with
      | none => exact (both_empty i h).elim
      | some j => exact ⟨.inr ⟨(j, i), (right_pair ..).mp h⟩, rfl⟩

private theorem all_count (n k : ℕ) (P : Letters n k → Prop) (h : ∀ x, P x) :
    Nat.card {x // P x} = (n + 1) ^ k := by
  let e : {x // P x} ≃ Letters n k :=
    ⟨Subtype.val, fun x => ⟨x, h x⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

theorem ways_small (n k : ℕ) (h : k ≤ 2) : ways n k = (n + 1) ^ k :=
  all_count n k Valid (fun _ _ _ _ _ _ => by omega)

theorem padded_small (n k : ℕ) (h : k ≤ 1) : padded n k = (n + 1) ^ k :=
  all_count n k (fun x => Valid (put none x)) (fun _ _ _ _ _ _ => by omega)

theorem padded_two (n : ℕ) : padded n 2 = n + 1 + Nat.card (Pair n) := by
  unfold padded
  rw [← Nat.card_congr (Equiv.ofBijective shortJoin short_bij), Nat.card_sum,
    Nat.card_eq_fintype_card (α := Mark n), Fintype.card_option, Fintype.card_fin]

private theorem top (a : Mark 1) (i : Fin 1) : lower a i = a.isNone := by
  cases a with
  | none => rfl
  | some j => simp [lower, Subsingleton.elim i j]

def RowTest (a b c : Column n) := ∀ i, b i = false → a i ≠ c i

private theorem check (a b c : Mark 1) (u v w : Mark n) :
    RowTest (fill a u) (fill b v) (fill c w) ↔ Triple a b c ∧ Triple u v w := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [top, fill] using h 0, fun i => by simpa [fill] using h i.succ⟩
  · rintro ⟨h, h'⟩ i
    cases i using Fin.cases with
    | zero => simpa [top, fill] using h 0
    | succ i => exact h' i

abbrev Grid (n k : ℕ) := Fin k → Column n

def Admissible (a : Grid n k) : Prop :=
  (∀ j, Vertical (a j)) ∧
    ∀ i j l, j.val = i.val + 1 → l.val = j.val + 1 → RowTest (a i) (a j) (a l)

/-- The actual grid count at height n+1 and width k. -/
noncomputable def total (n k : ℕ) := Nat.card {a : Grid n k // Admissible a}

private def build (p : Word 1 k × Word n k) : {a : Grid n k // Admissible a} :=
  ⟨fun j => fill (p.1.val j) (p.2.val j), fun _ => vertical_fill _ _,
    fun i j l e f => (check ..).mpr ⟨p.1.property i j l e f, p.2.property i j l e f⟩⟩

private theorem build_bij : Function.Bijective (build (n := n) (k := k)) := by
  constructor
  · intro u v h
    have he := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (funext fun i => (fill_inj (congrFun he i)).1))
      (Subtype.ext (funext fun i => (fill_inj (congrFun he i)).2))
  · rintro ⟨a, hv, hh⟩
    choose x y he using fun j => fill_surjective (a j) (hv j)
    have ht (i j l : Fin k) (e : j.val = i.val + 1) (f : l.val = j.val + 1) :=
      (check (x i) (x j) (x l) (y i) (y j) (y l)).mp
        (by rw [he, he, he]; exact hh i j l e f)
    exact ⟨(⟨x, fun i j l e f => (ht i j l e f).1⟩, ⟨y, fun i j l e f => (ht i j l e f).2⟩),
      Subtype.ext (funext he)⟩

theorem product_formula (n k : ℕ) : total n k = ways 1 k * ways n k := by
  unfold total ways
  rw [← Nat.card_congr (Equiv.ofBijective build build_bij), Nat.card_prod]

/-- All heights. The final occurrence of the count has width k+12,
    giving exactly the proposed range. -/
theorem row (n k : ℕ) :
    total n (k + 12) + 3 * n ^ 2 * total n (k + 6) + 2 * n ^ 2 * total n (k + 5) =
      total n (k + 11) + (4 * n + 1) * total n (k + 9) + n * total n (k + 8) +
      n * total n (k + 7) + n ^ 3 * total n (k + 3) := by
  simp only [product_formula, ways_step, one_mul]
  ring

private theorem unit_step (k : ℕ) : ways 1 (k + 5) = ways 1 (k + 4) + ways 1 (k + 2) := by
  cases k with
  | zero =>
    have h : Nat.card (Pair 1) = 1 := by have := pair_count 1; omega
    simp only [Nat.reduceAdd, boundary, padded_step, padded_two, h, padded_small 1 1 (by decide),
      padded_small 1 0 (by decide), ways_small 1 2 (by decide)]
    decide
  | succ k => simpa only [one_mul] using ways_step 1 k

private theorem empty (k : ℕ) : ways 0 k = 1 := by
  have h : ∀ x : Letters 0 k, Valid x := fun _ _ _ _ _ _ i => Fin.elim0 i
  simpa [ways, Word] using all_count 0 k Valid h

theorem first_row (k : ℕ) :
    total 0 (k + 5) = total 0 (k + 4) + total 0 (k + 2) := by
  simp only [product_formula, empty, mul_one, unit_step]

theorem second_row (k : ℕ) :
    total 1 (k + 8) + total 1 (k + 3) + total 1 (k + 2) =
      total 1 (k + 7) + total 1 (k + 6) + 3 * total 1 (k + 5) + total 1 (k + 4) := by
  simp only [product_formula, unit_step]
  ring

/-- The seven column polynomials in the entry, clearing denominators
    and moving negative terms to the other side. Here h is the height. -/
theorem columns (n : ℕ) :
    let h := n + 1
    total n 1 = 2 * h ∧
    total n 2 = 4 * h ^ 2 ∧
    total n 3 + 6 * h = 12 * h ^ 2 ∧
    total n 4 + 9 = 9 * h ^ 3 + 9 * h ∧
    4 * total n 5 + 104 * h = 13 * h ^ 4 + 26 * h ^ 3 + 117 * h ^ 2 ∧
    4 * total n 6 + 57 * h ^ 2 + 76 * h = 19 * h ^ 4 + 190 * h ^ 3 ∧
    total n 7 + 84 * h = 35 * h ^ 4 + 42 * h ^ 3 + 7 * h ^ 2 + 28 := by
  have h₁ : Nat.card (Pair 1) = 1 := by have := pair_count 1; omega
  have h₂ : (Nat.card (Pair n) : ℚ) = n * (n + 1 : ℚ) / 2 := by
    have h := pair_count n
    qify at h
    linarith
  simp only [Nat.reduceAdd, product_formula, ways_small _ 1 (by decide), ways_small _ 2 (by decide),
    boundary, padded_step, padded_two, padded_small _ 1 (by decide),
    padded_small _ 0 (by decide), h₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> qify <;> try rw [h₂]
  all_goals ring

end CenteredGrid
