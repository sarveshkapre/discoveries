import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# All heights and widths for Hardin's binary arrays (A207453)

Columns have a free top bit and a nonincreasing lower part. A zero
in a lower row persists to the bottom, so it suffices to test the
horizontal constraint on two rows. The last column is unrestricted.
-/

namespace BinaryGrid

variable {n k : ℕ}

/-- A marked position has one of n colors. Consecutive marks are forbidden. -/
def Sparse (x : Fin k → Option (Fin n)) : Prop :=
  ∀ i j, j.val = i.val + 1 → x i = none ∨ x j = none

abbrev Word (n k : ℕ) := {x : Fin k → Option (Fin n) // Sparse x}

private def prepend (a : Option (Fin n)) (x : Fin k → Option (Fin n)) :
    Fin (k + 1) → Option (Fin n) := Fin.cons a x

private theorem sparse_prepend (a : Option (Fin n)) (x : Fin k → Option (Fin n)) :
    Sparse (prepend a x) ↔ Sparse x ∧ ∀ j : Fin k, j.val = 0 → a = none ∨ x j = none := by
  constructor
  · intro h
    exact ⟨fun i j e => by simpa [prepend] using h i.succ j.succ (by simp [e]),
      fun j e => by simpa [prepend] using h 0 j.succ (by simp [e])⟩
  · rintro ⟨h, h₀⟩ i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend] at e ⊢
    · exact h₀ _ e
    · exact h _ _ e

private theorem empty_head (x : Fin k → Option (Fin n)) :
    Sparse (prepend none x) ↔ Sparse x := by simp [sparse_prepend]

private theorem marked_head (i : Fin n) (x : Fin (k + 1) → Option (Fin n)) :
    Sparse (prepend (some i) x) ↔ Sparse x ∧ x 0 = none := by
  rw [sparse_prepend]
  constructor
  · rintro ⟨h, h₀⟩
    exact ⟨h, (h₀ 0 rfl).resolve_left (by simp)⟩
  · rintro ⟨h, h₀⟩
    exact ⟨h, fun j e => .inr (by rw [show j = 0 from Fin.ext e, h₀])⟩

private def join : Word n (k + 1) ⊕ (Fin n × Word n k) → Word n (k + 2)
  | .inl x => ⟨prepend none x.val, (empty_head _).mpr x.property⟩
  | .inr (i, x) => ⟨prepend (some i) (prepend none x.val),
      (marked_head ..).mpr ⟨(empty_head _).mpr x.property, by simp [prepend]⟩⟩

private theorem prepend_inj {a b : Option (Fin n)} {x y : Fin k → Option (Fin n)} :
    prepend a x = prepend b y ↔ a = b ∧ x = y := by
  constructor
  · intro e
    exact ⟨by simpa [prepend] using congrFun e 0,
      funext fun i => by simpa [prepend] using congrFun e i.succ⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem join_bijective : Function.Bijective (join (n := n) (k := k)) := by
  constructor
  · rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) <;>
      simp [join, Subtype.ext_iff, prepend_inj]
  · rintro ⟨x, hx⟩
    obtain ⟨⟨a, t⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (k + 2) => Option (Fin n))).surjective x
    change Sparse (prepend a t) at hx
    cases a with
    | none => exact ⟨.inl ⟨t, (empty_head _).mp hx⟩, rfl⟩
    | some i =>
      obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (k + 1) => Option (Fin n))).surjective t
      obtain ⟨ht, hb⟩ := (marked_head ..).mp hx
      change b = none at hb
      subst b
      exact ⟨.inr (i, ⟨u, (empty_head _).mp ht⟩), rfl⟩

/-- Weighted counts of independent sets of a path. -/
def ways (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n + 1
  | k + 2 => ways n (k + 1) + n * ways n k

theorem word_count (n k : ℕ) : Nat.card (Word n k) = ways n k := by
  match k with
  | 0 =>
    let _ : Nonempty (Word n 0) := ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩
    exact Nat.card_unique
  | 1 =>
    let e : Word n 1 ≃ Option (Fin n) :=
      { toFun := fun x => x.val 0
        invFun := fun x => ⟨fun _ => x, fun i j h => by omega⟩
        left_inv := fun x => Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim 0 i))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin, ways]
  | k + 2 =>
    rw [← Nat.card_congr (Equiv.ofBijective join join_bijective), Nat.card_sum,
      Nat.card_prod, Nat.card_fin, word_count _ k, word_count _ (k + 1), ways]
termination_by k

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

/-- A pair of columns that is followed by another column cannot share
a zero. This tests exactly the horizontal triples 000 and 001. -/
def Clear (c d : Column n) : Prop := ∀ i, c i = true ∨ d i = true

private theorem clear_iff (x x' : Option (Fin 1)) (y y' : Option (Fin n)) :
    Clear (fill x y) (fill x' y') ↔ (x = none ∨ x' = none) ∧ (y = none ∨ y' = none) := by
  constructor
  · intro h
    constructor
    · simpa [fill] using h 0
    · cases y with
      | none => exact .inl rfl
      | some d =>
        cases y' with
        | none => exact .inr rfl
        | some e =>
          have := h (max d e).succ
          simp [fill, lower, not_lt.mpr (le_max_left d e), not_lt.mpr (le_max_right d e)] at this
  · rintro ⟨h, g⟩ i
    cases i using Fin.cases with
    | zero => simpa [fill] using h
    | succ i => rcases g with rfl | rfl <;> simp [fill, lower]

abbrev Grid (n k : ℕ) := Fin (k + 1) → Column n

def Admissible (a : Grid n k) : Prop :=
  (∀ j, Vertical (a j)) ∧
    ∀ i j : Fin k, j.val = i.val + 1 → Clear (a i.castSucc) (a j.castSucc)

/-- A grid with n+1 rows and k+1 columns. -/
noncomputable def total (n k : ℕ) := Nat.card {a : Grid n k // Admissible a}

abbrev Line (n k : ℕ) := Option (Fin n) × Word n k

private def extend (p : Line n k) : Fin (k + 1) → Option (Fin n) :=
  Fin.snoc p.2.val p.1

private theorem extend_injective : Function.Injective (extend (n := n) (k := k)) := by
  intro p q h
  exact Prod.ext (by simpa [extend] using congrFun h (Fin.last k))
    (Subtype.ext (funext fun i => by simpa [extend] using congrFun h i.castSucc))

private def build (p : Line 1 k × Line n k) : {a : Grid n k // Admissible a} :=
  ⟨fun j => fill (extend p.1 j) (extend p.2 j), by
    refine ⟨fun _ => vertical_fill _ _, fun i j h => ?_⟩
    simp only [extend, Fin.snoc_castSucc, clear_iff]
    exact ⟨p.1.2.property i j h, p.2.2.property i j h⟩⟩

private theorem build_bijective : Function.Bijective (build (n := n) (k := k)) := by
  constructor
  · intro p q e
    have h := congrArg Subtype.val e
    exact Prod.ext (extend_injective (funext fun i => (fill_inj (congrFun h i)).1))
      (extend_injective (funext fun i => (fill_inj (congrFun h i)).2))
  · rintro ⟨a, hv, hh⟩
    choose x y he using fun j => fill_surjective (a j) (hv j)
    have hp (i j : Fin k) (h : j.val = i.val + 1) :=
      (clear_iff (x i.castSucc) (x j.castSucc) (y i.castSucc) (y j.castSucc)).mp
        (by rw [he, he]; exact hh i j h)
    let u : Line 1 k := (x (Fin.last k), ⟨Fin.init x, fun i j h => (hp i j h).1⟩)
    let v : Line n k := (y (Fin.last k), ⟨Fin.init y, fun i j h => (hp i j h).2⟩)
    have hu : extend u = x := Fin.snoc_init_self x
    have hl : extend v = y := Fin.snoc_init_self y
    refine ⟨(u, v), Subtype.ext (funext fun j => ?_)⟩
    change fill (extend u j) (extend v j) = a j
    rw [hu, hl, he]

private theorem line_count (n k : ℕ) : Nat.card (Line n k) = (n + 1) * ways n k := by
  rw [Nat.card_prod, word_count, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- One factor for the top row and one for the first zeros below it.
The two free choices in the final column contribute 2 and n+1. -/
theorem product_formula (n k : ℕ) :
    total n k = 2 * (n + 1) * ways 1 k * ways n k := by
  unfold total
  rw [← Nat.card_congr (Equiv.ofBijective build build_bijective), Nat.card_prod,
    line_count, line_count]
  ring

/-- Hardin's order-four relation with the last term moved to the left.
In the original variables the coefficient on the right is -(height-1)^2. -/
theorem row (n k : ℕ) :
    total n (k + 4) + n ^ 2 * total n k =
      total n (k + 3) + (3 * n + 1) * total n (k + 2) + n * total n (k + 1) := by
  simp only [product_formula, ways]
  ring

private theorem ways_pos (n k : ℕ) : 0 < ways n k := by
  match k with
  | 0 => exact Nat.zero_lt_one
  | 1 => exact Nat.succ_pos _
  | k + 2 =>
    rw [ways]
    exact Nat.add_pos_left (ways_pos n (k + 1)) _
termination_by k

/-- The proposed plus sign gives a strictly larger value at every step
for height at least two, in particular throughout the claimed range. -/
theorem plus_overshoots (n k : ℕ) (hn : 0 < n) :
    total n (k + 4) <
      total n (k + 3) + (3 * n + 1) * total n (k + 2) + n * total n (k + 1) +
        n ^ 2 * total n k := by
  have h : 0 < total n k := by
    rw [product_formula]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (ways_pos ..)) (ways_pos ..)
  have := Nat.mul_pos (pow_pos hn 2) h
  rw [← row]
  omega

theorem first_row (k : ℕ) : total 0 (k + 2) = total 0 (k + 1) + total 0 k := by
  have h (j : ℕ) : ways 0 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      cases j with
      | zero => rfl
      | succ j => simpa only [ways, zero_mul, add_zero] using ih
  simp only [product_formula, h, ways]
  ring

theorem second_row (k : ℕ) :
    total 1 (k + 3) + total 1 k = 2 * total 1 (k + 2) + 2 * total 1 (k + 1) := by
  simp only [product_formula, ways]
  ring

end BinaryGrid
