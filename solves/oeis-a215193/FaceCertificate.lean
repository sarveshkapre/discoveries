import WordBox
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certificates for shifts and obstructions

A row of the dictionary contains an equation mask, a coordinate mask and
either an integral direction or a linear combination of the equations.
Only the validity of a proposed witness matters, never how it was selected.
-/

namespace AdditiveSquares

namespace Certificate

open Finset

/-- For a wall the digit is biased by four. -/
def weights (v : ℕ) (i : Fin 9) : ℤ := ((v >>> (4*i.val)) % 16 : ℕ) - (4 : ℤ)

/-- Collect the coefficients of the six lower coordinates in ∑ wⱼ gapⱼ. -/
def coeff (w : Fin 9 → ℤ) (i : Fin 6) : ℤ :=
  match i.val with
  | 0 => w 0 + w 5 + w 8
  | 1 => -w 0 + w 1 + w 5 + w 6 + w 8
  | 2 => -w 1 + w 2 - w 5 + w 6 + w 7 + w 8
  | 3 => -w 2 + w 3 - w 5 - w 6 + w 7 - w 8
  | 4 => -w 3 + w 4 - w 6 - w 7 - w 8
  | _ => -w 4 - w 7 - w 8

theorem combine (w : Fin 9 → ℤ) (x : Box) :
    ∑ i : Fin 6, (coeff w i : ℚ) * x (lower i) =
      ∑ j : Fin 9, (w j : ℚ) * gap x j := by
  simp [Fin.sum_univ_succ, coeff, gap]
  ring

/-- Contribution per unit height to a lower bound for the linear form. -/
def cost (f : ℕ) (w : Fin 9 → ℤ) (i : Fin 6) : ℤ :=
  if f.testBit (upper i).val then coeff w i
  else if f.testBit (lower i).val then 0
  else min (coeff w i) 0

/-- A positive lower bound contradicts vanishing. A coordinate pinned at
both ends is handled directly. -/
def wall (q f v : ℕ) : Bool :=
  decide (∃ i : Fin 6, f.testBit (lower i).val = true ∧ f.testBit (upper i).val = true) ||
  (decide (∀ j : Fin 9, q.testBit j.val = true ∨ weights v j = 0) &&
   decide (0 < ∑ i : Fin 6, cost f (weights v) i))

lemma cost_le {q f : ℕ} {x : Box} (hc : Constraints q f x) (hx : ∀ i, 0 ≤ x i)
    (w : Fin 9 → ℤ) (i : Fin 6) :
    (cost f w i : ℚ) * boxGrade.height x ≤ (coeff w i : ℚ) * x (lower i) := by
  have total := hc.1 i
  unfold cost
  split
  next hi => rw [← total, hc.2.2 _ hi, add_zero]
  split
  next hi => simp [hc.2.2 _ hi]
  rcases le_total (coeff w i) 0 with h | h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonpos_left (by rw [← total]; exact le_add_of_nonneg_right (hx _))
      (by exact_mod_cast h)
  · rw [min_eq_right h, Int.cast_zero, zero_mul]
    exact mul_nonneg (by exact_mod_cast h) (hx _)

theorem wall_empty {q f v : ℕ} (h : wall q f v = true)
    (x : Box) (hc : Constraints q f x) (hx : ∀ i, 0 ≤ x i)
    (ht : 0 < boxGrade.height x) : False := by
  simp only [wall, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hl, hu⟩ | ⟨hw, hp⟩
  · rw [← hc.1 i, hc.2.2 _ hl, hc.2.2 _ hu, zero_add] at ht
    exact ht.false
  · have pos : (0 : ℚ) < ↑(∑ i : Fin 6, cost f (weights v) i) * boxGrade.height x :=
      mul_pos (by exact_mod_cast hp) ht
    rw [Int.cast_sum, sum_mul] at pos
    have b := pos.trans_le (sum_le_sum (s := univ) (fun i _ => cost_le hc hx (weights v) i))
    rw [combine] at b
    apply b.ne
    symm
    apply sum_eq_zero
    intro j _
    rcases hw j with e | e
    · rw [hc.2.1 j e, mul_zero]
    · rw [e, Int.cast_zero, zero_mul]

/-- The low three bits hold the height. Height zero marks a wall. The
next nine bits encode gap indices and the following twelve encode pins. -/
def height (e : ℕ) : ℕ := e % 8
def rows (e : ℕ) : ℕ := (e >>> 3) % 512
def pins (e : ℕ) : ℕ := (e >>> 12) % 4096
def payload (e : ℕ) : ℕ := e >>> 24

def letters (p : ℕ) : Word := fun i => (p >>> (3*i.val)) % 8

def direction (d q f v : ℕ) : Bool :=
  let w := letters v
  let x := liftWord d w
  decide (∀ i, w i ≤ d) &&
  decide (∀ j : Fin 9, q.testBit j.val = true → gap x j = 0) &&
  decide (∀ i : Fin 12, f.testBit i.val = true ↔ x i = 0)

def check (e : ℕ) : Bool :=
  if height e = 0 then wall (rows e) (pins e) (payload e)
  else direction (height e) (rows e) (pins e) (payload e)

private lemma bits {a b : ℕ} (h : a &&& b = a) (i : ℕ)
    (hi : a.testBit i) : b.testBit i := by
  have e := congrArg (fun z : ℕ => z.testBit i) h
  simpa [Nat.testBit_and, hi] using e

lemma relax {a b q f : ℕ} (ha : a &&& q = a) (hb : b &&& f = b)
    {x : Box} (h : Constraints q f x) : Constraints a b x :=
  ⟨h.1, fun j hj => h.2.1 j (bits ha _ hj), fun i hi => h.2.2 i (bits hb _ hi)⟩

lemma direction_ok {d q f v : ℕ} (hd : d ≠ 0) (h : direction d q f v = true) :
    let u := liftWord d (letters v)
    Ray boxGrade d u ∧ Constraints q f u ∧
      ∀ i, 0 < u i → f.testBit i.val = false := by
  classical
  simp only [direction, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  let u := liftWord d (letters v)
  have hu : u ∈ flat q d := by
    exact mem_image.mpr ⟨letters v, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.lt_succ_iff.mpr (ha i)), hb⟩, rfl⟩
  obtain ⟨he, ht, hw⟩ := mem_flat.mp hu
  have nonzero : ∃ i, 0 < u i := by
    by_contra! hz
    have hh : (0 : ℚ) < (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    rw [← ht] at hh
    exact hh.not_ge (add_nonpos (hz 0) (hz 6))
  refine ⟨⟨ht, hw, nonzero⟩, ⟨he.1, he.2.1, fun i hi => (hc i).mp hi⟩, fun i hi => ?_⟩
  exact Bool.eq_false_iff.mpr fun e => hi.ne' ((hc i).mp e)

lemma enlarge {d q f : ℕ} {u : Box} (h : Ray boxGrade d u) (hp : Constraints q f u)
    (k : ℕ) (hk : 0 < k) :
    ∃ v, Ray boxGrade (k*d) v ∧ Constraints q f v ∧ ∀ i, 0 < v i → 0 < u i := by
  let v : Box := fun i => (k : ℚ) * u i
  have e : v = slide 0 u (-k) := by ext i; simp [v, slide]
  have hz : Constraints q f 0 := by
    refine ⟨fun i => rfl, fun j _ => ?_, fun i _ => rfl⟩
    unfold gap
    split <;> simp
  refine ⟨v, ⟨?_, ?_, ?_⟩, e.symm ▸ constraints_closed q f 0 u hz hp (-k), ?_⟩
  · rw [e, boxGrade.slide_eq, h.1, show boxGrade.height 0 = 0 by simp [boxGrade]]
    simp
  · intro i
    obtain ⟨a, ha⟩ := h.2.1 i
    exact ⟨k*a, by simp [v, ha]⟩
  · obtain ⟨i, hi⟩ := h.2.2
    exact ⟨i, mul_pos (by exact_mod_cast hk) hi⟩
  · intro i hi
    exact pos_of_mul_pos_right hi (Nat.cast_nonneg k)

/-- Boolean universal quantification, with no reliance on native evaluation. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

lemma allBelow_iff {p : ℕ → Bool} {n : ℕ} :
    allBelow p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hl⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact hn
      · exact hl _ lt
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- A book can use any lookup heuristic. Both the row and its applicability
are verified before use. -/
structure Book where
  size : ℕ
  entry : ℕ → ℕ
  lookup : ℕ → ℕ → ℕ

def Book.checked (b : Book) := allBelow (fun i => check (b.entry i)) b.size

/-- Spend a remaining difference of a multiple of the primitive height. -/
def spend (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: ds => if a % d = 0 then a else spend d ds

private lemma spend_ok {d : ℕ} {ds : List ℕ} (h : 0 < spend d ds) :
    spend d ds ∈ ds ∧ ∃ k : ℕ, 0 < k ∧ spend d ds = k*d := by
  induction ds with
  | nil => simp [spend] at h
  | cons a ds ih =>
    rw [spend] at h ⊢
    by_cases e : a % d = 0
    · rw [if_pos e] at h ⊢
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e
      rw [Nat.mul_comm] at hk
      exact ⟨List.mem_cons_self, k, Nat.pos_of_ne_zero
        (by rintro rfl; simp [hk] at h), hk⟩
    · rw [if_neg e] at h ⊢
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

def proveTree (b : Book) (q : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, ds, f =>
    let i := b.lookup q f
    let e := b.entry i
    decide (i < b.size) &&
      if height e = 0 then
        (rows e &&& q == rows e) && (pins e &&& f == pins e)
      else
        let t := spend (height e) ds
        ((q &&& rows e == q) && (f &&& pins e == f) && decide (0 < t)) &&
        allBelow (fun j => (pins e).testBit j ||
          proveTree b q fuel (ds.erase t) (f ||| 2^j)) 12

theorem proveTree_sound {b : Book} (hb : b.checked = true)
    {q fuel f : ℕ} {ds : List ℕ} (h : proveTree b q fuel ds f = true) :
    Plan boxGrade (Constraints q f) ds := by
  induction fuel generalizing ds f with
  | zero => simp [proveTree] at h
  | succ fuel ih =>
    rw [proveTree] at h
    let i := b.lookup q f
    let e := b.entry i
    dsimp only at h
    obtain ⟨hi, hc⟩ := Bool.and_eq_true_iff.mp h
    have he : check e = true := allBelow_iff.mp hb i (of_decide_eq_true hi)
    unfold check at he
    by_cases hd : height e = 0
    · rw [if_pos hd] at he hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact .empty fun x hx => wall_empty he x (relax hc.1 hc.2 hx)
    · rw [if_neg hd] at he hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hq, hf⟩, ht⟩, children⟩ := hc
      obtain ⟨hr, hp, zero⟩ := direction_ok hd he
      obtain ⟨mem, k, hk, eq⟩ := spend_ok ht
      have dir := relax hq hf hp
      obtain ⟨u, hu, hpu, pos⟩ := enlarge hr dir k hk
      rw [← eq] at hu
      refine .split mem hu hpu (fun j hj => ?_)
      rw [pin]
      apply ih
      have hj' := allBelow_iff.mp children j.val j.isLt
      rw [zero j (pos j hj), Bool.false_or] at hj'
      exact hj'

end Certificate

end AdditiveSquares
