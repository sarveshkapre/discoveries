import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Dist

/-!
# The two-column displacement problem (A263385)

A move of city-block distance two preserves checkerboard colour.
Within a colour the permutations move each row by one or two.
Laplace expansion gives a short recurrence for a single colour.
Squaring gives the advertised recurrence, whose order is minimal.
-/

namespace CheckerboardMoves

open Finset Equiv

def Near (x y : ℕ) : Prop := 1 ≤ Nat.dist x y ∧ Nat.dist x y ≤ 2

instance (x y : ℕ) : Decidable (Near x y) := by unfold Near; infer_instance

lemma near_swap {x y : ℕ} : Near x y ↔ Near y x := by
  rw [Near, Near, Nat.dist_comm]

/-- Permutations matching the first n labels on either side. -/
abbrev matchings (n : ℕ) (x y : ℕ → ℕ) :=
  {p : Perm (Fin n) // ∀ i : Fin n, Near (x i) (y (p i))}

def number (n : ℕ) (x y : ℕ → ℕ) :=
  ∑ p : Perm (Fin n), if ∀ i : Fin n, Near (x i) (y (p i)) then 1 else 0

variable {n : ℕ}

lemma cardinal (n : ℕ) (x y : ℕ → ℕ) : Fintype.card (matchings n x y) = number n x y := by
  unfold matchings number
  rw [Fintype.card_subtype, sum_boole, Nat.cast_id]

lemma transpose (n : ℕ) (x y : ℕ → ℕ) : number n x y = number n y x := by
  rw [← cardinal, ← cardinal]
  apply Fintype.card_congr
  refine (Equiv.inv (Perm (Fin n))).subtypeEquiv ?_
  intro p
  change (∀ i : Fin n, Near (x i) (y (p i))) ↔ ∀ j : Fin n, Near (y j) (x (p.symm j))
  constructor
  · intro h j
    simpa using near_swap.mp (h (p.symm j))
  · intro h i
    simpa using near_swap.mp (h (p i))

/-- The increasing bijection onto the remaining columns keeps labels in order. -/
private def extend (t : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) :=
  ((finSuccEquiv n).trans (Equiv.optionCongr t.2)).trans (finSuccEquiv' t.1).symm

private lemma head (j : Fin (n + 1)) (p : Perm (Fin n)) :
    extend (j, p) 0 = j := by simp [extend]

private lemma tail (j : Fin (n + 1)) (p : Perm (Fin n)) (i : Fin n) :
    extend (j, p) i.succ = j.succAbove (p i) := by simp [extend]

private noncomputable def expansion (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) := by
  apply Equiv.ofBijective extend
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr Perm.decomposeFin.symm⟩
  rintro ⟨i, p⟩ ⟨j, q⟩ e
  have same := DFunLike.congr_fun e 0
  rw [head, head] at same
  subst j
  have eq : p = q := by
    apply Equiv.ext
    intro k
    have t := DFunLike.congr_fun e k.succ
    rw [tail, tail] at t
    exact Fin.succAbove_right_injective t
  rw [eq]

def skipAt (j : ℕ) (y : ℕ → ℕ) (i : ℕ) := y (if i < j then i else i + 1)

def drop (x : ℕ → ℕ) (i : ℕ) := x (i + 1)

private lemma skipAt_apply (j : Fin (n + 1)) (y : ℕ → ℕ) (i : Fin n) :
    y (j.succAbove i) = skipAt j y i := by
  by_cases h : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, skipAt, if_pos (show i.val < j.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), skipAt,
      if_neg (show ¬i.val < j.val from h)]
    rfl

theorem expand (n : ℕ) (x y : ℕ → ℕ) :
    number (n + 1) x y =
      ∑ j : Fin (n + 1), if Near (x 0) (y j) then number n (drop x) (skipAt j y) else 0 := by
  unfold number
  rw [← (expansion n).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have test (p : Perm (Fin n)) :
      (∀ i : Fin (n + 1), Near (x i) (y (expansion n (j, p) i))) ↔
      Near (x 0) (y j) ∧ ∀ i : Fin n, Near (drop x i) (skipAt j y (p i)) := by
    change (∀ i : Fin (n + 1), Near (x i) (y (extend (j, p) i))) ↔ _
    rw [Fin.forall_fin_succ, head]
    simp only [Fin.val_zero, tail, skipAt_apply, drop, Fin.val_succ]
  by_cases h : Near (x 0) (y j) <;> simp [test, h]

/-- Rows in order, starting at b. The other shapes skip row 1 or row 2 relative to b. -/
def line (b : ℕ) (i : ℕ) := b + i

def gap (b : ℕ) := skipAt 1 (line b)

def hook := skipAt 2 (line 0)

/-- The single-colour count in A033305. -/
def B (n : ℕ) := number n (line 0) (line 0)

/-- One unmatched boundary row, with successive labels 0, 2, 3, … against 1, 2, 3, … . -/
def X (n : ℕ) := number n (gap 0) (line 1)

lemma translate (n b : ℕ) (x y : ℕ → ℕ) :
    number n (fun i => b + x i) (fun i => b + y i) = number n x y := by
  unfold number
  apply sum_congr rfl
  intro p _
  split <;> split <;> try rfl
  all_goals simp only [Near, Nat.dist_add_add_left] at *; contradiction

lemma shiftB (n b : ℕ) : number n (line b) (line b) = B n := by
  have h := translate n b (line 0) (line 0)
  simp only [line, zero_add] at h
  exact h

lemma shiftX (n b : ℕ) : number n (gap b) (line (b + 1)) = X n := by
  have h := translate n b (gap 0) (line 1)
  have e : (fun i => b + line 1 i) = line (b + 1) := by funext i; unfold line; omega
  have f : (fun i => b + gap 0 i) = gap b := by funext i; simp [gap, skipAt, line]
  rw [e, f] at h
  exact h

lemma skip_zero (x : ℕ → ℕ) : skipAt 0 x = drop x := by
  funext i
  simp [skipAt, drop]

lemma drop_line (b : ℕ) : drop (line b) = line (b + 1) := by
  funext i
  unfold drop line
  omega

lemma drop_gap (b : ℕ) : drop (gap b) = line (b + 2) := by
  funext i
  simp [drop, gap, skipAt, line]
  omega

lemma drop_hook : drop hook = gap 1 := by
  funext i
  simp [hook, gap, skipAt, drop, line]
  split <;> omega

lemma two_choices (n : ℕ) (x : ℕ → ℕ) (h : x 0 = 0) :
    number (n + 2) x (line 1) =
      number (n + 1) (drop x) (line 2) + number (n + 1) (drop x) (gap 1) := by
  rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, h, skip_zero, drop_line,
    if_pos (show Near 0 (line 1 0) by decide), if_pos (show Near 0 (line 1 1) by decide)]
  have z (i : Fin n) : ¬Near 0 (line 1 (i.val + 1 + 1)) := by
    simp [Near, line, Nat.dist]
    omega
  simp only [if_neg (z _), sum_const_zero, add_zero]
  rfl

theorem boundary (n : ℕ) : X (n + 2) = B (n + 1) + X (n + 1) := by
  unfold X
  rw [two_choices n _ rfl, drop_gap, shiftB, transpose _ (line 2), shiftX _ 1]
  rfl

/-- In the gapped state the two leftmost rows are forced to swap. -/
lemma forced (n : ℕ) : number (n + 2) (gap 1) (gap 1) = B n := by
  have endRow : skipAt 1 (gap 1) 0 = 1 := rfl
  have endDrop : drop (skipAt 1 (gap 1)) = line 4 := by
    funext i
    simp [drop, skipAt, gap, line]
    omega
  have far (i : Fin n) : ¬Near 1 (gap 1 (i.val + 1 + 1)) := by
    simp [Near, gap, skipAt, line, Nat.dist]
  have far' (i : Fin n) : ¬Near 1 (line 3 (i.val + 1)) := by
    simp [Near, line, Nat.dist]
    omega
  rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, show gap 1 0 = 1 from rfl, if_neg (far _),
    if_neg (show ¬Near 1 1 by decide), if_pos (show Near 1 (gap 1 1) by decide),
    sum_const_zero, add_zero, zero_add, drop_gap]
  rw [transpose, expand, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, endRow, if_neg (far' _),
    if_pos (show Near 1 (line 3 0) by decide), sum_const_zero, add_zero, endDrop,
    skip_zero, drop_line, shiftB]

theorem split_first (n : ℕ) : B (n + 4) = B (n + 2) + 2 * X (n + 2) + B n := by
  have far (i : Fin (n + 1)) : ¬Near 0 (line 0 (i.val + 1 + 1 + 1)) := by
    simp [Near, line, Nat.dist]
  unfold B
  rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, show line 0 0 = 0 from rfl, if_neg (far _),
    if_neg (show ¬Near 0 0 by decide), if_pos (show Near 0 (line 0 1) by decide),
    if_pos (show Near 0 (line 0 2) by decide), drop_line,
    sum_const_zero, zero_add, add_zero]
  change number (n + 3) (line 1) (gap 0) + number (n + 3) (line 1) hook = _
  rw [transpose _ _ (gap 0), transpose _ _ hook, two_choices _ _ rfl, two_choices _ hook rfl,
    drop_gap, drop_hook, transpose _ (line 2) (gap 1), shiftX _ 1, forced,
    shiftB, shiftB _ 0, shiftB _ 0]
  ring

theorem single (n : ℕ) :
    B (n + 5) + B n = B (n + 4) + B (n + 3) + B (n + 2) + B (n + 1) := by
  linarith only [split_first n, split_first (n + 1), boundary (n + 1)]

lemma empty (x y : ℕ → ℕ) : number 0 x y = 1 := by
  simp [number]

theorem initial : B 0 = 1 ∧ B 1 = 0 ∧ B 2 = 1 ∧ B 3 = 2 ∧ B 4 = 4 := by
  simp [B, expand, empty, Fin.sum_univ_succ, Near, line, skipAt, drop, Nat.dist]

abbrev Cell (m : ℕ) := Fin m × Fin 2

def distance (x y : Cell n) : ℕ := Nat.dist x.1 y.1 + Nat.dist x.2 y.2

/-- Read a position in coordinates (row, colour) instead of (row, column). -/
def paint (x : Cell n) : Cell n :=
  (x.1, ⟨(x.1.val + x.2.val) % 2, by omega⟩)

lemma involutive : Function.Involutive (@paint n) := by
  intro x
  refine Prod.ext rfl ?_
  apply Fin.ext
  simp only [paint]
  omega

def recolor (n : ℕ) : Perm (Cell n) := involutive.toPerm

theorem moves (x y : Cell n) :
    distance (recolor n x) (recolor n y) = 2 ↔ x.2 = y.2 ∧ Near x.1 y.1 := by
  change distance (paint x) (paint y) = 2 ↔ _
  simp only [paint, distance, Near, Nat.dist, Fin.ext_iff]
  omega

abbrev Grid (m : ℕ) :=
  {p : Perm (Cell m) // ∀ x, distance x (p x) = 2}

abbrev Colored (m : ℕ) :=
  {p : Perm (Cell m) // ∀ x, x.2 = (p x).2 ∧ Near x.1 (p x).1}

def changeCoordinates (n : ℕ) : Colored n ≃ Grid n := by
  refine (recolor n).permCongr.subtypeEquiv ?_
  intro p
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := (recolor n).surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, moves]
    exact h x
  · intro h x
    specialize h (recolor n x)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, moves] at h
    exact h

abbrev Mono (n : ℕ) := matchings n (line 0) (line 0)

private noncomputable def restrictColor (p : Colored n) (t : Fin 2) : Mono n := by
  let f := fun i : Fin n => (p.val (i, t)).1
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j h
    have e : p.val (i, t) = p.val (j, t) := by
      exact Prod.ext h ((p.property (i, t)).1.symm.trans (p.property (j, t)).1)
    exact congrArg Prod.fst (p.val.injective e)
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro i
  change Near (0 + i.val) (0 + (p.val (i, t)).1.val)
  simpa using (p.property (i, t)).2

def combine (q : Fin 2 → Mono n) : Colored n := by
  refine ⟨⟨fun x => ((q x.2).val x.1, x.2), fun x => ((q x.2).val.symm x.1, x.2),
    ?_, ?_⟩, ?_⟩
  · intro x
    simp
  · intro x
    simp
  · intro x
    refine ⟨rfl, ?_⟩
    change Near x.1 ((q x.2).val x.1)
    simpa [line] using (q x.2).property x.1

noncomputable def splitColors (n : ℕ) : Colored n ≃ (Fin 2 → Mono n) where
  toFun := restrictColor
  invFun := combine
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Prod.ext (by rfl) (p.property x).1
  right_inv q := by
    funext t
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl

/-- A263385 uses n+1 rows. The offset of the listed sequence is n=1. -/
def a (n : ℕ) := Fintype.card (Grid (n + 1))

theorem square (n : ℕ) : a n = B (n + 1) ^ 2 := by
  unfold a B
  rw [← Fintype.card_congr (changeCoordinates _), Fintype.card_congr (splitColors _),
    Fintype.card_fun, Fintype.card_fin, ← cardinal]

private def w (n : ℕ) : ℤ := B (n + 1)

private lemma step (n : ℕ) :
    w (n + 5) = w (n + 4) + w (n + 3) + w (n + 2) + w (n + 1) - w n := by
  rw [eq_sub_iff_add_eq]
  unfold w
  exact_mod_cast single (n + 1)

/-- The published recurrence at index n+13, also valid for the one-row extension a(0)=0. -/
theorem hardin (n : ℕ) :
    (a (n + 13) : ℤ) =
      5 * a (n + 11) + 15 * a (n + 10) + 35 * a (n + 9) + 25 * a (n + 8) +
      5 * a (n + 7) - 5 * a (n + 6) - 25 * a (n + 5) - 35 * a (n + 4) -
      15 * a (n + 3) - 5 * a (n + 2) + a n := by
  have sq (m : ℕ) : (a m : ℤ) = w m ^ 2 := by rw [square, Nat.cast_pow, w]
  simp only [sq]
  have e5 : w (n + 5) = -w n + w (n + 1) + w (n + 2) + w (n + 3) + w (n + 4) := by
    linarith only [step n]
  have e6 : w (n + 6) = -w n + 2 * w (n + 2) + 2 * w (n + 3) + 2 * w (n + 4) := by
    linarith only [step (n + 1), e5]
  have e7 : w (n + 7) =
      -2 * w n + w (n + 1) + 2 * w (n + 2) + 4 * w (n + 3) + 4 * w (n + 4) := by
    linarith only [step (n + 2), e6, e5]
  have e8 : w (n + 8) =
      -4 * w n + 2 * w (n + 1) + 5 * w (n + 2) + 6 * w (n + 3) + 8 * w (n + 4) := by
    linarith only [step (n + 3), e7, e6, e5]
  have e9 : w (n + 9) =
      -8 * w n + 4 * w (n + 1) + 10 * w (n + 2) + 13 * w (n + 3) + 14 * w (n + 4) := by
    linarith only [step (n + 4), e8, e7, e6, e5]
  have e10 : w (n + 10) =
      -14 * w n + 6 * w (n + 1) + 18 * w (n + 2) + 24 * w (n + 3) + 27 * w (n + 4) := by
    linarith only [step (n + 5), e9, e8, e7, e6, e5]
  have e11 : w (n + 11) =
      -27 * w n + 13 * w (n + 1) + 33 * w (n + 2) + 45 * w (n + 3) + 51 * w (n + 4) := by
    linarith only [step (n + 6), e10, e9, e8, e7, e6]
  have e12 : w (n + 12) =
      -51 * w n + 24 * w (n + 1) + 64 * w (n + 2) + 84 * w (n + 3) + 96 * w (n + 4) := by
    linarith only [step (n + 7), e11, e10, e9, e8, e7]
  have e13 : w (n + 13) =
      -96 * w n + 45 * w (n + 1) + 120 * w (n + 2) + 160 * w (n + 3) + 180 * w (n + 4) := by
    linarith only [step (n + 8), e12, e11, e10, e9, e8]
  rw [e13, e11, e10, e9, e8, e7, e6, e5]
  ring

/-! ## An exact certificate of minimality -/

/-- A fixed-size state for evaluation in the kernel. -/
private def rows : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 2, 4)
  | k + 1 =>
    let (b, c, d, e, f) := rows k
    (c, d, e, f, f + e + d + c - b)

private lemma rows_eq (n : ℕ) :
    rows n = ((B n : ℤ), (B (n + 1) : ℤ), (B (n + 2) : ℤ),
      (B (n + 3) : ℤ), (B (n + 4) : ℤ)) := by
  induction n with
  | zero =>
    obtain ⟨h, i, j, k, l⟩ := initial
    simp [rows, h, i, j, k, l]
  | succ n ih =>
    have v : (B (n + 5) : ℤ) = B (n + 4) + B (n + 3) + B (n + 2) + B (n + 1) - B n := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast single n
    rw [rows, ih]
    simp only [← v]

/-- The last column of the inverse Hankel matrix, multiplied by 1824.
Only the verified products in `pulse` enter the proof. -/
private def u : Fin 13 → ℤ :=
  ![443386, 1436307, 3186178, 4932875, 2886353, 78008, -1770455, -4286007,
    -4593738, -1898879, -566341, 38040, 114249]

def dot (c : Fin 13 → ℤ) (n : ℕ) : ℤ := ∑ i, c i * a (n + i.val)

private lemma pulse (t : ℕ) (ht : t ≤ 12) :
    dot u t = if t = 12 then 1824 else 0 := by
  have sq (n : ℕ) : (a n : ℤ) = (rows n).2.1 ^ 2 := by
    rw [rows_eq, square, Nat.cast_pow]
  unfold dot
  simp only [sq]
  suffices ∀ j : Fin 13,
      (∑ i : Fin 13, u i * (rows (j.val + i.val)).2.1 ^ 2) =
        if j.val = 12 then 1824 else 0 from this ⟨t, by omega⟩
  decide +kernel

/-- Every fixed linear combination of shifts obeys the same recurrence. -/
lemma shifted (c : Fin 13 → ℤ) (n : ℕ) :
    dot c (n + 13) =
      5 * dot c (n + 11) + 15 * dot c (n + 10) + 35 * dot c (n + 9) + 25 * dot c (n + 8) +
      5 * dot c (n + 7) - 5 * dot c (n + 6) - 25 * dot c (n + 5) - 35 * dot c (n + 4) -
      15 * dot c (n + 3) - 5 * dot c (n + 2) + dot c n := by
  simp only [dot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [add_right_comm n _ j.val]
  rw [hardin]
  ring

lemma descend (c : Fin 13 → ℤ) (N : ℕ) (h : ∀ n ≥ N, dot c n = 0) :
    ∀ n, dot c n = 0 := by
  induction N with
  | zero => exact fun n => h n (Nat.zero_le n)
  | succ N ih =>
    apply ih
    intro n hn
    rcases hn.eq_or_lt with rfl | lt
    · have e := shifted c N
      have z (k : ℕ) : dot c (N + (k + 1)) = 0 := h _ (by omega)
      simp only [z, mul_zero, zero_add, sub_zero] at e
      exact e.symm
    · exact h n lt

private lemma commute (c d : Fin 13 → ℤ) (n : ℕ) :
    ∑ i, c i * dot d (n + i.val) = ∑ j, d j * dot c (n + j.val) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [add_right_comm n j.val i.val, mul_left_comm]

/-- No nonzero homogeneous constant-coefficient relation of order at most 12
holds even eventually. Rational coefficients reduce to integers by clearing denominators. -/
theorem minimal (c : Fin 13 → ℤ) (N : ℕ)
    (h : ∀ n ≥ N, ∑ j, c j * a (n + j.val) = (0 : ℤ)) :
    ∀ j, c j = 0 := by
  have all_zero := descend c N h
  by_contra! hne
  let support := univ.filter fun j => c j ≠ 0
  have hs : support.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let k := support.max' hs
  have hk : c k ≠ 0 := (mem_filter.mp (max'_mem support hs)).2
  have e := commute c u (12 - k.val)
  rw [sum_eq_single k] at e
  · have index : 12 - k.val + k.val = 12 := by omega
    rw [index, pulse 12 (by decide), if_pos rfl] at e
    simp only [all_zero, mul_zero, sum_const_zero] at e
    exact hk ((mul_eq_zero.mp e).resolve_right (by decide))
  · intro i _ hik
    by_cases hi : c i = 0
    · rw [hi, zero_mul]
    have le : i ≤ k := le_max' support i (mem_filter.mpr ⟨mem_univ i, hi⟩)
    rw [pulse _ (by omega), if_neg (by omega), mul_zero]
  · exact fun h' => False.elim (h' (mem_univ _))

end CheckerboardMoves
