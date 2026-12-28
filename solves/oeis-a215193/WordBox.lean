import FaceSweep
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Six letters with no adjacent blocks of equal length and sum

Five tests compare singletons, three compare pairs, and one compares triples.
Record both the distance of a letter from zero and its distance from the upper
endpoint. Thus a boundary condition is simply the vanishing of a coordinate.
-/

noncomputable section

namespace AdditiveSquares

open Finset

abbrev Word := Fin 6 → ℕ
abbrev Box := Point (Fin 12)
abbrev lower (i : Fin 6) : Fin 12 := Fin.castAdd 6 i
abbrev upper (i : Fin 6) : Fin 12 := Fin.natAdd 6 i

def alphabet (n : ℕ) : Finset Word := Fintype.piFinset (fun _ => range (n + 1))

/-- The nine possible additive squares in a word of length six are forbidden. -/
def Avoids (w : Word) : Prop :=
  w 0 ≠ w 1 ∧ w 1 ≠ w 2 ∧ w 2 ≠ w 3 ∧ w 3 ≠ w 4 ∧ w 4 ≠ w 5 ∧
  w 0 + w 1 ≠ w 2 + w 3 ∧ w 1 + w 2 ≠ w 3 + w 4 ∧
  w 2 + w 3 ≠ w 4 + w 5 ∧ w 0 + w 1 + w 2 ≠ w 3 + w 4 + w 5

instance (w : Word) : Decidable (Avoids w) := by unfold Avoids; infer_instance

def hardin (n : ℕ) : ℤ := ((alphabet n).filter Avoids).card

def gap (x : Box) (i : Fin 9) : ℚ :=
  match i.val with
  | 0 => x (lower 0) - x (lower 1)
  | 1 => x (lower 1) - x (lower 2)
  | 2 => x (lower 2) - x (lower 3)
  | 3 => x (lower 3) - x (lower 4)
  | 4 => x (lower 4) - x (lower 5)
  | 5 => x (lower 0) + x (lower 1) - (x (lower 2) + x (lower 3))
  | 6 => x (lower 1) + x (lower 2) - (x (lower 3) + x (lower 4))
  | 7 => x (lower 2) + x (lower 3) - (x (lower 4) + x (lower 5))
  | _ => x (lower 0) + x (lower 1) + x (lower 2) - (x (lower 3) + x (lower 4) + x (lower 5))

/-- The height is the maximum allowed letter, not the number of letters. -/
def boxGrade : Grading (Fin 12) where
  height x := x 0 + x 6
  slide_eq := by intros; simp only [slide]; ring

def Fits (q : ℕ) (x : Box) : Prop := ∀ j : Fin 9, q.testBit j.val → gap x j = 0

def Constraints (q f : ℕ) (x : Box) : Prop :=
  (∀ j, x (lower j) + x (upper j) = boxGrade.height x) ∧
    Fits q x ∧ ∀ i : Fin 12, f.testBit i.val → x i = 0

theorem constraints_closed (q f : ℕ) : Closed (Constraints q f) := by
  rintro x u ⟨hx, hq, hf⟩ ⟨hu, hr, he⟩ t
  refine ⟨fun i => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · rw [boxGrade.slide_eq, ← hx i, ← hu i]
    simp only [slide]
    ring
  · have diff : gap (slide x u t) j = gap x j - t * gap u j := by
      unfold gap
      split <;> simp only [slide] <;> ring
    rw [diff, hq j hj, hr j hj, mul_zero, sub_zero]
  · simp [slide, hf i hi, he i hi]

theorem pin (q f : ℕ) (i : Fin 12) :
    face (Constraints q f) i = Constraints q (f ||| 2^i.val) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h, a, b⟩, c⟩
    refine ⟨h, a, fun j hj => ?_⟩
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hj
    rcases hj with h' | h'
    · exact b j h'
    · exact Fin.ext h' ▸ c
  · rintro ⟨h, a, b⟩
    exact ⟨⟨h, a, fun j hj => b j (by simp [Nat.testBit_or, hj])⟩, b i (by simp)⟩

def liftWord (n : ℕ) (w : Word) : Box :=
  Fin.append (fun i => (w i : ℚ)) (fun i => (n : ℚ) - w i)

@[simp] lemma lift_low (n : ℕ) (w : Word) (j : Fin 6) :
    liftWord n w (lower j) = w j := Fin.append_left _ _ _

@[simp] lemma lift_high (n : ℕ) (w : Word) (j : Fin 6) :
    liftWord n w (upper j) = (n : ℚ) - w j := Fin.append_right _ _ _

lemma lift_inj (n : ℕ) : Function.Injective (liftWord n) := by
  intro w v h
  ext i
  have e := congrFun h (lower i)
  simpa using e

@[simp] lemma lift_height (n : ℕ) (w : Word) : boxGrade.height (liftWord n w) = n := by
  change liftWord n w (lower 0) + liftWord n w (upper 0) = _
  rw [lift_low, lift_high]
  ring

open scoped Classical in
def flat (q n : ℕ) : Finset Box :=
  ((alphabet n).filter fun w => Fits q (liftWord n w)).image (liftWord n)

def Whole (x : Box) : Prop := ∀ i, ∃ k : ℕ, x i = k

lemma Whole.nonneg {x : Box} (h : Whole x) (i : Fin 12) : 0 ≤ x i := by
  obtain ⟨k, hk⟩ := h i
  rw [hk]
  positivity

lemma mem_flat {q n : ℕ} {x : Box} : x ∈ flat q n ↔
    Constraints q 0 x ∧ boxGrade.height x = n ∧ Whole x := by
  classical
  rw [flat, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, hf⟩ := mem_filter.mp hw
    have bound : ∀ j, w j ≤ n := by
      simpa [alphabet, Fintype.mem_piFinset, Nat.lt_succ_iff] using hw
    refine ⟨⟨fun j => by rw [lift_low, lift_high, lift_height]; ring,
      hf, fun i hi => by simp at hi⟩, lift_height _ _, ?_⟩
    intro i
    refine Fin.addCases (m := 6) (n := 6) (motive := fun i => ∃ k : ℕ, liftWord n w i = k)
      (fun j => ⟨w j, lift_low n w j⟩) (fun j => ⟨n - w j, ?_⟩) i
    exact (lift_high n w j).trans (Nat.cast_sub (bound j)).symm
  · rintro ⟨⟨h, hf, _⟩, ht, hw⟩
    have pos := hw.nonneg
    choose z hz using hw
    let w : Word := fun j => z (lower j)
    have up (j : Fin 6) : x (upper j) = (n : ℚ) - w j := by
      rw [← ht, ← h j]
      change _ = _ - (z (lower j) : ℚ)
      rw [← hz (lower j)]
      ring
    have e : liftWord n w = x := by
      ext i
      refine Fin.addCases (m := 6) (n := 6) (motive := fun i => liftWord n w i = x i)
        (fun j => (lift_low n w j).trans (hz (lower j)).symm)
        (fun j => (lift_high n w j).trans (up j).symm) i
    refine ⟨w, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), e.symm ▸ hf⟩, e⟩
    have l := pos (upper j)
    rw [up] at l
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.cast_le.mp (sub_nonneg.mp l)))

/-- Each intersection is counted with all boundary inequalities weak. -/
def sections (q : ℕ) : Slices boxGrade (Constraints q 0) where
  pts := flat q
  slack := id
  strict _ := false
  inside h := (mem_flat.mp h).1
  bound h := (mem_flat.mp h).2.1.ge
  valid := by
    intro n x hx i
    exact ⟨(mem_flat.mp hx).2.2.nonneg i, by simp⟩
  forward := by
    intro n x d v hv hp hx
    obtain ⟨h, ht, hw⟩ := mem_flat.mp hx
    have e : x + v = slide x v (-1) := by ext j; simp [slide]
    refine ⟨mem_flat.mpr ⟨e.symm ▸ constraints_closed q 0 x v h hp (-1), ?_, ?_⟩, rfl⟩
    · rw [e, boxGrade.slide_eq, hv.1, ht]
      simp
    · intro i
      obtain ⟨k, he⟩ := hw i
      obtain ⟨l, hl⟩ := hv.2.1 i
      exact ⟨k+l, by rw [Pi.add_apply, he, hl, Nat.cast_add]⟩
  back := by
    intro n x d v hv hp hx hn
    obtain ⟨h, ht, hw⟩ := mem_flat.mp hx
    have e : x - v = slide x v 1 := by ext j; simp [slide]
    refine ⟨mem_flat.mpr ⟨e.symm ▸ constraints_closed q 0 x v h hp 1, ?_, ?_⟩, rfl⟩
    · rw [e, boxGrade.slide_eq, hv.1, ht]
      simp
    · intro i
      obtain ⟨k, he⟩ := hw i
      obtain ⟨l, hl⟩ := hv.2.1 i
      have b : v i ≤ x i := sub_nonneg.mp (hn i).1
      rw [he, hl, Nat.cast_le] at b
      exact ⟨k-l, by rw [Pi.sub_apply, he, hl, Nat.cast_sub b]⟩


open scoped Classical in
/-- Intersect the equalities selected by q, and exclude the first k equalities. -/
def partialSet (q k n : ℕ) : Finset Word :=
  (alphabet n).filter (fun w => Fits q (liftWord n w) ∧
    ∀ i : Fin 9, i.val < k → gap (liftWord n w) i ≠ 0)

def partialCount (q k n : ℕ) : ℤ := (partialSet q k n).card

lemma start_count (q : ℕ) : partialCount q 0 = (sections q).count := by
  classical
  funext n
  change ((partialSet q 0 n).card : ℤ) = (flat q n).card
  rw [flat, card_image_of_injective _ (lift_inj n)]
  simp [partialSet]

lemma insert_eq (q : ℕ) (i : Fin 9) (x : Box) :
    Fits (q ||| 2^i.val) x ↔ Fits q x ∧ gap x i = 0 := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by simp [Nat.testBit_or, hj]), h i (by simp)⟩
  · rintro ⟨a, b⟩ j h
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim (a j) fun e => Fin.ext e ▸ b

lemma remove_eq (q : ℕ) (i : Fin 9) :
    partialCount q (i.val+1) = fun n =>
      partialCount q i.val n - partialCount (q ||| 2^i.val) i.val n := by
  classical
  funext n
  let test (w : Word) := gap (liftWord n w) i = 0
  have yes : partialSet (q ||| 2^i.val) i.val n =
      (partialSet q i.val n).filter test := by
    ext w
    simp only [partialSet, mem_filter, insert_eq, test]
    tauto
  have no : partialSet q (i.val+1) n =
      (partialSet q i.val n).filter (fun w => ¬test w) := by
    ext w
    simp only [partialSet, mem_filter, test, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hw, hq, hk⟩
      exact ⟨⟨hw, hq, fun j hj => hk j (le_of_lt hj)⟩, hk i le_rfl⟩
    · rintro ⟨⟨hw, hq, hk⟩, he⟩
      refine ⟨hw, hq, fun j hj => ?_⟩
      rcases lt_or_eq_of_le hj with l | e
      · exact hk j l
      · exact Fin.ext e.symm ▸ he
  unfold partialCount
  rw [yes, no]
  have c := card_filter_add_card_filter_not (s := partialSet q i.val n) test
  omega

private lemma lift_test (w : Word) (n : ℕ) :
    (∀ j : Fin 9, gap (liftWord n w) j ≠ 0) ↔ Avoids w := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  simp [gap, sub_eq_zero, Avoids]
  norm_cast
  simp

lemma finish_count : partialCount 0 9 = hardin := by
  funext n
  unfold partialCount hardin
  congr 2
  ext w
  simp only [partialSet, mem_filter]
  rw [← lift_test w n]
  have emp : Fits 0 (liftWord n w) := fun j hj => by simp at hj
  exact and_congr_right fun _ =>
    ⟨fun h j => h.2 j j.isLt, fun h => ⟨emp, fun j _ => h j⟩⟩


/-- Successive deletion of the nine hyperplanes proves inclusion-exclusion
without constructing an alternating sum of 512 integers. -/
theorem count_of_plans (ds : List ℕ)
    (all : ∀ q : ℕ, q < 2^9 → Plan boxGrade (Constraints q 0) ds) :
    Vanishes ds hardin := by
  suffices h : ∀ k ≤ 9, ∀ q : ℕ, q < 2^9 → Vanishes ds (partialCount q k) by
    rw [← finish_count]
    exact h 9 le_rfl 0 (by decide)
  intro k
  induction k with
  | zero =>
    intro _ q hq
    rw [start_count]
    exact (all q hq).vanishes (constraints_closed q 0) (sections q)
  | succ k ih =>
    intro hk q hq n hn
    let i : Fin 9 := ⟨k, hk⟩
    have h : q ||| 2^i.val < 2^9 :=
      Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by decide) i.isLt)
    change diff ds (partialCount q (i.val+1)) n = 0
    rw [remove_eq, diff_sub, ih (by omega) q hq n hn, ih (by omega) _ h n hn, sub_zero]


end AdditiveSquares
