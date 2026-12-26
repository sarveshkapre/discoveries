module

public import Mathlib

@[expose] public section

namespace FourTriples

open Finset

abbrev Position := Fin 4
abbrev Digit := Fin 3
abbrev BaseSeed := Digit × Bool
abbrev Input := Position → BaseSeed
abbrev Symbol (i : Position) := {r : Position // r ≠ i} → Digit
abbrev Word := (i : Position) → Symbol i

def ternaryWord (r : BaseSeed) : Digit → Digit :=
  let s : Digit := if r.2 then 1 else 0
  ![r.1, r.1 + s, r.1 + s + s]

def ternaryPair (a b x y : Digit) : Prop :=
  ∃ r : BaseSeed, ternaryWord r a = x ∧ ternaryWord r b = y

instance (a b x y : Digit) : Decidable (ternaryPair a b x y) := by
  unfold ternaryPair
  infer_instance

def placed (r : Position) (t : Digit) : {i : Position // i ≠ r} :=
  ⟨r.succAbove t, Fin.succAbove_ne r t⟩

def localIndex (r : Position) (i : {j : Position // j ≠ r}) : Digit :=
  ⟨if i.val.val < r.val then i.val.val else i.val.val - 1, by
    split
    · rename_i h
      exact Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ r.isLt)
    · exact Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ i.val.isLt) 1)⟩

def encode (s : Input) : Word :=
  fun i r => ternaryWord (s r.val) (localIndex r.val ⟨i, Ne.symm r.property⟩)

/-- Check the two components stored at both positions. -/
def pairCheck (i j : Position) (x : Symbol i) (y : Symbol j) : Prop :=
  ∀ r : Position, ∀ (hi : i ≠ r) (hj : j ≠ r),
    ternaryPair (localIndex r ⟨i,hi⟩) (localIndex r ⟨j,hj⟩)
      (x ⟨r,Ne.symm hi⟩) (y ⟨r,Ne.symm hj⟩)

abbrev compatible (w : Word) (i j : Position) : Prop :=
  pairCheck i j (w i) (w j)

def distance (x y : Word) : ℕ := (univ.filter fun i => x i ≠ y i).card

/-- The four-coordinate code has the indicated size, distance and extension properties. -/
theorem interiorConflictCheckable :
    (∀ i, Fintype.card (Symbol i) = 27) ∧
    Fintype.card Input = 1296 ∧ 27^2 < Fintype.card Input ∧
    Function.Injective encode ∧
    (∀ s t : Input, s ≠ t → 2 ≤ distance (encode s) (encode t)) ∧
    (∃ s t : Input, distance (encode s) (encode t) = 2) ∧
    (∀ w i j, i ≠ j →
      (compatible w i j ↔ ∃ s, encode s i = w i ∧ encode s j = w j)) ∧
    (∀ w, (∀ i j, i ≠ j → compatible w i j) ↔ ∃ s, encode s = w) ∧
    (∀ w (I : Finset Position), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → compatible w i j) →
      ∃ s, ∀ i ∈ I, encode s i = w i) := by
  sorry

end FourTriples
