module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/StrengthPair.lean

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/- Bijections for the normalized parameters after applying the four
   classification theorems of Stufken and Tang. The array classification
   in arbitrary strength is an input to the written argument. -/
namespace StrengthPair

/-- The first slot is the last gap. The left branch has a nonnegative
minimum and the right branch a strictly negative one. -/
def expand : (ℕ × (ℕ ⊕ ℕ)) → ℕ × ℕ
  | (z, .inl h) => (z+h,z)
  | (z, .inr h) => (z,z+h+1)

def compress (p : ℕ × ℕ) : ℕ × (ℕ ⊕ ℕ) :=
  if p.2 ≤ p.1 then (p.2,.inl (p.1-p.2))
  else (p.1,.inr (p.2-p.1-1))

def signEquiv : ℕ × (ℕ ⊕ ℕ) ≃ ℕ × ℕ where
  toFun := expand
  invFun := compress
  left_inv := by
    rintro ⟨z, h|h⟩
    · change (if z ≤ z + h then (z, Sum.inl (z + h - z)) else _) = _
      rw [if_pos (Nat.le_add_right z h), Nat.add_sub_cancel_left]
    · change (if z + h + 1 ≤ z then _ else (z, Sum.inr (z + h + 1 - z - 1))) = _
      rw [if_neg (Nat.not_le.mpr (Nat.lt_add_one_of_le (Nat.le_add_right z h))),
        Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  right_inv := by
    rintro ⟨i, j⟩
    change expand (if j ≤ i then (j, Sum.inl (i - j)) else (i, Sum.inr (j - i - 1))) = (i, j)
    split
    · next h =>
        change (j + (i - j), j) = (i, j)
        rw [Nat.add_sub_of_le h]
    · next h =>
        change (i, i + (j - i - 1) + 1) = (i, j)
        rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)),
          Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))]

def signedWeight (r : ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl h => (r-1)*h
  | .inr h => (r+1)*(h+1)

theorem signWeight (r : ℕ) (hr : 1 ≤ r) (z : ℕ) (s : ℕ ⊕ ℕ) :
    let p := signEquiv (z,s)
    2*r*z + signedWeight r s = (r-1)*p.1 + (r+1)*p.2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  cases s <;> simp [signEquiv, signedWeight, expand, Nat.succ_eq_add_one] <;> ring

variable {A : Type*} (w : A → ℕ)

/-- Nonnegative free final coordinate in the odd-strength case. -/
abbrev Free (n : ℕ) := {p : A × ℕ // w p.1 + 2*p.2 = n}

/-- Marked gap or minimum in the even-strength case. -/
abbrev Marked (r n : ℕ) := {p : A × Fin (r+1) // w p.1 + 2*p.2.val = n}

def classify (r n : ℕ) (p : Free w (n + 2*(r+1))) :
    Marked w r (n + 2*(r+1)) ⊕ Free w n :=
  if h : p.val.2 < r+1 then
    .inl ⟨(p.val.1, ⟨p.val.2,h⟩),p.property⟩
  else
    .inr ⟨(p.val.1,p.val.2-(r+1)),by
      change w p.val.1 + 2*(p.val.2-(r+1)) = n
      have := p.property
      omega⟩

def merge (r n : ℕ) :
    (Marked w r (n + 2*(r+1)) ⊕ Free w n) → Free w (n + 2*(r+1))
  | .inl x => ⟨(x.val.1,x.val.2.val),x.property⟩
  | .inr x => ⟨(x.val.1,x.val.2+(r+1)),by
      change w x.val.1 + 2*(x.val.2+(r+1)) = n + 2*(r+1)
      rw [Nat.mul_add, ← Nat.add_assoc, x.property]⟩

def strengthStep (r n : ℕ) :
    Free w (n + 2*(r+1)) ≃ Marked w r (n + 2*(r+1)) ⊕ Free w n where
  toFun := classify w r n
  invFun := merge w r n
  left_inv := by
    rintro ⟨⟨x,j⟩,h⟩
    simp only [classify]
    split <;> simp [merge]
    omega
  right_inv := by
    rintro (⟨⟨x,⟨j,hj⟩⟩,h⟩|⟨⟨x,j⟩,h⟩)
    · simp [merge, classify, hj]
    · simp [merge, classify, show ¬ j+(r+1) < r+1 by omega]

def lowIndex (r n : ℕ) (hn : n < 2*(r+1)) : Free w n ≃ Marked w r n where
  toFun p := ⟨(p.val.1,⟨p.val.2, by have := p.property; omega⟩),p.property⟩
  invFun p := ⟨(p.val.1,p.val.2.val),p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem countStep (r n : ℕ) [Finite (Marked w r (n + 2*(r+1)))] [Finite (Free w n)] :
    Nat.card (Free w (n + 2*(r+1))) =
      Nat.card (Marked w r (n + 2*(r+1))) + Nat.card (Free w n) := by
  rw [Nat.card_congr (strengthStep w r n), Nat.card_sum]

#print axioms signEquiv
#print axioms signWeight
#print axioms strengthStep
#print axioms lowIndex
#print axioms countStep

end StrengthPair
