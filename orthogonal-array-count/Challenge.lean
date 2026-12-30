module

public import Mathlib

@[expose] public section

namespace A130145

abbrev Runs (n : ℕ) := Fin (8 * n + 4)
abbrev Column := Fin 4
abbrev BinaryArray (n : ℕ) := Runs n → Column → Bool

/-- Strength two with each ordered pair of levels occurring 2n+1 times. -/
def IsOrthogonal {n : ℕ} (a : BinaryArray n) : Prop :=
  ∀ c d : Column, c ≠ d → ∀ x y : Bool,
    (Finset.univ.filter (fun r : Runs n => a r c = x ∧ a r d = y)).card = 2 * n + 1

abbrev OrthogonalArray (n : ℕ) := {a : BinaryArray n // IsOrthogonal a}

/-- The equivalence used by Stufken–Tang. Levels are permuted independently
after choosing a column permutation. -/
def ArrayIso {n : ℕ} (a b : OrthogonalArray n) : Prop :=
  ∃ (r : Equiv.Perm (Runs n)) (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool),
    ∀ i j, b.1 i j = s j (a.1 (r i) (c j))

theorem arrayIso_refl {n : ℕ} (a : OrthogonalArray n) : ArrayIso a a :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl⟩

theorem arrayIso_symm {n : ℕ} {a b : OrthogonalArray n} (h : ArrayIso a b) :
    ArrayIso b a := by
  obtain ⟨r, c, s, h⟩ := h
  refine ⟨r.symm, c.symm, (fun j => (s (c.symm j)).symm), fun i j => ?_⟩
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem arrayIso_trans {n : ℕ} {a b c : OrthogonalArray n}
    (hab : ArrayIso a b) (hbc : ArrayIso b c) : ArrayIso a c := by
  obtain ⟨r₁, c₁, s₁, h₁⟩ := hab
  obtain ⟨r₂, c₂, s₂, h₂⟩ := hbc
  exact ⟨r₂.trans r₁, c₂.trans c₁, (fun j => (s₁ (c₂ j)).trans (s₂ j)),
    fun i j => (h₂ i j).trans (congrArg (s₂ j) (h₁ (r₂ i) (c₂ j)))⟩

def arraySetoid (n : ℕ) : Setoid (OrthogonalArray n) where
  r := ArrayIso
  iseqv := ⟨arrayIso_refl, arrayIso_symm, arrayIso_trans⟩

abbrev ArrayClass (n : ℕ) := Quotient (arraySetoid n)

/-- The two colors of weight one, single color of weight two, and two
colors of weight three from A115266. -/
structure ColoredParts where
  oneA : ℕ
  oneB : ℕ
  two : ℕ
  threeA : ℕ
  threeB : ℕ

def ColoredParts.weight (p : ColoredParts) : ℕ :=
  p.oneA + p.oneB + 2 * p.two + 3 * p.threeA + 3 * p.threeB

/-- For odd index at least three, the number of isomorphism classes of four-column strength-two arrays is the indicated sum of colored partition counts. -/
theorem arrays_count (n : ℕ) :
    Nat.card (ArrayClass (n+1)) =
      ∑ j : Fin (n+1), Nat.card {p : ColoredParts // p.weight = j.val} := by
  sorry

end A130145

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

/-- The sign bijection turns the signed contribution and last gap into two nonnegative part weights. -/
theorem signWeight (r : ℕ) (hr : 1 ≤ r) (z : ℕ) (s : ℕ ⊕ ℕ) :
    let p := signEquiv (z,s)
    2*r*z + signedWeight r s = (r-1)*p.1 + (r+1)*p.2 := by
  sorry

variable {A : Type*} (w : A → ℕ)

/-- Nonnegative free final coordinate in the odd-strength case. -/
abbrev Free (n : ℕ) := {p : A × ℕ // w p.1 + 2*p.2 = n}

/-- Marked gap or minimum in the even-strength case. -/
abbrev Marked (r n : ℕ) := {p : A × Fin (r+1) // w p.1 + 2*p.2.val = n}

/-- Under the stated finiteness conditions the free weight count splits into a marked count and a lower-weight free count. -/
theorem countStep (r n : ℕ) [Finite (Marked w r (n + 2*(r+1)))] [Finite (Free w n)] :
    Nat.card (Free w (n + 2*(r+1))) =
      Nat.card (Marked w r (n + 2*(r+1))) + Nat.card (Free w n) := by
  sorry

variable {r : ℕ}

def bump (p : Fin (r+1)) (i : Fin r) : ℕ := if i.succ = p then 1 else 0

abbrev Admissible (p : Fin (r+1)) := {z : Fin r → ℕ // ∀ i, i.succ = p → 0 < z i}

def restore (p : Fin (r+1)) (y : Fin r → ℕ) : Admissible p :=
  ⟨fun i => y i + bump p i, fun i h => Nat.lt_of_lt_of_eq (Nat.zero_lt_succ (y i)) (congrArg (Nat.add (y i)) (Eq.symm (show bump p i = 1 from if_pos h)))⟩

def markedGaps (p : Fin (r+1)) : (Fin r → ℕ) ≃ Admissible p where
  toFun := restore p
  invFun z i := z.val i - bump p i
  left_inv y := by funext i; simp [restore]
  right_inv z := by
    apply Subtype.ext
    funext i
    change z.val i - bump p i + bump p i = z.val i
    apply Nat.sub_add_cancel
    by_cases h : i.succ = p
    · simpa [bump,h] using (Nat.succ_le_of_lt (z.property i h))
    · simp [bump,h]

def gapWeight (y : Fin r → ℕ) : ℕ := ∑ i, 2*i.succ.val*y i

/-- The marked gap changes weight by twice its position. -/
theorem markedWeight (p : Fin (r+1)) (y : Fin r → ℕ) :
    gapWeight ((markedGaps p) y).val = gapWeight y + 2*p.val := by
  sorry

end StrengthPair
