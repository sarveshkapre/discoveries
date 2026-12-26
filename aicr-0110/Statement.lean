module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace CircleSharing

abbrev F := ZMod 101
abbrev Secret := Fin 5 → F
abbrev Dealer := Fin 43 → F
abbrev Shares := Fin 56 → F

/-- Bit p denotes participant p. Runs wrap from participant 6 to 0. -/
def hasRun (m : Fin 128) : Bool :=
  (List.finRange 7).any fun start =>
    (List.finRange 5).all fun offset => m.val.testBit ((start.val + offset.val) % 7)

/-- Each participant receives one contiguous block of eight field elements. -/
def visible (m : Nat) (i : Fin 56) : Bool := m.testBit (i.val / 8)

def secretIndex (j : Fin 5) : Fin 43 := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right 5 38)⟩

def encode (a : Fin 56 → Fin 43 → F) (x : Dealer) (i : Fin 56) : F :=
  ∑ c, a i c * x c

/-- With five secret coordinates fixed, the remaining 38 coordinates range
uniformly. Counting this fiber gives the numerator of the view probability. -/
def Fiber (send : Dealer → Shares) (s : Secret) (m : Nat) (v : Shares) :=
  {x : Dealer // (∀ j, x (secretIndex j) = s j) ∧
    (∀ i, visible m i = true → send x i = v i)}

/-- Existence of a linear encoder with local reconstruction and a bijection
between the observation fibers of every two secrets at each forbidden set. -/
def EightForFive : Prop :=
  ∃ a : Fin 56 → Fin 43 → F, ∀ m : Fin 128,
    (hasRun m = true → ∀ j : Fin 5, ∃ coeff : Fin 56 → F,
      (∀ i, visible m.val i = false → coeff i = 0) ∧
      (∀ x : Dealer, ∑ i, coeff i * encode a x i = x (secretIndex j))) ∧
    (hasRun m = false → ∀ (s t : Secret) (v : Shares),
      Nonempty (Fiber (encode a) s m.val v ≃ Fiber (encode a) t m.val v))

end CircleSharing
