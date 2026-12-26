module

public import Mathlib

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

/-- The eight-for-five scheme over the field of 101 elements satisfies linear decoding and privacy by fiber equivalence. -/
theorem eightForFive : EightForFive := by
  sorry

section Rigidity

variable {G R : Type*} [Fintype G] [AddCommMonoid R]

open scoped BigOperators

noncomputable def fiberMass {V : Type*} (weight : G → R) (view : G → V) (v : V) : R :=
  by
    classical
    exact ∑ x ∈ Finset.univ.filter (fun x => view x = v), weight x

variable [AddGroup G]

/-- With joint injectivity, privacy factorization and a spanning family of view-preserving periods, all dealer weights are equal. -/
theorem weights_constant_of_private_views {I S : Type*} {V : I → Type*}
    (weight : G → R) (secret : G → S) (view : ∀ i, G → V i) (uniformPart : R → R)
    (periods : Set G) (span : AddSubgroup.closure periods = ⊤)
    (viewsInjective : ∀ i, Function.Injective (fun x => (secret x, view i x)))
    (factorization : ∀ i x, fiberMass weight (fun y => (secret y, view i y))
      (secret x, view i x) = uniformPart (fiberMass weight (view i) (view i x)))
    (periodCovered : ∀ z ∈ periods, ∃ i, ∀ x, view i (x + z) = view i x) :
    ∀ x, weight x = weight 0 := by
  sorry

end Rigidity

end CircleSharing
