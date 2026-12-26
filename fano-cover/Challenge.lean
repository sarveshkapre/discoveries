module

public import Mathlib.Tactic

@[expose] public section

namespace FusionCanonical

variable {R C X : Type*}

abbrev Zero (G : R → C → Prop) := {z : R × C // ¬ G z.1 z.2}

def row (G : R → C → Prop) (r : R) : Set (Zero G) := {z | z.val.1 = r}
def col (G : R → C → Prop) (c : C) : Set (Zero G) := {z | z.val.2 = c}

def SemiFilter (F : Set (Set X)) : Prop :=
  F.Nonempty ∧ ∅ ∉ F ∧ ∀ S ∈ F, ∀ T, S ⊆ T → T ∈ F

def canonical (G : R → C → Prop) (r : R) (c : C) : Set (Set (Zero G)) :=
  {W | row G r ⊆ W ∨ col G c ⊆ W}

def Covers (F : Set (Set X)) (E H : Set X) : Prop :=
  E ∈ F ∧ H ∈ F ∧ E ∩ H ∉ F

def Preserves (F : Set (Set X)) (E H : Set X) : Prop :=
  E ∈ F → H ∈ F → E ∩ H ∈ F

end FusionCanonical

namespace FusionFull

open FusionCanonical

variable {R C X I : Type*}

def FullCover (G : R → C → Prop) (k : ℕ) : Prop :=
  ∃ E H : Fin k → Set (Zero G), ∀ r c, G r c →
    ∀ F : Set (Set (Zero G)), SemiFilter F →
      row G r ∈ F → col G c ∈ F → ∃ i, ¬ Preserves F (E i) (H i)

end FusionFull

namespace FusionMixed

open FusionCanonical FusionFull

variable {R C X I : Type*}

def upTwo (A B : Set X) : Set (Set X) := {W | A ⊆ W ∨ B ⊆ W}

def MixedWitness (G : R → C → Prop) (F : Set (Set (Zero G))) : Prop :=
  (∃ r c, G r c ∧ F = canonical G r c) ∨
  (∃ r c, ∃ z : Zero G, G r c ∧ z.val.2 = c ∧
    F = upTwo (row G r) {z}) ∨
  (∃ r c, ∃ z : Zero G, G r c ∧ z.val.1 = r ∧
    F = upTwo (col G c) {z})

def MixedCover (G : R → C → Prop) (k : Nat) : Prop :=
  ∃ E H : Fin k → Set (Zero G),
    ∀ F, MixedWitness G F → ∃ i, Covers F (E i) (H i)

end FusionMixed

namespace FusionProfiles

variable {R C X : Type*} {k : Nat}

/-- 0 is a wildcard; 1 and 2 are the two exclusive operand orientations. -/
abbrev Word (k : Nat) := Fin k → Fin 3

def Opposes (a b : Word k) : Prop :=
  ∃ i, (a i = 1 ∧ b i = 2) ∨ (a i = 2 ∧ b i = 1)

def Compatible (a b : Word k) : Prop := ¬ Opposes a b

def LocalProfileCondition (G : R → C → Prop)
    (rowWords : R → Word k) (colWords : C → Word k) : Prop :=
  (∀ r c, G r c → Opposes (rowWords r) (colWords c)) ∧
  ∀ a c, ¬ G a c → ∃ p : Word k,
    Compatible (rowWords a) p ∧ Compatible (colWords c) p ∧
    ∀ r, G r c → Opposes (rowWords r) p

def LocalProfileModel (G : R → C → Prop) (k : Nat) : Prop :=
  ∃ rowWords : R → Word k, ∃ colWords : C → Word k,
    LocalProfileCondition G rowWords colWords

end FusionProfiles

namespace FusionExamples

def fanoMask (p : Fin 7) : Nat :=
  ([42,25,76,7,82,97,52] : List Nat).getD p.val 0

def fano (p l : Fin 7) : Prop := (fanoMask p).testBit l.val = true

end FusionExamples

namespace FusionFanoLower

open FusionCanonical FusionFull FusionMixed FusionProfiles

/-- A seven-point incidence system with separating triples and unique lines through pairs has no length-three local profile model. -/
theorem no_local_profile_three_of_steiner_seven
    {L : Type*} [Fintype L] (G : Fin 7 → L → Prop) [DecidableRel G]
    (separates : ∀ r s, r ≠ s → ∃ c, G r c ∧ ¬ G s c)
    (triples : ∀ c, ∃ i j k : Fin 7,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ r, G r c ↔ r = i ∨ r = j ∨ r = k)
    (joining : ∀ p q, p ≠ q → ∃! l, G p l ∧ G q l) :
    ¬ LocalProfileModel G 3 := by
  sorry

/-- A mixed fusion cover of the given Fano incidence matrix uses at least four pairs. -/
theorem fano_mixed_lower_bound (k : Nat) (h : MixedCover FusionExamples.fano k) :
    4 ≤ k := by
  sorry

/-- A full fusion cover of the same matrix also needs at least four pairs. -/
theorem fano_full_lower_bound (k : Nat) (h : FullCover FusionExamples.fano k) :
    4 ≤ k := by
  sorry

end FusionFanoLower
