module

public import Mathlib

@[expose] public section

namespace PerfectAnonymous

abbrev K := Fin 8
abbrev Seat := Fin 5
abbrev Coord := Fin 8
abbrev Share := Coord → K
abbrev Seed := Share × Share

/-- Recovery from any three seats and exact uniformity of distinct ordered pairs and of single shares. -/
theorem perfectUniformSharing :
    ∃ (share : Bool → Seed → Seat → Share) (decode : Share → Share → Share → Bool),
      (∀ s r i j k, i ≠ j → i ≠ k → j ≠ k →
        decode (share s r i) (share s r j) (share s r k) = s) ∧
      (∀ s i j, i ≠ j → ∀ x y, ∃! r, (share s r i, share s r j) = (x,y)) ∧
      (∀ s i x, Nonempty ({r : Seed // share s r i = x} ≃ Share)) := by
  sorry

/-- The alphabet has 2^24 elements. -/
theorem share_card : Fintype.card Share = 2^24 := by
  sorry

/-- The dealer seed has 2^48 values. -/
theorem seed_card : Fintype.card Seed = 2^48 := by
  sorry

end PerfectAnonymous
