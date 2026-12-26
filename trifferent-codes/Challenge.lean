module

public import Std

@[expose] public section

namespace Trifferent30

/-- Any three distinct rows have three different symbols somewhere. -/
def IsTrifferent {m n : Nat} (C : Fin m → Fin n → Fin 3) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∃ j, C a j ≠ C b j ∧ C a j ≠ C c j ∧ C b j ≠ C c j

/-- Thirty distinct length-ten ternary words are trifferent. -/
theorem exists_thirty_words_length_ten :
    ∃ C : Fin 30 → Fin 10 → Fin 3,
      (∀ a b, C a = C b → a = b) ∧ IsTrifferent C := by
  sorry

end Trifferent30

namespace ThetaFamily

/-- Every triple of distinct rows is separated in at least one coordinate. -/
def IsTrifferent {m n : Nat} (C : Fin m → Fin n → Fin 3) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∃ j, C a j ≠ C b j ∧ C a j ≠ C c j ∧ C b j ≠ C c j

/-- The symbol two occurs at exactly two coordinates in each row. -/
def HasExactlyTwoTwos {m n : Nat} (C : Fin m → Fin n → Fin 3) : Prop :=
  ∀ i, ∃ u v : Fin n, u ≠ v ∧ ∀ j : Fin n,
    (C i j).val = 2 ↔ j = u ∨ j = v

/-- There are 10t such rows at length 4t+2. -/
theorem certified_family (t : Nat) :
    ∃ C : Fin (10 * t) → Fin (4 * t + 2) → Fin 3,
      (∀ a b, C a = C b → a = b) ∧ IsTrifferent C ∧ HasExactlyTwoTwos C := by
  sorry

/-- Padding yields a family at every length at least six. -/
theorem certified_all_lengths (n : Nat) (hn : 6 ≤ n) :
    ∃ C : Fin (10 * ((n - 2) / 4)) → Fin n → Fin 3,
      (∀ a b, C a = C b → a = b) ∧
      IsTrifferent C ∧ HasExactlyTwoTwos C ∧
      5 * n ≤ 2 * (10 * ((n - 2) / 4)) + 25 := by
  sorry

end ThetaFamily
