module

public import Std

@[expose] public section

/-
An explicit 30-word trifferent code of length 10.
Every proof uses kernel reduction (`decide`), never `native_decide`.
No assertion of optimality or bibliographic priority is made.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Trifferent30

def rows : Array (Array (Fin 3)) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 1, 2, 0, 1, 2, 2, 2, 1],
  #[2, 0, 2, 1, 0, 2, 1, 1, 1, 1],
  #[0, 1, 1, 1, 0, 0, 0, 1, 2, 0],
  #[1, 1, 2, 0, 0, 1, 2, 0, 1, 1],
  #[2, 1, 0, 2, 0, 2, 1, 2, 0, 0],
  #[0, 2, 2, 2, 0, 0, 0, 2, 1, 0],
  #[1, 2, 0, 1, 0, 1, 2, 1, 0, 1],
  #[2, 2, 1, 0, 0, 2, 1, 0, 2, 0],
  #[0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
  #[1, 0, 1, 2, 1, 2, 0, 0, 0, 1],
  #[2, 0, 2, 1, 1, 0, 2, 2, 2, 1],
  #[0, 1, 1, 1, 1, 1, 1, 2, 0, 0],
  #[1, 1, 2, 0, 1, 2, 0, 1, 2, 1],
  #[2, 1, 0, 2, 1, 0, 2, 0, 1, 1],
  #[0, 2, 2, 2, 1, 1, 1, 0, 2, 0],
  #[1, 2, 0, 1, 1, 2, 0, 2, 1, 1],
  #[2, 2, 1, 0, 1, 0, 2, 1, 0, 1],
  #[0, 0, 0, 0, 2, 2, 2, 2, 2, 1],
  #[1, 0, 1, 2, 2, 0, 1, 1, 1, 1],
  #[2, 0, 2, 1, 2, 1, 0, 0, 0, 1],
  #[0, 1, 1, 1, 2, 2, 2, 0, 1, 1],
  #[1, 1, 2, 0, 2, 0, 1, 2, 0, 0],
  #[2, 1, 0, 2, 2, 1, 0, 1, 2, 0],
  #[0, 2, 2, 2, 2, 2, 2, 1, 0, 1],
  #[1, 2, 0, 1, 2, 0, 1, 0, 2, 1],
  #[2, 2, 1, 0, 2, 1, 0, 2, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 1, 1, 2],
  #[0, 1, 2, 0, 0, 0, 2, 2, 0, 2],
  #[1, 1, 2, 0, 1, 2, 1, 2, 0, 2]
]

def code (i : Fin 30) (j : Fin 10) : Fin 3 := (rows[i.val]!)[j.val]!

def IsTrifferent {m n : Nat} (C : Fin m → Fin n → Fin 3) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ∃ j, C a j ≠ C b j ∧ C a j ≠ C c j ∧ C b j ≠ C c j

theorem distinct_rows : ∀ a b : Fin 30, a ≠ b →
    ∃ j : Fin 10, code a j ≠ code b j := by
  decide

theorem code_injective : ∀ a b : Fin 30, code a = code b → a = b := by
  intro a b h
  by_cases hab : a = b
  · exact hab
  · obtain ⟨j, hj⟩ := distinct_rows a b hab
    exact False.elim (hj (congrFun h j))

theorem code_trifferent : IsTrifferent code := by
  unfold IsTrifferent
  decide

theorem exists_thirty_words_length_ten :
    ∃ C : Fin 30 → Fin 10 → Fin 3,
      (∀ a b, C a = C b → a = b) ∧ IsTrifferent C := by
  exact ⟨code, code_injective, code_trifferent⟩

#print axioms distinct_rows
#print axioms code_injective
#print axioms code_trifferent
#print axioms exists_thirty_words_length_ten

end Trifferent30
