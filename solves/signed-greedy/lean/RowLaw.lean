import Emits
namespace SignedGreedy.Dyadic

/-- Early holes, delayed marks, late holes. -/
def P (L s z : ℕ) := ∃ i < s-1, z = i*L + (L-1)
def Q (m s z : ℕ) := ∃ i < s, z = i*(2*m) + (m-1)
def Late (L s z : ℕ) := ∃ i < s, ∃ j < L-2, z = s*L-1 + i*L + j

structure Laws : Prop where
  span : ∀ {L s : ℕ}, 4 ≤ L → 0 < s → (row L s).sum = 2*(s*L)-3
  holes : ∀ {L s z : ℕ}, 4 ≤ L → 0 < s →
    (emits skip (row L s) z ↔ P L s z ∨ Late L s z)
  marks : ∀ {m s z : ℕ}, 2 ≤ m → 0 < s →
    (emits (fire (s*(2*m)-1)) (row (2*m) s) z ↔
      Late (2*m) s z ∨
      (∃ x, P (2*m) s x ∧ z = (2*(s*(2*m))-3) + x) ∨
      ∃ x, Q m s x ∧ z = m*(2*(s*(2*m))-3) + x)

end SignedGreedy.Dyadic
