module

public import Mathlib.Tactic

@[expose] public section

/-- A fooling set has size at most the number of subsets of size at most 2^d of the displayed finite slot type. -/
theorem PEqualNP.PaidDepth.FoolingBound :
    ∀ (r c k d m : Nat) (A : Fin k → Bool → Set (Fin r)) (B : Fin k → Bool → Set (Fin c))
      (deps : Fin k → Bool → Fin k → Prop) (level : Fin k → Nat)
      (wire : Fin k → Fin r × Fin c → Prop) (row : Set (Fin r)) (col : Set (Fin c))
      (use : Fin k → Prop) (G : Fin r × Fin c → Prop) (points : Fin m → Fin r × Fin c),
    (∀ i e j, deps i e j → level j < level i) →
    (∀ i x, wire i x ↔ ∀ e, x.1 ∈ A i e ∨ x.2 ∈ B i e ∨ ∃ j, deps i e j ∧ wire j x) →
    (∀ i, use i → level i ≤ d) →
    (∀ x, G x ↔ x.1 ∈ row ∨ x.2 ∈ col ∨ ∃ i, use i ∧ wire i x) →
    (∀ i, G (points i)) →
    (∀ i j, i ≠ j → ¬ (G ((points i).1,(points j).2) ∧ G ((points j).1,(points i).2))) →
    m ≤ Fintype.card {s : Finset ((Fin k × ((Bool × Bool) ⊕ (Bool × Bool))) ⊕ Bool) //
      s.card ≤ 2^d} := by
  sorry

/-- An intersection of 2^h blocks of b rectangles has a balanced formula at depth h+1 with (b+1)2^h minus one paid gates. -/
theorem PEqualNP.PaidDepth.DigitFormula :
    ∀ (r c b h : Nat) (A : Nat → Nat → Set (Fin r)) (B : Nat → Nat → Set (Fin c))
      (P : Nat → Nat → Set (Fin r × Fin c) → Prop),
    (∀ d (U : Set (Fin r)), P 0 d {x | x.1 ∈ U}) → (∀ d (V : Set (Fin c)), P 0 d {x | x.2 ∈ V}) →
    (∀ i j d U V, P i d U → P j d V → P (i+j) d (U ∪ V)) →
    (∀ i j d U V, P i d U → P j d V → P (i+j+1) (d+1) (U ∩ V)) →
    ∃ k, k+1 = (b+1)*2^h ∧ P k (h+1)
      {x | ∀ t < 2^h, ∃ z < b, x.1 ∈ A t z ∧ x.2 ∈ B t z} := by
  sorry

/-- A parallel layer grouped in 2^h blocks of g tests admits a complement formula at depth h+1 with (2^g+1)2^h minus one paid gates. -/
theorem PEqualNP.PaidDepth.ParallelComplement :
    ∀ (r c g h : Nat) (A : Nat → Fin g → Bool → Set (Fin r))
      (B : Nat → Fin g → Bool → Set (Fin c)) (row : Set (Fin r)) (col : Set (Fin c))
      (P : Nat → Nat → Set (Fin r × Fin c) → Prop),
    (∀ d (U : Set (Fin r)), P 0 d {x | x.1 ∈ U}) →
    (∀ d (V : Set (Fin c)), P 0 d {x | x.2 ∈ V}) →
    (∀ i j d U V, P i d U → P j d V → P (i+j) d (U ∪ V)) →
    (∀ i j d U V, P i d U → P j d V → P (i+j+1) (d+1) (U ∩ V)) →
    ∃ k, k+1 = (2^g+1)*2^h ∧ P k (h+1)
      {x | ¬ (x.1 ∈ row ∨ x.2 ∈ col ∨ ∃ t < 2^h, ∃ i : Fin g,
        ∀ e : Bool, x.1 ∈ A t i e ∨ x.2 ∈ B t i e)} := by
  sorry
