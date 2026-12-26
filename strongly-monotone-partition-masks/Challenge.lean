module

public import Mathlib

@[expose] public section

namespace KurkovA092920

open scoped BigOperators

/-- Assign each element of a partition the least element of its block. -/
def RootForm {n : ℕ} (f : Fin n → Fin n) : Prop :=
  (∀ i, f i ≤ i) ∧ (∀ i, f (f i) = f i)

/-- Minima and maxima of distinct blocks have the same order. -/
def Strong {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i r, f i < r → f r = r → ∃ j, i < j ∧ f j = r

def Partition {n : ℕ} (M : Fin n → Prop) :=
  {f : Fin n → Fin n // RootForm f ∧ Strong f ∧ ∀ i, f i = i ↔ M i}

noncomputable instance {n : ℕ} (M : Fin n → Prop) : Fintype (Partition M) := by
  classical
  unfold Partition
  infer_instance

def Padded {p : ℕ} (M : Fin p → Prop) (j : ℕ) (i : Fin (p+j)) : Prop :=
  ∃ h : i.val < p, M ⟨i.val,h⟩

def Extended {p : ℕ} (M : Fin p → Prop) (t : ℕ) (i : Fin (p+1+t)) : Prop :=
  Padded M (1+t) ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_assoc p 1 t)⟩ ∨ i.val = p

def Mask (N k : ℕ) (i : Fin N) : Prop :=
  i.val = 0 ∨ k.testBit (N-1-i.val) = true

noncomputable def binCount (N k : ℕ) : ℕ := Fintype.card (Partition (Mask N k))

noncomputable def aux (k : ℕ) : ℕ := binCount (k+1) k

def StrongPartitions (N : ℕ) := {f : Fin N → Fin N // RootForm f ∧ Strong f}

noncomputable instance (N : ℕ) : Fintype (StrongPartitions N) := by
  classical
  unfold StrongPartitions
  infer_instance

noncomputable def count (N : ℕ) : ℕ := Fintype.card (StrongPartitions N)

def KurkovAuxiliary (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ t u : ℕ, b (2^t*(2*u+1)) =
    ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * b (2^j*u)

/-- Splitting off the rightmost prescribed block gives a binomial transform of counts for the padded mask. -/
theorem card_partition_split {p t : ℕ} (M : Fin p → Prop) :
    Fintype.card (Partition (Extended M t)) =
      ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * Fintype.card (Partition (Padded M j)) := by
  sorry

/-- Within the stated size range the number of partitions of a mask depends only on its binary value. -/
theorem binCount_eq_aux {N k : ℕ} (hN : 0<N) (hk : k<2^(N-1)) :
    binCount N k = aux k := by
  sorry

/-- The mask counts satisfy the recurrence proposed by Kurkov. -/
theorem aux_recurrence (t u : ℕ) :
    aux (2^t*(2*u+1)) =
      ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * aux (2^j*u) := by
  sorry

/-- The auxiliary sequence is unique and its partial sums count strongly monotone set partitions. -/
theorem a092920 : count 0=1 ∧
    (∃! b : ℕ → ℕ, KurkovAuxiliary b) ∧
    ∀ b : ℕ → ℕ, KurkovAuxiliary b → ∀ n : ℕ,
      count (n+1) = ∑ k ∈ Finset.range (2^n), b k := by
  sorry

end KurkovA092920
