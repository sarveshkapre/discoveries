import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs

/-!
# The greedy mixed-pair sequence and the square of Gray code

The Lean index i is zero-based and denotes a(i + 1) of OEIS A276273.
We compare the formula with every infinite continuation of a given prefix.
-/

namespace MixedPairs

/-- The binary reflected Gray permutation A003188. -/
def gray (i : ℕ) : ℕ := i ^^^ (i / 2)

/-- Munn's proposed value, using A064706 = gray composed with gray. -/
def value (i : ℕ) : ℕ := (Nat.digits 2 (gray (gray i))).sum + 1

/-- This residue takes the values 1, 0, 0, 1 on successive blocks of four. -/
def parity (i : ℕ) : ℕ := (1 + i + i / 2) % 2

lemma pattern (i : ℕ) :
    parity i = if i % 4 = 0 ∨ i % 4 = 3 then 1 else 0 := by
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  unfold parity
  rcases hi with h | h | h | h <;> split <;> omega

/-- Seed, repeated oeeo pattern and recovery by taking minima of the mixed pairs. -/
structure Admissible (f : ℕ → ℕ) : Prop where
  seed : f 0 = 1
  residue (i : ℕ) : f i % 2 = parity i
  rebuild (j : ℕ) : min (f (2 * j)) (f (2 * j + 1)) = f j

/-- The mixed adjacent pairs are exactly the ones in the recovery rule. -/
lemma mixed {f : ℕ → ℕ} (h : Admissible f) (i : ℕ) :
    (f i + f (i + 1)) % 2 = 1 ↔ i % 2 = 0 := by
  have h₀ := h.residue i
  have h₁ := h.residue (i + 1)
  unfold parity at *
  omega

/-- At each index the value is the least one allowing a consistent continuation. -/
def Greedy (f : ℕ → ℕ) : Prop :=
  Admissible f ∧ ∀ i g, Admissible g → (∀ j < i, f j = g j) → f i ≤ g i

/-- Paul D. Hanna's XOR description of A064706. -/
lemma gray_twice (i : ℕ) : gray (gray i) = i ^^^ (i / 4) := by
  unfold gray
  rw [Nat.xor_div_two, Nat.div_div_eq_div_mul, Nat.xor_assoc,
    ← Nat.xor_assoc (i / 2), Nat.xor_self, Nat.zero_xor]

lemma weight_step (u : ℕ) :
    (Nat.digits 2 u).sum = (Nat.digits 2 (u / 2)).sum + u % 2 := by
  by_cases h : u = 0
  · simp [h]
  rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h), List.sum_cons, add_comm]

/-- Removing one bit of the index removes one bit of the double Gray code. -/
lemma parent (i : ℕ) : value i = value (i / 2) + (i + i / 4) % 2 := by
  simp only [value, gray_twice]
  rw [weight_step, Nat.xor_mod_two_eq, Nat.xor_div_two,
    show i / 4 / 2 = i / 2 / 4 by omega]
  omega

lemma value_residue (i : ℕ) : value i % 2 = parity i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      decide
    have h := ih (i / 2) (by omega)
    rw [parent i]
    unfold parity at *
    rw [Nat.div_div_eq_div_mul, show 2 * 2 = 4 by rfl] at h
    rw [Nat.add_mod, h, Nat.mod_mod, ← Nat.add_mod]
    omega

lemma children (j : ℕ) :
    value (2 * j) = value j + j / 2 % 2 ∧
    value (2 * j + 1) = value j + (1 + j / 2) % 2 := by
  rw [parent (2 * j), parent (2 * j + 1), show 2 * j / 2 = j by omega,
    show (2 * j + 1) / 2 = j by omega, show 2 * j / 4 = j / 2 by omega,
    show (2 * j + 1) / 4 = j / 2 by omega]
  omega

theorem admissible : Admissible value := by
  refine ⟨by decide, value_residue, ?_⟩
  intro j
  obtain ⟨h₀, h₁⟩ := children j
  omega

lemma from_parent {f : ℕ → ℕ} (h : Admissible f) (i : ℕ) :
    f (i / 2) ≤ f i := by
  have hr := h.rebuild (i / 2)
  by_cases he : 2 * (i / 2) = i
  · rw [he] at hr
    exact hr.ge.trans (min_le_left _ _)
  · rw [show 2 * (i / 2) + 1 = i by omega] at hr
    exact hr.ge.trans (min_le_right _ _)

/-- A stronger comparison than lexicographic minimality. Every admissible
sequence is at least as large in each position, even with a different prefix. -/
theorem least {f : ℕ → ℕ} (h : Admissible f) (i : ℕ) : value i ≤ f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · rw [hi, h.seed, admissible.seed]
    have h₀ := ih (i / 2) (by omega)
    have h₁ := from_parent h i
    have h₂ := (value_residue i).trans (h.residue i).symm
    have h₃ := parent i
    omega

/-- The infinite extension rule determines precisely Munn's formula. -/
theorem formula (f : ℕ → ℕ) :
    Greedy f ↔ ∀ i, f i = (Nat.digits 2 (gray (gray i))).sum + 1 := by
  change Greedy f ↔ ∀ i, f i = value i
  constructor
  · rintro ⟨ha, hg⟩ i
    induction i using Nat.strong_induction_on with
    | h i ih => exact le_antisymm (hg i value admissible ih) (least ha i)
  · intro h
    rw [funext h]
    exact ⟨admissible, fun i _ hg _ => least hg i⟩

/-- Every positive value occurs. At each node one child increases by one. -/
theorem occurs (m : ℕ) : ∃ i, value i = m + 1 := by
  induction m with
  | zero => exact ⟨0, admissible.seed⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨h₀, h₁⟩ := children i
    by_cases h : i / 2 % 2 = 1
    · exact ⟨2 * i, by omega⟩
    · exact ⟨2 * i + 1, by omega⟩

end MixedPairs
