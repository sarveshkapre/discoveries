import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The six leading blocks of OEIS A333302

In little-endian order a decreasing decimal arrangement is an increasing list.
Trailing zeros therefore act by scaling, even if the block itself contains zeros.
-/

namespace SortedDoubling

/-- Sort the decimal digits in descending written order, then double. -/
def step (x : ℕ) : ℕ :=
  2 * Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·))

/-- The OEIS index starts at one. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => step (a (n + 1))

private lemma zero_first (l : List ℕ) :
    List.orderedInsert (· ≤ ·) 0 l = 0 :: l := by
  cases l <;> simp [List.orderedInsert]

private lemma sort_zeros (k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).insertionSort (· ≤ ·) =
      List.replicate k 0 ++ l.insertionSort (· ≤ ·) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.insertionSort_cons, ih, zero_first]

/-- Zeros already at the end survive the step unchanged. -/
theorem scale (k : ℕ) {x : ℕ} (hx : 0 < x) : step (10 ^ k * x) = 10 ^ k * step x := by
  unfold step
  rw [Nat.digits_base_pow_mul (by decide) hx, sort_zeros, Nat.ofDigits_append,
    Nat.ofDigits_replicate_zero, Nat.zero_add, List.length_replicate, Nat.mul_left_comm]

/-- The six entries are in chronological order, beginning at index 15. -/
def block (r : ℕ) : ℕ :=
  [17508442, 17508842, 17750842, 17550842, 17510842, 17508422][r]?.getD 0

private lemma base : a 15 = 10 ^ 2 * block 0 := by decide +kernel

private lemma cycle : ∀ i : Fin 6, step (block i.val) = 10 * block ((i.val + 1) % 6) := by
  decide +kernel

private lemma block_data : ∀ i : Fin 6, 0 < block i.val ∧
    (Nat.digits 10 (block i.val)).length = 8 ∧ block i.val % 10 = 2 := by
  decide +kernel

/-- The exact value at every index starting with the first cyclic term. -/
theorem formula (k : ℕ) : a (15 + k) = 10 ^ (k + 2) * block (k % 6) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    change a (15 + k + 1) = _
    have h : a (15 + k + 1) = step (a (15 + k)) := by
      rw [Nat.add_comm 15 k, show k + 15 = k + 14 + 1 by omega]
      rfl
    let r : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    rw [h, ih, scale _ (block_data r).1, cycle r, ← Nat.mul_assoc, ← pow_succ]
    rw [show (r.val + 1) % 6 = (k + 1) % 6 from Nat.mod_add_mod k 6 1]

/-- The first eight digits in written order. -/
def front (n : ℕ) := ((Nat.digits 10 (a n)).reverse).take 8

/-- The prefix is followed by exactly k + 2 zeros. Its own last digit is 2. -/
theorem digits (k : ℕ) :
    front (15 + k) = (Nat.digits 10 (block (k % 6))).reverse ∧
    (Nat.digits 10 (a (15 + k))).reverse = front (15 + k) ++ List.replicate (k + 2) 0 ∧
    (front (15 + k)).length = 8 ∧ block (k % 6) % 10 = 2 := by
  obtain ⟨hp, hl, hd⟩ := block_data ⟨k % 6, by omega⟩
  have h : (Nat.digits 10 (a (15 + k))).reverse =
      (Nat.digits 10 (block (k % 6))).reverse ++ List.replicate (k + 2) 0 := by
    rw [formula, Nat.digits_base_pow_mul (by decide) hp, List.reverse_append,
      List.reverse_replicate]
  have hf : front (15 + k) = (Nat.digits 10 (block (k % 6))).reverse := by
    unfold front
    rw [h, List.take_append_of_le_length (by simpa using hl.ge), List.take_of_length_le]
    simpa using hl.le
  rw [hf]
  exact ⟨rfl, h, by simpa using hl, hd⟩

private lemma distinct : ∀ i j : Fin 6,
    (Nat.digits 10 (block i.val)).reverse = (Nat.digits 10 (block j.val)).reverse →
      i.val = j.val := by
  decide +kernel

/-- Two cyclic positions agree exactly when they have the same residue modulo six. -/
theorem same_front (k l : ℕ) :
    front (15 + k) = front (15 + l) ↔ k % 6 = l % 6 := by
  rw [(digits k).1, (digits l).1]
  exact ⟨distinct ⟨_, by omega⟩ ⟨_, by omega⟩, fun h => by rw [h]⟩

theorem period (k : ℕ) : front (15 + k + 6) = front (15 + k) := by
  rw [Nat.add_assoc, same_front]
  omega

/-- The period-six law cannot be extended one position earlier. -/
theorem onset : front 14 ≠ front 20 := by decide +kernel


/-- Characterize every positive period, including the earliest possible start. -/
theorem periods {p t : ℕ} (hp : 0 < p) :
    (∀ n ≥ t, front (n + p) = front n) ↔ 15 ≤ t ∧ 6 ∣ p := by
  constructor
  · intro h
    have hs := h (15 + t) (by omega)
    rw [Nat.add_assoc, same_front] at hs
    have hd : 6 ∣ p := by omega
    refine ⟨?_, hd⟩
    by_contra! ht
    apply onset
    rw [← h 14 (by omega)]
    have he := (same_front (p - 1) 5).mpr (by omega)
    rwa [show 15 + (p - 1) = 14 + p by omega] at he
  · rintro ⟨ht, hd⟩ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ n by omega)
    rw [Nat.add_assoc, same_front]
    omega


end SortedDoubling
