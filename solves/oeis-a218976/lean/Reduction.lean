import Soundness
import Greedy

/-!
# Reduction of the corrected conjecture to one finite Boolean evaluation

The conclusion uses the original definition of the terms. All results in
this file use the three standard axioms or a subset of them.
-/

namespace StrictFactorial

open OMA.S_oeis_a218976_c2

theorem values (cert : cover 24 0 0 = true) :
    a 58 = 533792964192497 ∧
      ∀ m, 1 ≤ m → m < 58 → m ≠ 5 → a m % 5 = 1 := by
  have h := all_good cert
  refine ⟨value_at_58 h, ?_⟩
  have early : ∀ m, 1 ≤ m → m < 58 → m ≠ 5 →
      (choices.take m).getD (m - 1) 0 % 5 = 1 := by decide +kernel
  intro m hm hlt h5
  unfold a
  rw [prefix_eq (admissible h) m (by omega)]
  exact early m hm hlt h5

theorem disproof_of_cover (cert : cover 24 0 0 = true) :
    ¬ (∀ n, 1 ≤ n → n ≠ 5 → a n % 5 = 1) := by
  intro h
  have contra := h 58 (by decide) (by decide)
  rw [(values cert).1] at contra
  norm_num at contra

end StrictFactorial
