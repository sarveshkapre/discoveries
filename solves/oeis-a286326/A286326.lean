import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Find

/-!
# Regression rows and the largest of two Fibonacci seeds

A097367 starts at two positive integers and subtracts until the next term
would be nonpositive. A286326 allows zero seeds and hits at either seed.
We compare individual attainable costs before passing to the two minima.
-/

namespace Regression

/-- A forward walk starting from u, v. -/
def walk (u v : ℕ) : ℕ → ℕ
  | 0 => u
  | 1 => v
  | i + 2 => walk u v i + walk u v (i + 1)

/-- Backward subtraction, keeping signed terms even beyond the stopping point. -/
def back (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | i + 1 => back y (x - y) i

/-- The last positive term before the first nonpositive one (A097367). -/
def Last (x y r : ℕ) : Prop :=
  ∃ i, (∀ j ≤ i, 0 < back x y j) ∧ back x y i = r ∧ back x y (i + 1) ≤ 0

/-- A total extension of the regression algorithm. -/
def stop (x y : ℕ) : ℕ :=
  if y < x then stop y (x - y) else y
termination_by x

lemma stop_spec {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : Last x y (stop x y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [stop]
    split
    next h =>
      obtain ⟨i, hp, hv, ht⟩ := ih y h hy (Nat.sub_pos_of_lt h)
      rw [Nat.cast_sub h.le] at hp hv ht
      refine ⟨i + 1, ?_, hv, ht⟩
      rintro (_ | j) hj
      · simp [back, hx]
      · exact hp j (by omega)
    next h =>
      refine ⟨1, ?_, rfl, ?_⟩
      · intro j hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [back, hx, hy]
      · simp only [back]
        omega

lemma Last.unique {x y a b : ℕ} (h : Last x y a) (h' : Last x y b) : a = b := by
  obtain ⟨i, hi, ha, hs⟩ := h
  obtain ⟨j, hj, hb, ht⟩ := h'
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((hj (i + 1) h).not_ge hs).elim
  · omega
  · exact ((hi (j + 1) h).not_ge ht).elim

lemma stop_le (x y : ℕ) : stop x y ≤ max x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [stop]
    split
    next h =>
      have := ih y h (x - y)
      omega
    next => exact le_max_right _ _

lemma stop_zero (x : ℕ) : stop x 0 = x := by
  by_cases hx : x = 0
  · rw [hx, stop]
    simp
  rw [stop, if_pos (by omega), Nat.sub_zero, stop, if_neg (by omega)]

/-- One forward step preserves the backward stopping value, including zero seeds. -/
lemma step (a b : ℕ) : stop (a + b) b = stop b a := by
  by_cases h : a = 0
  · rw [h, zero_add, stop_zero, stop, if_neg (by omega)]
  rw [stop, if_pos (by omega), Nat.add_sub_cancel]

lemma invariant (u v i : ℕ) : stop (walk u v (i + 1)) (walk u v i) = stop v u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk, step]
    exact ih

/-- Reversing a regression run visits the given adjacent pair. The two seeds
at the stopping point have maximum exactly equal to its last entry. -/
lemma realize (x y : ℕ) :
    ∃ u v i, walk u v i = y ∧ walk u v (i + 1) = x ∧ max u v = stop x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [stop]
    split
    next h =>
      obtain ⟨u, v, i, hi, hj, hc⟩ := ih y h (x - y)
      refine ⟨u, v, i + 1, hj, ?_, hc⟩
      rw [walk, hi, hj, Nat.sub_add_cancel h.le]
    next h =>
      exact ⟨y, x, 0, rfl, rfl, max_eq_left (by omega)⟩

/-- The row of A097367 as a set, since repetitions do not affect its minimum. -/
def row (n : ℕ) : Set ℕ := {r | ∃ k, 0 < k ∧ k < n ∧ Last n k r}

/-- All candidate costs for A286326. -/
def costs (n : ℕ) : Set ℕ := {m | ∃ u v i, walk u v i = n ∧ max u v = m}

theorem row_subset {n : ℕ} : row n ⊆ costs n := by
  rintro r ⟨k, hk, hkn, hlast⟩
  obtain ⟨u, v, i, _, he, hm⟩ := realize n k
  exact ⟨u, v, i + 1, he, hm.trans ((stop_spec (hk.trans hkn) hk).unique hlast)⟩

lemma first_column {n : ℕ} (hn : 1 < n) : stop n 1 ∈ row n ∧ stop n 1 ≤ n := by
  exact ⟨⟨1, by decide, hn, stop_spec (by omega) (by decide)⟩,
    (stop_le n 1).trans (max_le le_rfl hn.le)⟩

/-- If the previous term lies outside the row, column 1 is already cheap enough. -/
theorem dominate {n m : ℕ} (hn : 1 < n) (hm : m ∈ costs n) :
    ∃ r ∈ row n, r ≤ m := by
  obtain ⟨u, v, i, rfl, rfl⟩ := hm
  obtain ⟨h1, hb⟩ := first_column hn
  cases i with
  | zero => exact ⟨_, h1, hb.trans (le_max_left _ _)⟩
  | succ i =>
    let x := walk u v (i + 1)
    let y := walk u v i
    have hs : stop x y ≤ max u v := (invariant u v i).le.trans (stop_le v u)
      |>.trans (max_comm v u).le
    by_cases h : 0 < y ∧ y < x
    · exact ⟨_, ⟨y, h.1, h.2, stop_spec (by omega) h.1⟩, hs⟩
    refine ⟨_, h1, hb.trans (le_trans ?_ hs)⟩
    by_cases hy : y = 0
    · rw [hy, stop_zero]
    · rw [stop, if_neg (by omega)]
      change x ≤ y
      omega

/-- Fischer's proposed equality, expressed as equality of the two least values. -/
theorem same_minimum {n : ℕ} (hn : 1 < n) :
    ∃ r, IsLeast (row n) r ∧ IsLeast (costs n) r := by
  classical
  have hex : ∃ r, r ∈ row n := ⟨_, (first_column hn).1⟩
  have hr : IsLeast (row n) (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  refine ⟨_, hr, row_subset hr.1, ?_⟩
  intro m hm
  obtain ⟨r, h, hle⟩ := dominate hn hm
  exact (hr.2 h).trans hle

end Regression
