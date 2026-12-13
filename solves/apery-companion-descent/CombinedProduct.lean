import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/- The algebraic part of descending the combined row product.
   Work in a quotient in which N² vanishes. -/
namespace Companion
variable {R : Type*} [CommRing R]

def units (N : R) (xs : List R) : R := (xs.map (fun x => 1 + N*x)).prod

theorem linear_units (N : R) (hN : N*N = 0) (xs : List R) :
    units N xs = 1 + N * xs.sum := by
  induction xs with
  | nil => simp [units]
  | cons x xs ih =>
    change (1 + N*x) * units N xs = _
    rw [ih, List.sum_cons]
    calc
      _ = 1 + N * (x + xs.sum) + N*N*(x*xs.sum) := by ring
      _ = _ := by rw [hN, zero_mul, add_zero]

/-- One factor J is enough to absorb the entire harmonic correction. -/
theorem absorbed (N j J A g w : R) (xs : List R) (hN : N*N = 0)
    (hj : j*J = N*g) (hs : xs.sum = j*w) :
    A*J * units N xs = A*J := by
  rw [linear_units N hN, hs]
  calc
    _ = A*J + A*N*(j*J)*w := by ring
    _ = A*J + N*N*(A*g*w) := by rw [hj]; ring
    _ = _ := by rw [hN, zero_mul, add_zero]

/-- A summand with a squared multiple of N contributes nothing. -/
theorem killed (N a u : R) (hN : N*N = 0) : a * (N*u)^2 = 0 := by
  calc
    _ = N*N*(a*u^2) := by ring
    _ = _ := by rw [hN, zero_mul]

/-- Separate the indices divisible by p, including zero. -/
theorem collect (p : ℕ) (f g : ℕ → R)
    (h : ∀ j, f j = if p ∣ j then g (j / p) else 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), f j = ∑ b ∈ Finset.range (k/p+1), g b := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, h]
    by_cases hd : p ∣ k+1
    · rw [if_pos hd, Nat.succ_div_of_dvd hd, Finset.sum_range_succ (n := k / p + 1)]
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd, add_zero]

/-- The two row sums agree whenever the factorizations from the text hold. -/
theorem digit_descent (N : R) (p : ℕ) (f g : ℕ → R) (hN : N*N=0)
    (drop : ∀ j, ¬ p ∣ j → ∃ a u, f j = a * (N*u)^2)
    (split : ∀ j, p ∣ j → ∃ (a J b w : R) (xs : List R),
      (j:R)*J = N*b ∧ xs.sum = (j:R)*w ∧
      f j = a*J * units N xs ∧ g (j/p) = a*J) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), f j = ∑ b ∈ Finset.range (k/p+1), g b := by
  apply collect
  intro j
  by_cases hd : p ∣ j
  · obtain ⟨a,J,b,w,xs,hj,hs,hf,hg⟩ := split j hd
    rw [if_pos hd, hf, hg, absorbed N j J a b w xs hN hj hs]
  · obtain ⟨a,u,hf⟩ := drop j hd
    rw [if_neg hd, hf, killed N a u hN]

#print axioms linear_units
#print axioms absorbed
#print axioms killed
#print axioms collect
#print axioms digit_descent

end Companion
