import Mathlib.Data.Nat.Basic

/-! Order the residues around a circle, beginning at zero. If every gap
    is at least k and the total slack is less than k, the ranks respect
    every additive relation among the occupied points. -/
namespace GapCompression

def spaced (x : ℕ → ℕ) (n k r : ℕ) : Prop :=
  x 0 = 0 ∧
  (∀ i, i + 1 < n → x i + k ≤ x (i+1)) ∧
  x (n-1) + k ≤ k*n + r

theorem distance {x : ℕ → ℕ} {n k r : ℕ} (h : spaced x n k r)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) : x i + k*j ≤ x j + k*i := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    have a := ih (by omega)
    have b := h.2.1 j hj
    rw [Nat.mul_succ]
    omega

theorem tiny {x : ℕ → ℕ} {n k r : ℕ} (h : spaced x n k r)
    {i : ℕ} (hi : i < n) :
    k*i ≤ x i ∧ x i ≤ k*i + r := by
  have a := distance h (Nat.zero_le i) hi
  rw [h.1, Nat.mul_zero] at a
  have b := distance h (show i ≤ n-1 by omega) (by omega)
  have c := h.2.2
  have e : k*n = k*(n-1)+k := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  omega

theorem near {a b k : ℕ} (l : k*a < k*b + k) (u : k*b < k*a + k) : a = b := by
  rw [← Nat.mul_succ] at l u
  by_cases lt : a < b
  · have := Nat.mul_le_mul_left k lt
    omega
  · by_cases gt : b < a
    · have := Nat.mul_le_mul_left k gt
      omega
    · omega

theorem ordered {x : ℕ → ℕ} {n k r : ℕ} (h : spaced x n k r) (hk : r < k)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : x i ≤ x j) : i ≤ j := by
  by_cases he : i ≤ j
  · exact he
  · have a := distance h (show j+1 ≤ i by omega) hi
    have b := h.2.1 j (by omega)
    have c := Nat.mul_le_mul_left k (show j+1 ≤ i by omega)
    omega

theorem rank_sum {x : ℕ → ℕ} {n k r : ℕ} (h : spaced x n k r) (hk : r < k)
    {i j t : ℕ} (hi : i < n) (hj : j < n) (ht : t < n)
    (rel : x i + x j = x t ∨ x i + x j = x t + (k*n+r)) :
    i + j = t ∨ i + j = t+n := by
  obtain ⟨ai,bi⟩ := tiny h hi
  obtain ⟨aj,bj⟩ := tiny h hj
  obtain ⟨at₁,bt⟩ := tiny h ht
  rcases rel with he|he
  · have d := distance h (ordered h hk hi ht (by omega)) ht
    left
    apply near (k:=k) <;> rw [Nat.mul_add] <;> omega
  · have e := Nat.mul_le_mul_left k (show j+1 ≤ n by omega)
    rw [Nat.mul_succ] at e
    have d := distance h (ordered h hk ht hi (by omega)) hi
    right
    apply near (k:=k) <;> simp only [Nat.mul_add] <;> omega

#print axioms rank_sum

end GapCompression
