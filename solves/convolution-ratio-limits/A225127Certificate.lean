import Mathlib

namespace InverseNonprimes

open Finset

def nonprime (n : ℕ) : Prop := 0 < n ∧ ¬ n.Prime

instance : DecidablePred nonprime := fun n =>
  inferInstanceAs (Decidable (0 < n ∧ ¬ n.Prime))

/-- The zero-based enumeration begins with one and excludes zero. -/
noncomputable def d (n : ℕ) : ℕ := Nat.nth nonprime n

theorem d_le (n : ℕ) : d n ≤ 2*(n+2) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun k => 2*(k+2))
  · intro k _
    change nonprime (2*(k+2))
    exact ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩
  · intro i _ j _ h
    change 2*(i+2) < 2*(j+2)
    omega

theorem d_geometric (n : ℕ) : (d n : ℝ) ≤ 4 * (3/2 : ℝ)^n := by
  have h : (d n : ℝ) ≤ 2*((n : ℝ)+2) := by exact_mod_cast d_le n
  apply h.trans
  clear h
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    calc
      _ ≤ (2*((n : ℝ)+2))*(3/2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)

private def table : Array ℕ := #[
  1, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20,
  21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35,
  36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51,
  52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66,
  68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82,
  84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96,
  98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 114,
  115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]

def entry (n : ℕ) : ℕ := table[n]?.getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem table_checked :
    ∀ i : Fin 96, nonprime (entry i.val) ∧ Nat.count nonprime (entry i.val) = i.val := by
  decide +kernel

theorem d_eq_entry {n : ℕ} (h : n < 96) : d n = entry n := by
  have he := table_checked ⟨n,h⟩
  have ht := Nat.nth_count he.1
  rwa [he.2] at ht

theorem d_zero : d 0 = 1 := by rw [d_eq_entry (by decide)]; decide +kernel

def left : ℚ := 40594/10^5
def right : ℚ := 40595/10^5
def rootLeft : ℚ := 10^16 / 24633754095588890
def rootRight : ℚ := 10^16 / 24633754095588889
def weight : ℚ := 101/100

theorem endpoints : 0 < left ∧ left < rootLeft ∧ rootLeft < rootRight ∧
    rootRight < right ∧ right < 2/3 := by decide +kernel

def finiteSigned (n : ℕ) : ℤ := (-1 : ℤ)^n * (entry n : ℤ)

def prefixAt (x : ℚ) : ℚ := ∑ n ∈ range 96, (finiteSigned n : ℚ) * x^n

def tailMajorant (x : ℚ) : ℚ := 4*((3/2)*x)^96 / (1-(3/2)*x)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem signs : tailMajorant rootLeft < prefixAt rootLeft ∧
    prefixAt rootRight < -tailMajorant rootRight := by
  decide +kernel

def productEntry : ℕ → ℚ
  | 0 => finiteSigned 0
  | n+1 => (finiteSigned (n+1) : ℚ) + (3/2) * (finiteSigned n : ℚ)

def lower (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), min (productEntry i * left^i) (productEntry i * right^i)

def upper (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), max (productEntry i * left^i) (productEntry i * right^i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem finiteNorm :
    (∑ i ∈ range 15, max |lower (i+1)| |upper (i+1)| * weight^(i+1)) < 1/4 := by
  decide +kernel

theorem tailNorm :
    (12*right / (1-(3/2)*right))*((3/2)*right*weight)^16 /
      (1-(3/2)*right*weight) < 1/8 := by
  decide +kernel

end InverseNonprimes
