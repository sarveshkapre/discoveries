import Variation.Rectangle

/-!
# Sums of relative branch powers

The intensity 1/i of a branch of order i leaves a telescoping sum.
For small exponents use the interval just before i. For large
exponents use the interval just after i.
-/

noncomputable section
namespace Variation
open Finset Real

def mass (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ Ico 1 n, f i / i

theorem mass_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i, 0 < i → i < n → f i ≤ g i) :
    mass n f ≤ mass n g :=
  sum_le_sum fun i hi => div_le_div_of_nonneg_right
    (h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) (by positivity)

theorem mass_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mass n (fun i => c * f i) = c * mass n f := by
  simp only [mass, mul_sum,mul_div_assoc]

theorem mass_add (n : ℕ) (f g : ℕ → ℝ) :
    mass n (fun i => f i + g i) = mass n f + mass n g := by
  simp only [mass, add_div,sum_add_distrib]

theorem mass_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 < i → i < n → 0 ≤ f i) :
    0 ≤ mass n f := by
  simpa [mass] using mass_mono (n := n) (f := fun _ => 0) h

theorem before {b : ℝ} (low : 0 < b) (high : b ≤ 1) {i : ℕ} (hi : 0 < i) :
    b*((i:ℝ)^b/i) ≤ (i:ℝ)^b - ((i-1:ℕ):ℝ)^b := by
  have x : (1:ℝ) ≤ i := by exact_mod_cast hi
  have e : (1 + -(1/(i:ℝ))) * i = (i:ℝ)-1 := by field_simp; ring
  have u : -1 ≤ -(1/(i:ℝ)) := neg_le_neg ((div_le_one (by positivity)).mpr x)
  have z := mul_le_mul_of_nonneg_right
    (rpow_one_add_le_one_add_mul_self u low.le high) (rpow_nonneg (Nat.cast_nonneg i) b)
  rw [← mul_rpow (by linarith) (by positivity),e, ← Nat.cast_pred hi] at z
  simp only [div_eq_mul_inv] at z ⊢
  linarith

theorem prefix_bound {b : ℝ} (low : 0 < b) (high : b ≤ 1) (n : ℕ) :
    (∑ i ∈ Ico 1 (n+1), (i:ℝ)^b/i) ≤ (n:ℝ)^b / b := by
  rw [le_div_iff₀ low, mul_comm, mul_sum]
  have p := sum_le_sum (s := Ico 1 (n+1)) (fun i hi => before low high (mem_Ico.mp hi).1)
  refine p.trans ?_
  rw [← sum_Ico_add' (fun i : ℕ => (i:ℝ)^b - ((i-1:ℕ):ℝ)^b) 0 n 1]
  simp only [Nat.add_sub_cancel]
  rw [sum_Ico_sub (fun i : ℕ => (i:ℝ)^b) (Nat.zero_le n)]
  exact sub_le_self _ (by positivity)

theorem ahead {b : ℝ} (high : 1 ≤ b) {i : ℕ} (hi : 0 < i) :
    b*((i:ℝ)^b/i) ≤ ((i+1:ℕ):ℝ)^b - (i:ℝ)^b := by
  have e : (1 + 1/(i:ℝ)) * i = (i:ℝ)+1 := by field_simp
  have u : -1 ≤ 1/(i:ℝ) := le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  have z := mul_le_mul_of_nonneg_right (one_add_mul_self_le_rpow_one_add u high)
    (rpow_nonneg (Nat.cast_nonneg i) b)
  rw [← mul_rpow (by positivity) (by positivity),e] at z
  rw [Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv] at z ⊢
  linarith

theorem scalar_bound {b : ℝ} (low : 0 < b) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Ico 1 n, (i:ℝ)^b/i) ≤ (n:ℝ)^b / b := by
  rcases le_total b 1 with h | h
  · have p := prefix_bound low h n
    rw [sum_Ico_succ_top hn] at p
    exact (le_add_of_nonneg_right (by positivity)).trans p
  rw [le_div_iff₀ low,mul_comm,mul_sum]
  refine (sum_le_sum fun i hi => ahead h (mem_Ico.mp hi).1).trans ?_
  rw [sum_Ico_sub (fun i : ℕ => (i:ℝ)^b) hn]
  exact sub_le_self _ (by positivity)

/-- Valid for every positive real exponent. -/
theorem share_mass {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    mass n (fun i => share b i n) ≤ 1/b := by
  unfold share mass
  simp_rw [div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) b, div_right_comm _ ((n:ℝ)^b)]
  simp_rw [div_eq_mul_inv _ ((n:ℝ)^b)]
  rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
  exact scalar_bound hb hn

theorem share_power {b : ℝ} {p : ℕ} (h : 1 < b*p) {n : ℕ} (hn : 0 < n) :
    mass n (fun i => share b i n ^ p) ≤ 1/(b*p) := by
  refine le_trans (le_of_eq ?_) (share_mass (zero_lt_one.trans h) hn)
  congr 1
  exact funext fun i => (rpow_mul_natCast (by positivity : 0 ≤ (i:ℝ)/n) b p).symm

end Variation
