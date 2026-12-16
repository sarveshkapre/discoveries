import WeightedWords

/-! Pass from single-block bounds to a strict inequality on length. -/
namespace BinaryMode
open Finset
def q : ℚ := 997/1000
def M : ℚ := 144622076864813179632000
def E : ℚ := 6737486747371831296
def d : ℚ := 49997/50000

lemma constants : M * q^44 + E < M * q^44 / d ∧ q ≤ d^50 := by
  constructor
  · norm_num [M, q, E, d]
  · norm_num [q, d]

theorem length_bound (n l : Nat) (hn : 0 < n)
    (h : M ^ n * q ^ l ≤ (M * q^44 + E) ^ n) : 2199 * n < 50 * l := by
  have hq : 0 < q := by norm_num [q]
  have hp : 0 < M := by norm_num [M]
  have hd : 0 < d := by norm_num [d]
  have u : M^n * q^l < (M * q^44 / d)^n :=
    lt_of_le_of_lt h (pow_lt_pow_left₀ constants.1 (by unfold E; positivity) hn.ne')
  rw [div_pow, mul_pow, lt_div_iff₀ (by positivity), mul_assoc] at u
  have v := lt_of_mul_lt_mul_left u (by positivity)
  have p := pow_lt_pow_left₀ v (by positivity) (by decide : (50:Nat) ≠ 0)
  rw [mul_pow, ← pow_mul q l 50, ← pow_mul d n 50,
    Nat.mul_comm n 50, pow_mul d 50 n, ← pow_mul q 44 n, ← pow_mul q (44*n) 50] at p
  have w : q ^ (l * 50 + n) < q ^ (44 * n * 50) := by
    rw [pow_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq.le constants.2 n) (by positivity)) p
  by_contra! a
  exact not_lt_of_ge (pow_le_pow_of_le_one hq.le (by norm_num [q])
    (by omega : l * 50 + n ≤ 44 * n * 50)) w

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  (out : ι → Word) (mark : ι → β) (w : ι → ℚ)

theorem binary_gap
    (same : ∀ i j, mark i = mark j →
      out i = out j ∨ (Marked (out i) ∧ Marked (out j)))
    (hw : ∀ i, 0 ≤ w i)
    (cap : β → ℚ) (hc : ∀ b, 0 ≤ cap b)
    (bound : ∀ b x, (∑ i, portion out mark
      (fun i => w i * q ^ (out i).length) b x i) ≤ cap b)
    (total : ∑ b, cap b ≤ M*q^44 + E)
    (n : Nat) (hn : 0 < n) (v : Word)
    (h : M ^ n ≤ joint out w n v) : 2199 * n < 50 * v.length := by
  have hq : 0 < q := by norm_num [q]
  apply length_bound n _ hn
  calc
    _ ≤ joint out w n v * q ^ v.length :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := (tilt out w q n v).symm
    _ ≤ (∑ b, cap b) ^ n := transfer out mark same _
      (fun i => mul_nonneg (hw i) (by positivity)) cap hc bound n v
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hc b) total n

#print axioms BinaryMode.constants
#print axioms BinaryMode.length_bound
#print axioms BinaryMode.binary_gap
end BinaryMode
