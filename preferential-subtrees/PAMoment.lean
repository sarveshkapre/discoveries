module

public import PAChild

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Two elementary Wallis bounds. -/
lemma b_square (n : ℕ) : ((n:ℝ)+1)*b n^2 ≤ 1 ∧ 1 ≤ (4*n+1)*b n^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [b_next]
    push_cast
    constructor
    · field_simp
      have a := mul_le_mul_of_nonneg_left ih.1 (show (0:ℝ) ≤ 4*((n:ℝ)+1)^2 by positivity)
      nlinarith only [a, show (0:ℝ) ≤ (3*n+2)*b n^2 by positivity]
    · field_simp
      have a := mul_le_mul_of_nonneg_left ih.2 (show (0:ℝ) ≤ 4*((n:ℝ)+1)^2 by positivity)
      nlinarith only [a,sq_nonneg (b n)]

lemma b_sqrt (n : ℕ) :
    b n * √((n:ℝ)+1) ≤ 1 ∧ 1 ≤ 2 * b n * √((n:ℝ)+1) := by
  have hp := bp n
  have hs : 0 ≤ √((n:ℝ)+1) := by positivity
  have e := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  constructor
  · have a : (b n * √((n:ℝ)+1))^2 ≤ 1 := by
      rw [mul_pow,e,mul_comm]; exact (b_square n).1
    nlinarith
  · have a : 1 ≤ (2 * b n * √((n:ℝ)+1))^2 := by
      rw [mul_pow,e]
      nlinarith only [(b_square n).2, sq_nonneg (b n)]
    nlinarith [show 0 ≤ 2 * b n * √((n:ℝ)+1) by positivity]

lemma b_anti : Antitone b :=
  antitone_nat_of_succ_le (fun n => (sub_pos.mp (show 0 < b n - b (n+1) from dp n)).le)

lemma b_sum (n : ℕ) : ∑ i ∈ range n, b i = 2 * n * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,b_next]
    push_cast
    field_simp

lemma b_sum_le (n : ℕ) : ∑ i ∈ range n, b i ≤ 2 * √(n:ℝ) := by
  rw [b_sum]
  have a : b n * √(n:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : (n:ℝ) ≤ n+1))
      (bp n).le).trans (b_sqrt n).1
  have h := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg (n:ℝ))
  rw [← mul_assoc,mul_comm _ (b n),mul_assoc,Real.mul_self_sqrt (by positivity),mul_one] at h
  linarith

lemma sq_child_sum (n : ℕ) :
    ∑ i ∈ range n, d i * ((i:ℝ)+1)^2 = b n * (((n:ℝ)+1)^2-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,d_eq,b_next]
    push_cast
    field_simp
    ring

theorem sq_kids (n : ℕ) :
    E n (K (fun t => w t ^ 2)) = (((n:ℝ)+1)^2-1)/3 := by
  have h (i : ℕ) : E i (fun t => w t ^ 2) = ((i:ℝ)+1)^2 :=
    Evalue (fun t ht => by rw [w_of ht])
  apply mul_left_cancel₀ (bp n).ne'
  rw [child_law]
  simp_rw [h]
  rw [sq_child_sum]
  ring
end PA
