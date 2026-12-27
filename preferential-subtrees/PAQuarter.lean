module

public import PAMoment

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
def q (x : ℝ) := √(√x)
def H (x : ℝ) := q x ^ 3
lemma qn (x : ℝ) : 0 ≤ q x := sqrt_nonneg _
lemma qm {x y : ℝ} (e : x ≤ y) : q x ≤ q y := sqrt_le_sqrt (sqrt_le_sqrt e)
lemma Hm {x y : ℝ} (e : x ≤ y) : H x ≤ H y :=
  pow_le_pow_left₀ (qn _) (qm e) _
lemma q2 (x : ℝ) : q x ^ 2 = √x := sq_sqrt (sqrt_nonneg _)
lemma q4 {x : ℝ} (h : 0 ≤ x) : q x ^ 4 = x := by
  rw [show 4=2*2 by rfl, pow_mul,q2,sq_sqrt h]

lemma quarter_step (i : ℕ) :
    d i * H ((i:ℝ)+1) ≤ 2 * (q ((i:ℝ)+1)-q i) := by
  let a := q ((i:ℝ)+1)
  let c := q i
  have ac : c ≤ a := qm (by linarith)
  have ap : 0 < a := by unfold a q; positivity
  have cn : 0 ≤ c := qn _
  have h₁ : b i * a^2 ≤ 1 := by unfold a; rw [q2]; exact (b_sqrt i).1
  have h₂ : a^4 = (i:ℝ)+1 := q4 (by positivity)
  have h₃ : c^4 = (i:ℝ) := q4 (by positivity)
  have h₄ : 1 ≤ 4 * a^3 * (a-c) := by
    have x : a^3 + a^2*c + a*c^2 + c^3 ≤ 4*a^3 := by
      have ha : a^2*c ≤ a^2*a := by gcongr
      have hb : a*c^2 ≤ a*a^2 := by gcongr
      have hc : c^3 ≤ a^3 := by gcongr
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right x (sub_nonneg.mpr ac),h₂,h₃]
  rw [d_eq,H,div_mul_eq_mul_div]
  change b i * a^3 / (2*((i:ℝ)+1)) ≤ 2*(a-c)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← h₂]
  nlinarith only [mul_le_mul_of_nonneg_right (h₁.trans h₄) ap.le]

lemma quarter_sum (n : ℕ) :
    ∑ i ∈ range n, d i * H ((i:ℝ)+1) ≤ 2 * q ((n:ℝ)+1) := by
  suffices (∑ i ∈ range n, d i * H ((i:ℝ)+1)) ≤ 2*q n from
    this.trans (mul_le_mul_of_nonneg_left (qm (by linarith)) (by norm_num))
  induction n with
  | zero => simp [q]
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith [quarter_step n]

theorem quarter_kids (n : ℕ) :
    E n (K (fun t => H (w t))) ≤ 4 * H ((n:ℝ)+1) := by
  apply le_of_mul_le_mul_left _ (bp n)
  rw [child_law]
  have e (i : ℕ) : E i (fun t => H (w t)) = H ((i:ℝ)+1) :=
    Evalue fun t ht => by rw [w_of ht]
  simp_rw [e]
  apply le_trans (quarter_sum n)
  have hs := (b_sqrt n).2
  rw [← q2] at hs
  unfold H
  nlinarith only [mul_le_mul_of_nonneg_right hs (qn ((n:ℝ)+1))]
end PA
