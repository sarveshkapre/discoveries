import Growth.Colours
import Mathlib.Tactic.FieldSimp

/-!
# One large weight or two different colours

If one tuple contributes a fraction `p/(p+1)`, its pth power suffices
at cost at most `exp 1`. Otherwise the off-diagonal products retain
at least a fraction `1/(p+1)` of the squared total. In the second case
we can use the two restricted optima, even though their product may
depend on the full instance.
-/

noncomputable section
open Finset Function Real
namespace PA.Colour

variable {I : Type*} [Fintype I] {w : I → ℝ}

/-- Colour products at order `q` control the total at order `2q`. -/
def cost (k q : ℕ) : ℝ := (((2*q : ℕ) + (1 : ℝ)) * 3^(2*k)) ^ q

theorem cost_pos (k q : ℕ) : 0 < cost k q := by unfold cost; positivity

private theorem large_weight {p : ℕ} (hp : 0 < p) (hw : ∀ i, 0 ≤ w i)
    {i : I} (hi : (∑ j, w j) ≤ (1 / (p : ℝ) + 1) * w i) :
    (∑ j, w j)^p ≤ exp 1 * ∑ j, w j ^ p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have one : ((1 / (p : ℝ)) + 1)^p ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) p).trans ?_
    rw [← exp_nat_mul, mul_one_div, div_self hp'.ne']
  have total := pow_le_pow_left₀ (sum_nonneg fun j _ => hw j) hi p
  rw [mul_pow] at total
  exact total.trans (mul_le_mul one (single_le_sum
    (f := fun j => w j ^ p) (fun j _ => pow_nonneg (hw j) p) (mem_univ i))
    (pow_nonneg (hw i) p) (exp_pos _).le)

private theorem off_diagonal {p : ℕ} (hp : 0 < p) (hw : ∀ i, 0 ≤ w i)
    (light : ∀ i, (1 / (p : ℝ) + 1) * w i ≤ ∑ j, w j) :
    (∑ j, w j)^2 ≤ (p+1 : ℝ) * ((∑ j, w j)^2 - ∑ i, w i^2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h : (p+1 : ℝ) * ∑ i, w i^2 ≤ (p : ℝ) * (∑ i, w i)^2 := by
    rw [mul_sum, sq, ← mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi := light i
    field_simp at hi
    nlinarith only [mul_le_mul_of_nonneg_right hi (hw i)]
  linarith only [h]

variable {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
  {u : I → Finset A}

/-- At a fixed instance, `Y` is any upper bound on the product of
the retained red and blue scores, for example the product of optima. -/
theorem split {q : ℕ} (hq : 0 < q) (size : ∀ i, (u i).card = k)
    (disj : Pairwise (Disjoint on u)) (hw : ∀ i, 0 ≤ w i)
    {Y : (A → Fin 3) → ℝ} (keep : ∀ σ, score u w 0 σ * score u w 1 σ ≤ Y σ) :
    (∑ i, w i) ^ (2*q) ≤ exp 1 * (∑ i, w i ^ (2*q)) +
      cost k q * avg (fun σ => Y σ ^ q) := by
  have pos : ∀ σ, 0 ≤ Y σ := fun σ =>
    (mul_nonneg (score_nonneg u hw 0 σ) (score_nonneg u hw 1 σ)).trans (keep σ)
  have hp : 0 < 2*q := by omega
  by_cases big : ∃ i, (∑ j, w j) ≤ (1 / ((2*q : ℕ) : ℝ) + 1) * w i
  · obtain ⟨i, hi⟩ := big
    apply le_add_of_le_of_nonneg (large_weight hp hw hi)
    exact mul_nonneg (cost_pos _ _).le (sum_nonneg fun σ _ =>
      mul_nonneg (by positivity) (pow_nonneg (pos σ) _))
  have small := off_diagonal hp hw (fun i => le_of_not_ge (fun hi => big ⟨i, hi⟩))
  have pair := (score_product size disj hw).trans (show _ ≤ avg Y from
    sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (keep σ) (by positivity)))
  have undo : (∑ i, w i)^2 - ∑ i, w i^2 ≤ (3 : ℝ)^(2*k) * avg Y := by
    rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)] at pair
    exact pair
  have lower := small.trans (mul_le_mul_of_nonneg_left undo (by positivity))
  rw [← mul_assoc] at lower
  have raise := pow_le_pow_left₀ (sq_nonneg _) lower q
  rw [← pow_mul, mul_pow] at raise
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => pow_nonneg (hw i) _)
  · exact raise.trans (mul_le_mul_of_nonneg_left (jensen q pos) (cost_pos _ _).le)

end PA.Colour
