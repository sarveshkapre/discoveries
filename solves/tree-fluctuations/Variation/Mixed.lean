import Variation.Rapid

/-!
# Real powers of the two scores on the same pair of trees

The signs of p and q are unrestricted. The exponents γ−δ and γ+δ
give a lower and upper estimate in either order, according to the
sign. We can bound the product outside this window because the
two scores lie between 1 and the number of vertices.
-/

noncomputable section
namespace Variation
open Real Filter
open scoped Classical

def mixed (p q : ℝ) (n : ℕ) :=
  pair n n fun t u => R t u ^ p * Graph.size t u ^ q

variable {p q : ℝ}

private theorem signed {x N a δ : ℝ} (p : ℝ) (hn : 0 < N)
    (l : N^(a-δ) ≤ x) (r : x ≤ N^(a+δ)) :
    N^(a*p-δ*|p|) ≤ x^p ∧ x^p ≤ N^(a*p+δ*|p|) := by
  rcases le_total 0 p with e | e
  · rw [abs_of_nonneg e,← sub_mul,← add_mul,rpow_mul hn.le,rpow_mul hn.le]
    exact ⟨rpow_le_rpow (by positivity) l e, rpow_le_rpow ((by positivity : 0 < N^(a-δ)).le.trans l) r e⟩
  rw [abs_of_nonpos e,mul_neg,sub_neg_eq_add,← add_mul,← sub_eq_add_neg,← sub_mul,
    rpow_mul hn.le,rpow_mul hn.le]
  exact ⟨rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) l) r e,
    rpow_le_rpow_of_nonpos (by positivity) l e⟩

private theorem combined {n : ℕ} {t u : Tree} {a δ : ℝ}
    (hn : 0 < n) (l : (n:ℝ)^(a-δ) ≤ R t u) (r : Graph.size t u ≤ (n:ℝ)^(a+δ))
    (p q : ℝ) :
    (n:ℝ)^(a*(p+q)-δ*(|p|+|q|)) ≤ R t u ^ p * Graph.size t u ^ q ∧
    R t u ^ p * Graph.size t u ^ q ≤ (n:ℝ)^(a*(p+q)+δ*(|p|+|q|)) := by
  have x : 0 < (n:ℝ) := by positivity
  have ot := Graph.lower t u
  obtain ⟨v,w⟩ := signed p x l (ot.trans r)
  obtain ⟨d,e⟩ := signed q x (l.trans ot) r
  have a₁ := R_nonneg t u
  have a₂ := a₁.trans ot
  have a₃ := mul_le_mul v d (by positivity) (by positivity)
  have a₄ := mul_le_mul w e (by positivity) (by positivity)
  rw [← rpow_add x] at a₃ a₄
  rw [show a*(p+q)-δ*(|p|+|q|) = a*p-δ*|p|+(a*q-δ*|q|) by ring,
      show a*(p+q)+δ*(|p|+|q|) = a*p+δ*|p|+(a*q+δ*|q|) by ring]
  exact ⟨a₃,a₄⟩

theorem mixed_lower (p q δ : ℝ) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^(γ*(p+q)-δ*(|p|+|q|)) * chance n (window (γ-δ) (γ+δ) n) ≤
      mixed p q n := by
  rw [chance,mixed,← pair.mul]
  refine pair.mono fun t u _ _ => ?_
  split
  · next h =>
    rw [mul_one]
    exact (combined hn h.1.le h.2.le _ _).1
  rw [mul_zero]
  have a := R_nonneg t u
  have b := a.trans (Graph.lower t u)
  positivity

private theorem crude {n : ℕ} (hn : 0 < n) (p q : ℝ)
    {t u : Tree} (ht : t.order = n) :
    R t u ^ p * Graph.size t u ^ q ≤ (n:ℝ)^(|p|+|q|) := by
  have l : (n:ℝ)^((1:ℝ)/2-1/2) ≤ R t u := by
    rw [sub_self,rpow_zero]
    exact R_one _ _
  have h : Graph.size t u ≤ (n:ℝ)^((1:ℝ)/2+1/2) := by
    rw [show (1:ℝ)/2+1/2=1 by norm_num,rpow_one,← ht]
    exact Nat.cast_le.mpr (Graph.found _ _).order
  refine (combined hn l h p q).2.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) ?_)
  linarith only [le_abs_self p,le_abs_self q]

theorem mixed_upper (p q δ : ℝ) {n : ℕ} (hn : 0 < n) :
    mixed p q n ≤ (n:ℝ)^(γ*(p+q)+δ*(|p|+|q|)) +
      (n:ℝ)^(|p|+|q|)*(1-chance n (window (γ-δ) (γ+δ) n)) := by
  let x := (n:ℝ)^(γ*(p+q)+δ*(|p|+|q|))
  let y := (n:ℝ)^(|p|+|q|)
  let w := window (γ-δ) (γ+δ) n
  have q₁ : mixed p q n ≤ pair n n (fun t u => x+y*(1-if w t u then 1 else 0)) := by
    refine pair.mono fun t u ht _ => ?_
    split
    · next h =>
      rw [sub_self,mul_zero,add_zero]
      exact (combined hn h.1.le h.2.le _ _).2
    rw [sub_zero,mul_one]
    exact (crude hn p q ht).trans (le_add_of_nonneg_left (by unfold x; positivity))
  rw [pair.add,pair.mul,pair.sub,pair.const hn hn,pair.const hn hn] at q₁
  exact q₁

end Variation
