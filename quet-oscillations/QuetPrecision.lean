module

public import QuetWindow

@[expose] public section

/-!
# The transition constant and the finite formula

Here the expression defined via logarithms is identified with the
infinite product in the paper. The last theorem collects all three
truncation regimes for the same approximation error.
-/

namespace Quet.Cut
open Filter Topology Real
noncomputable section

lemma q_sum : HasSum q (1/2:ℝ) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_right ((1/2:ℝ)^2)
  unfold q
  simp_rw [pow_add]
  norm_num at h ⊢
  exact h

theorem product_limit :
    HasProd (fun k : ℕ => (1+q k)⁻¹) (exp ((∑' i, change i) - log 2/2)) := by
  have h : HasSum (fun k => -log (1+q k)) ((∑' i, change i) - log 2/2) := by
    have hg := change_summable.hasSum.sub (q_sum.mul_left (log 2))
    have he : (fun k => change k - log 2 * q k) = (fun k => -log (1+q k)) := by
      funext k
      unfold change
      ring
    rw [he,show log 2 * (1/2:ℝ) = log 2 / 2 by ring] at hg
    exact hg
  have hu : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, -log (1+q i)) atTop
      (𝓝 ((∑' i, change i) - log 2/2)) := h
  change Tendsto (fun s : Finset ℕ => ∏ k ∈ s, (1+q k)⁻¹) atTop _
  apply hu.rexp.congr'
  filter_upwards with s
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [Real.exp_neg,Real.exp_log (by have := q_pos k; positivity)]

theorem amplitude_product :
    amplitude = (2:ℝ)/3 * ∏' k : ℕ, (1+(1/2:ℝ)^(k+2))⁻¹ := by
  change amplitude = (2:ℝ)/3 * ∏' k : ℕ, (1+q k)⁻¹
  rw [product_limit.tprod_eq,exp_sub,exp_half,exp_log (by norm_num),amplitude,coeff]
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs]

lemma residual_table {b : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ → ℕ) :
    residual b n (budget n) = (estimate n k - b n)/n := by
  rw [residual,estimate,table_correct hb hn (entries_prefix hb n k)]
  ring

/-- The same correction throughout, keeping J, J−1 or J−2 powers. -/
theorem trichotomy {b : ℕ → ℕ} (hb : FollowsRule b) :
    Tendsto (fun n => residual b n (budget n)) atTop (𝓝 0) ∧
    (∀ z : ℝ, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun i => residual b (2^(l i)) (budget (2^(l i)) - 1)) atTop (𝓝 z)) ∧
    Tendsto (fun n => |residual b n (budget n - 2)|) atTop atTop := by
  refine ⟨?_,one_fewer hb,two_fewer hb⟩
  apply (finite_expansion hb (fun _ _ => 0)).congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (residual_table hb hn _).symm

end
end Quet.Cut
