import Column
namespace InitialPermutable.Swap
open Filter Topology Real
noncomputable section
variable {h : ℕ}

theorem weight_bounds (v : Vec h) (hv : ∀ p, 0 < v p) (k : ℕ) :
    W h k ≤ total k v ∧ total k v ≤ (∑ p, v p) * W h k := by
  have hw : W h k = ∑ _g : Diagram h k, (1:ℕ) := by
    simp [W,Nat.card_eq_fintype_card]
  rw [hw, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun g _ => hv (right g)
  · exact Finset.sum_le_sum fun g _ => by
      rw [mul_one]
      exact Finset.single_le_sum (f := v) (fun i _ => Nat.zero_le _) (Finset.mem_univ (right g))

theorem scaled_weights (v : Vec h) (L U : ℕ)
    (ht : ∀ p, L * v p ≤ T h 1 v p ∧ T h 1 v p ≤ U * v p) (k : ℕ) :
    L^k * total 0 v ≤ total k v ∧ total k v ≤ U^k * total 0 v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [total_step,pow_succ',pow_succ',mul_assoc,mul_assoc]
    constructor
    · refine (Nat.mul_le_mul_left _ ih.1).trans ?_
      unfold total
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ => (ht (right g)).1
    · refine le_trans ?_ (Nat.mul_le_mul_left _ ih.2)
      unfold total
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ => (ht (right g)).2

theorem pressure_cert {v : Vec h} {L U : ℕ} (hl : 0 < L) (hu : 0 < U)
    (hyp : ∀ p, 0 < v p ∧ L * v p ≤ T h 1 v p ∧ T h 1 v p ≤ U * v p) :
    log (L:ℝ) ≤ pressure h ∧ pressure h ≤ log (U:ℝ) := by
  let B := ∑ p, v p
  have hb := weight_bounds v (fun p => (hyp p).1)
  have hc := scaled_weights v L U (fun p => (hyp p).2)
  have hp : 0 < total 0 v := (Wpos h 0).trans_le (hb 0).1
  have hB : 0 < B := Nat.pos_of_mul_pos_right (hp.trans_le (hb 0).2)
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hl
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  have ht (x : ℝ) : Tendsto (fun k : ℕ => x / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · have ht' := (ht (log B)).add (mass_lim h)
    rw [zero_add] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have he : L^k ≤ B * W h k :=
      (Nat.le_mul_of_pos_right _ hp).trans ((hc k).1.trans (hb k).2)
    have hh := log_le_log (pow_pos hl' k) (show (L:ℝ)^k ≤ B * (W h k : ℝ) by exact_mod_cast he)
    rw [log_pow, log_mul (by positivity) (wpos _ _).ne',mul_comm] at hh
    change log (L:ℝ) ≤ log B / k + mass h k / k
    rw [← add_div, le_div_iff₀ (by positivity)]
    exact hh
  · have ht' := (tendsto_const_nhds (x := log U)).add (ht (log (total 0 v)))
    rw [add_zero] at ht'
    apply le_of_tendsto_of_tendsto (mass_lim h) ht'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have he := (hb k).1.trans (hc k).2
    have hh := log_le_log (wpos h k) (show (W h k : ℝ) ≤ (U:ℝ)^k * total 0 v by exact_mod_cast he)
    rw [log_mul (by positivity) (by positivity), log_pow] at hh
    change mass h k / k ≤ log U + log (total 0 v) / k
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm]
    exact hh

end
end InitialPermutable.Swap
