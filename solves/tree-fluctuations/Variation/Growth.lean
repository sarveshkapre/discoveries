import Variation.Likely
import Variation.Graph

/-!
# Simultaneous growth and all positive moments

One event works for the optimum with the two roots matched and for
the optimum over connected induced subgraphs with the roots free.
The same interval of growth rates works for every statistic between
the two. The moment exponent uses the logarithm of the moment itself.
-/

noncomputable section
namespace Variation
open Filter Real
open scoped Topology Classical

theorem interval_likely {b d : ℝ} (hb : b < γ) (hd : γ < d) :
    Tendsto (fun n : ℕ => chance n (fun t u =>
      (n:ℝ)^b < R t u ∧ Graph.size t u < (n:ℝ)^d)) atTop (𝓝 1) := by
  obtain ⟨C,hc,w⟩ := moment_bound U_nonneg (fun _ _ => le_rfl) zero_lt_one
  simp only [realMoment,rpow_one,mul_one] at w
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,p,v⟩ := exists_between hx
    have z : 0 < C/(y-x) := div_pos hc (sub_pos.mpr p)
    filter_upwards [w,absorb hd z,(lower_likely hb).eventually (lt_mem_nhds v),
      eventually_gt_atTop 0] with n hn a c pn
    have bound : pair n n U / (n:ℝ)^d ≤ y-x := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr p)] at a
      rw [div_le_iff₀ (by positivity)]
      exact hn.trans (a.trans_eq (mul_comm _ _))
    let event := fun t u => (n:ℝ)^b < R t u ∧ Graph.size t u < (n:ℝ)^d
    have h : chance n (fun t u => (n:ℝ)^b < R t u) ≤
        chance n event + pair n n U / (n:ℝ)^d := by
      unfold chance
      rw [← pair.div,← pair.add]
      refine pair.mono fun t u _ _ => ?_
      have q := div_nonneg (U_nonneg t u) (by positivity : 0 ≤ (n:ℝ)^d)
      unfold event
      split_ifs with l k r
      · linarith
      · have big := (not_lt.mp (fun e => k ⟨l,e⟩)).trans (Graph.higher t u)
        exact (one_le_div (by positivity)).mpr big |>.trans (by simp)
      · exact (l r.1).elim
      · linarith
    change x < chance n event
    linarith only [h,bound,c]
  intro x hx
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine lt_of_le_of_lt (le_trans ?_ (pair.const hn hn 1).le) hx
  exact pair.mono fun _ _ _ _ => by split <;> norm_num

theorem moment_floor {f : Tree → Tree → ℝ} (lo : ∀ t u, R t u ≤ f t u)
    {q b : ℝ} (hq : 0 < q) (hb : b < γ*q) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ realMoment f q n := by
  obtain ⟨a,u,v⟩ := exists_between ((div_lt_iff₀ hq).mpr hb)
  filter_upwards [absorb ((div_lt_iff₀ hq).mp u) (by norm_num : (0:ℝ)<2),
    (lower_likely v).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    eventually_gt_atTop 0] with n bound high pos
  have z : 0 ≤ (n:ℝ)^(a*q) := by positivity
  refine le_trans (b := (n:ℝ)^(a*q) * chance n (fun t u => (n:ℝ)^a < R t u))
    (by linarith only [bound,mul_le_mul_of_nonneg_left high.le z]) ?_
  rw [rpow_mul (by positivity),chance,← pair.mul]
  refine pair.mono fun t u _ _ => ?_
  have p := (R_nonneg t u).trans (lo t u)
  split
  · next h => rw [mul_one]; exact rpow_le_rpow (by positivity) (h.le.trans (lo t u)) hq.le
  rw [mul_zero]
  positivity

/-- A genuine limit, including nonintegral orders below one. -/
theorem log_moment {f : Tree → Tree → ℝ} (lo : ∀ t u, R t u ≤ f t u)
    (hi : ∀ t u, f t u ≤ U t u) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => log (realMoment f p n) / log n) atTop (𝓝 (γ*p)) := by
  have pos {n : ℕ} (hn : 1 < n) : 1 < (n:ℝ) := by exact_mod_cast hn
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨v,p,q⟩ := exists_between hx
    filter_upwards [moment_floor lo hp q,eventually_gt_atTop 1] with n a hn
    have u := log_pos (pos hn)
    rw [lt_div_iff₀ u]
    have b := log_le_log (by positivity) a
    rw [log_rpow (by positivity)] at b
    exact (mul_lt_mul_of_pos_right p u).trans_le b
  intro x hx
  obtain ⟨v,q,w⟩ := exists_between hx
  obtain ⟨C,hc,b⟩ := moment_bound (fun t u => (R_nonneg t u).trans (lo t u)) hi hp
  filter_upwards [b,absorb q hc,moment_floor lo hp (mul_pos γ_pos hp),
    eventually_gt_atTop 1] with n l a p hn
  have u := log_pos (pos hn)
  rw [div_lt_iff₀ u]
  have c := log_le_log (lt_of_lt_of_le (by positivity) p) (l.trans a)
  rw [log_rpow (by positivity)] at c
  exact c.trans_lt (mul_lt_mul_of_pos_right w u)

end Variation
