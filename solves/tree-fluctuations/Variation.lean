import Variation.Amplify
import Variation.MomentLimit

/-!
# The best match does not concentrate around any constant

The sample space consists of two independent random recursive trees
with exactly n vertices. A history has one choice of parent among all
existing vertices at each birth. The statistic R requires equal roots,
while Graph.size maximizes over connected sets in two copies with
arbitrary labels. We also treat an opposite-path certificate X.

For every positive L, the probability that R exceeds L times the
mean of Graph.size stays bounded away from zero along some unbounded sequence
of sizes. In fact, the probability bound holds throughout a collection
of geometric intervals with lower density as close to one as desired.
This rules out convergence in probability to **any**
constant for both statistics divided by their respective means.
The experiment at each size is finite. No cross-size coupling, choice
of normalization other than the exact means, or model hypothesis is
needed in the final statements. Growth.lean gives the exact growth
index in probability. MomentLimit.lean proves the mixed log moment
formula for all real p and q, including negative orders.
-/

noncomputable section
namespace Variation
open Filter
open scoped Topology

/-- The same positive lower bound holds for every size in each selected
interval [H B^i, H B^(i+1)). For all sufficiently large j, at least
(1−ε)j of the first j intervals work. -/
theorem typical_blocks {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∃ (H B : ℕ) (δ : ℝ), 0 < H ∧ 2 ≤ B ∧ 0 < δ ∧
      Covers ε (OnBlock H B (fun n =>
        δ ≤ chance n (fun t u => L * pair n n Graph.size < R t u))) := by
  obtain ⟨H,B,δ,p,q,d,w⟩ := large_blocks hl he
  refine ⟨H,B,δ,p,q,d,w.mono fun _ u n x y => (u n x y).trans ?_⟩
  exact chance_mono n fun _ _ v =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pair.mono fun _ _ _ _ =>
      Graph.higher _ _) hl.le) v

/-- The probability is over ordered pairs, and both trees have order n.
The lower probability may depend on L. -/
theorem joint_upper_tail {L : ℝ} (hl : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop,
      δ ≤ chance n (fun t u => L * pair n n Graph.size < R t u) := by
  obtain ⟨δ,h,f⟩ := large_match hl
  refine ⟨δ,h,frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n,hn,w⟩ := frequently_atTop.mp f N
  exact ⟨n,hn,w.trans (chance_mono n fun _ _ e =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pair.mono fun _ _ _ _ => Graph.higher _ _) hl.le) e)⟩

/-- Relative convergence in probability on the finite spaces.
Tree order zero has no histories and is irrelevant to the limit. -/
def Concentrates (S : Tree → Tree → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => chance n (fun t u => ε < |S t u / pair n n S - c|)) atTop (𝓝 0)

/-- The same upper-tail event works throughout the interval of scores. -/
theorem not_constant {S : Tree → Tree → ℝ}
    (lo : ∀ t u, R t u ≤ S t u) (hi : ∀ t u, S t u ≤ U t u) (c : ℝ) :
    ¬ Concentrates S c := by
  intro h
  let L := |c|+1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨δ,pd,f⟩ := large_match hl
  have conv := h 1 zero_lt_one
  obtain ⟨N,v⟩ := eventually_atTop.mp (conv.eventually (gt_mem_nhds pd))
  obtain ⟨n,hn,w⟩ := frequently_atTop.mp f (N+1)
  have pn : 0 < n := by omega
  have p : 0 < pair n n S := (zero_lt_one.trans_le (r_one pn pn)).trans_le
    (pair.mono fun _ _ _ _ => lo _ _)
  have high : pair n n S ≤ pair n n U := pair.mono fun _ _ _ _ => hi _ _
  refine (not_lt_of_ge (w.trans (chance_mono n ?_))) (v n (by omega))
  intro t u e
  have b : L < S t u / pair n n S :=
    (lt_div_iff₀ p).mpr (((mul_le_mul_of_nonneg_left high hl.le).trans_lt e).trans_le (lo t u))
  exact lt_of_lt_of_le (by unfold L at b; linarith [le_abs_self c]) (le_abs_self _)

/-- Root-preserving case. -/
theorem rooted_fluctuations (c : ℝ) : ¬ Concentrates R c :=
  not_constant (fun _ _ => le_rfl) R_le_U c

/-- The opposite-path formulation. -/
theorem path_fluctuations (c : ℝ) : ¬ Concentrates X c :=
  not_constant rooted_le_free free_le_upper c

/-- The unrestricted case in the limit-theorem question of Bäumler et al. -/
theorem unrestricted_fluctuations (c : ℝ) : ¬ Concentrates Graph.size c :=
  not_constant Graph.lower Graph.higher c

/-- Two unconditional conclusions about the same indexed free experiment.
The first bounds moments at the critical power. The second identifies
the growth exponent of each moment. -/
theorem free_moments {p : ℝ} (hp : 0 < p) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      realMoment Graph.size p n ≤ C*(n:ℝ)^(γ*p)) ∧
    Tendsto (fun n : ℕ => Real.log (realMoment Graph.size p n) / Real.log n)
      atTop (𝓝 (γ*p)) :=
  ⟨moment_bound (fun t u => (R_nonneg _ _).trans (Graph.lower t u)) Graph.higher hp,
    log_moment Graph.lower Graph.higher hp⟩

theorem rooted_moments {p : ℝ} (hp : 0 < p) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      realMoment R p n ≤ C*(n:ℝ)^(γ*p)) ∧
    Tendsto (fun n : ℕ => Real.log (realMoment R p n) / Real.log n)
      atTop (𝓝 (γ*p)) :=
  ⟨moment_bound R_nonneg R_le_U hp,log_moment (fun _ _ => le_rfl) R_le_U hp⟩

end Variation
