import Variation.Index
import Variation.WalkBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Future records of the rooted mean

After dividing by a power strictly between the upper exponent and
one, the mean tends to zero. Every tail therefore has a maximum.
At these record sizes, the rooted mean controls high moments of
the free match over a whole square of sizes.
-/

noncomputable section
namespace Variation
open Real Finset Filter
open scoped Topology

def ratio (a : ℝ) (s : ℕ) := r s s / (s:ℝ)^a

def Record (a : ℝ) (s : ℕ) := 0 < s ∧ Ceiling s a (ratio a s)

theorem ratio_pos (a : ℝ) {s : ℕ} (p : 0 < s) : 0 < ratio a s :=
  div_pos (zero_lt_one.trans_le (r_one p p)) (by positivity)

theorem ratio_limit {a : ℝ} (e : γ < a) : Tendsto (ratio a) atTop (𝓝 0) := by
  let C : ℝ := 4*2^γ
  have t : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(a-γ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr e) |>.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun _ hn => (ratio_pos a hn).le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ratio, neg_sub, rpow_sub (by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sharp_mean hn) (by positivity)

/-- A record exists beyond each prescribed starting point. -/
theorem next_peak {a : ℝ} (ha : γ < a) (s : ℕ) (hs : 0 < s) :
    ∃ t ≥ s, ∀ i ≥ s, ratio a i ≤ ratio a t := by
  have lim := ratio_limit ha
  obtain ⟨N,w⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (ratio_pos a hs)))
  have e : s < N := lt_of_not_ge fun p => lt_irrefl _ (w s p)
  obtain ⟨t,ht,h⟩ := exists_max_image (Ico s N) (ratio a) ⟨s,mem_Ico.mpr ⟨le_rfl,e⟩⟩
  have z := (mem_Ico.mp ht).1
  refine ⟨t,z,fun m hm => ?_⟩
  by_cases q : m < N
  · exact h m (mem_Ico.mpr ⟨hm,q⟩)
  exact (w _ (le_of_not_gt q)).le.trans (h s (mem_Ico.mpr ⟨le_rfl,e⟩))

variable {a : ℝ}

def Gain.box (g : Gain a) {s N : ℕ} (h : Record a s) (u : s ≤ N) (v : 2*g.K ≤ N) :
    Box where
  N := N
  npos := h.1.trans_le u
  b := g.b
  bpos := g.b_pos
  D := g.factor * (ratio a s * (N:ℝ)^a)
  dpos := mul_pos (zero_lt_one.trans g.factor_gt)
    (mul_pos (ratio_pos a h.1) (by have := h.1.trans_le u; positivity))
  bound := fun hi hj e f => g.rectangle h.2 u v hi hj e f

def Good (a C : ℝ) (p s : ℕ) := 0 < s ∧ ∀ k : ℕ, 0 < k →
    ∀ n : ℕ, 0 < n → n ≤ k*s → moment U p n n ≤ (C*(k:ℝ)^a*r s s)^p

theorem record_good (g : Gain a) {q : ℕ} (hp : 8 ≤ g.b*((q+1:ℕ):ℝ))
    {s : ℕ} (h : Record a s) (v : 2*g.K ≤ s) :
    Good a ((1+budget g.b q)*g.factor) (q+1) s := by
  refine ⟨h.1,fun k hk n hn le => ?_⟩
  have u := Nat.le_mul_of_pos_left s hk
  let B := g.box h u (v.trans u)
  have j := upper_control B (q := q) hp hn hn le le
  have l : B.W n n ≤ B.D := (B.mono le le).trans_eq B.diag
  have v' := j.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (B.nonneg _ _) l _) (budget_pos _ _).le)
  have w : B.D = g.factor*((k:ℝ)^a*r s s) := by
    change g.factor * (ratio a s * ((k*s:ℕ):ℝ)^a) = _
    have p := h.1
    rw [ratio,Nat.cast_mul,mul_rpow (by positivity) (by positivity)]
    field_simp
  rw [mul_assoc, mul_assoc,← w,mul_pow]
  have z := budget_pos g.b q
  have e : budget g.b q ≤ (1+budget g.b q)^(q+1) := by
    refine le_trans (le_add_of_nonneg_left zero_le_one) ?_
    exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  exact v'.trans (mul_le_mul_of_nonneg_right e (pow_nonneg B.dpos.le _))

theorem good_records {a : ℝ} (l : γ < a) (u : a < 1) :
    ∃ (C : ℝ) (p N : ℕ), 0 < C ∧ 2 ≤ p ∧ 2 ≤ N ∧
      ∀ s ≥ N, Record a s → Good a C p s := by
  obtain ⟨g⟩ := gain_exists (γ_pos.trans l) u
  obtain ⟨q,hq⟩ := exists_nat_gt (8/g.b+1)
  have t := g.b_pos
  have e : (1:ℝ) < q := lt_trans (lt_add_of_pos_left _ (by positivity)) hq
  have qpos : 1 < q := by exact_mod_cast e
  have p : 8 ≤ g.b*((q+1:ℕ):ℝ) := by
    rw [mul_comm,← div_le_iff₀ t,Nat.cast_succ]
    linarith
  have z := budget_pos g.b q
  have w := g.factor_gt
  exact ⟨(1+budget g.b q)*g.factor,q+1,2*g.K+2,by nlinarith,by omega,by omega,
    fun s hs h => record_good g p h (by omega)⟩

end Variation
