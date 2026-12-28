import Model
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Each disjoint pair of free coordinates contracts the centered energy.
This also proves eventual reachability without a representation theorem. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] {F : G → G}

lemma av_trans (g : G → ℝ) (a : G) : av (fun x => g (x+a)) = av g :=
  av_equiv (Equiv.addRight a) g

/-- Distribution after one hidden pair has been averaged out. -/
def blur (F : G → G) (f : G → ℝ) (u : G) := av fun x => f (u + (F x + F x))

lemma table_one (h : Planar F) (f : G → ℝ) (x u : G) :
    table F f 1 (x+x) u = blur F f (u + (F x + F x)) := by
  rw [table_step, ← av_equiv (Equiv.addLeft x)]
  refine av_congr fun t => ?_
  rw [table_zero]
  simp only [Equiv.coe_addLeft]
  rw [show x + x - (x+t) = x-t by abel, add_assoc, h.pair, ← add_assoc u]

lemma table_pair (h : Planar F) (f : G → ℝ) (n : ℕ) (s u : G) :
    table F f (n+2) s u =
      av fun x => table F (blur F f) n (s-(x+x)) (u+(F x+F x)) := by
  rw [table_step]
  simp_rw [table_step F f n]
  have inner (a : G) :
      (av fun b => table F f n (s-a-b) (u+F a+F b)) =
      av fun x => table F f n (s-(x+x)) (u+F a+F ((x+x)-a)) := by
    let e := (Equiv.ofBijective _ h.double).trans (Equiv.subRight a)
    exact (av_equiv e (fun b => table F f n (s-a-b) (u+F a+F b))).symm.trans (by
      refine av_congr fun x => ?_
      change table F f n (s-a-(x+x-a)) _ = _
      rw [show s-a-(x+x-a) = s-(x+x) by abel]
      rfl)
  simp_rw [inner]
  rw [av_comm]
  refine av_congr fun x => ?_
  rw [← av_equiv (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, show ∀ t, x+x-(x+t) = x-t from fun t => by abel]
  unfold table
  rw [av_comm]
  refine av_congr fun z => av_congr fun t => ?_
  rw [add_assoc u, h.pair]
  congr 1
  abel

lemma blur_energy (h : Planar F) {g : G → ℝ} (hg : ∑ i, g i = 0) :
    ∑ u, blur F g u = 0 ∧
    ∑ u, (blur F g u)^2 = (∑ u, g u^2) / (Fintype.card G : ℝ) := by
  let H := fun x => F x + F x
  have hp (a : G) (ha : a ≠ 0) : Function.Bijective (fun t => H (t+a) - H t) := by
    convert h.double.comp (h.diff a ha) using 1
    ext t
    simp only [H, Function.comp_apply]
    abel
  have hq : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  constructor
  · have hb : av (blur F g) = 0 := by
      unfold blur
      rw [av_comm]
      simp_rw [av_trans, av, hg]
      simp
    exact (sum_av _).trans (by rw [hb, mul_zero])
  · change ∑ u, ((∑ x, g (u + H x)) / (Fintype.card G : ℝ))^2 = _
    simp only [div_eq_mul_inv, mul_pow, ← sum_mul]
    rw [planar_square_sum H hp g hg]
    field_simp

private lemma av_sq_bound {U : Type*} [Fintype U] [Nonempty U] {g : U → ℝ} {b : ℝ}
    (hg : ∀ i, (g i)^2 ≤ b) : (av g)^2 ≤ b := by
  have h : av (fun i => 2 * av g * g i - (av g)^2) ≤ av (fun _ : U => b) :=
    av_mono fun i => by nlinarith [hg i, sq_nonneg (g i - av g)]
  rw [av_sub, av_mul, av_const, av_const] at h
  nlinarith only [h]

/-- A quantitative mixing bound, uniform in both the total and the offset. -/
theorem table_energy (h : Planar F) (n : ℕ) {g : G → ℝ}
    (hg : ∑ i, g i = 0) (s u : G) :
    (table F g n s u)^2 ≤ (∑ i, g i^2) * (1 / (Fintype.card G : ℝ))^(n/2) := by
  match n with
  | 0 | 1 =>
    simp only [Nat.zero_div, Nat.reduceDiv, pow_zero, mul_one]
    apply av_sq_bound
    exact fun z => single_le_sum (f := fun i => g i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ _)
  | n+2 =>
    rw [table_pair h]
    apply av_sq_bound
    intro x
    refine (table_energy h n (blur_energy h hg).1 _ _).trans_eq ?_
    rw [(blur_energy h hg).2, show (n+2)/2 = n/2+1 by omega, pow_succ]
    ring

/-- The signed table mean tends to the mean on the alphabet. -/
theorem table_limit (h : Planar F) (hq : 1 < (Fintype.card G : ℝ))
    (f : G → ℝ) (s u : G) :
    Tendsto (fun n => table F f n s u) atTop (𝓝 (av f)) := by
  let g := fun x => f x - av f
  have hg : ∑ i, g i = 0 := by
    rw [sum_av]
    unfold g
    rw [av_sub, av_const, sub_self, mul_zero]
  have H (n : ℕ) : (table F f n s u - av f)^2 ≤
      (∑ i, g i ^ 2) * (1 / (Fintype.card G : ℝ))^(n/2) := by
    have H := table_energy h n hg s u
    unfold table g at H
    rw [av_sub, av_const] at H
    exact H
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by omega
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 1 / (Fintype.card G : ℝ)) (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hq)).comp ht
  have hlim := hp.const_mul (∑ i, g i^2)
  rw [mul_zero] at hlim
  refine Metric.tendsto_nhds.2 fun a ha => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos ha 2))] with n hn
  rw [Real.dist_eq]
  have hh := (H n).trans_lt hn
  nlinarith only [ha, hh, sq_abs (table F f n s u - av f)]

end WeakPrivacy.Square
