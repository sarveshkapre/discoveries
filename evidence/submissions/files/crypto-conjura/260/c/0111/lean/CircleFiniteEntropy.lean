import CircleFiniteProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CircleFiniteProbability.Law

open scoped BigOperators
open Finset

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

theorem weight_eq_indicator [DecidableEq Ω] (p : Law Ω) (x : Ω) :
    p.weight x = ∑ y, p.weight y * (if y = x then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

@[simp] theorem map_identity [DecidableEq Ω] (p : Law Ω) : p.map id = p := by
  apply extWeights
  funext x
  simp [map, sum_filter]

theorem map_comp [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A) (g : A → B) :
    (p.map f).map g = p.map (g ∘ f) := by
  apply extWeights
  funext b
  rw [weight_eq_indicator ((p.map f).map g) b, weight_eq_indicator (p.map (g ∘ f)) b,
    map_expectation, map_expectation, map_expectation]
  rfl

theorem entropy_map [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A) (g : A → B) :
    (p.map f).entropy g = p.entropy (g ∘ f) := by
  unfold entropy
  rw [map_comp]

theorem massAt_le_of_fibers [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A)
    (g : Ω → B) (h : ∀ x y, f x = f y → g x = g y) (y : Ω) :
    (p.map f).weight (f y) ≤ (p.map g).weight (g y) := by
  unfold map
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, h x y (mem_filter.mp hx).2⟩
  · intro x _ _
    exact p.nonneg x

theorem entropy_le_of_fibers [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A)
    (g : Ω → B) (h : ∀ x y, f x = f y → g x = g y) :
    p.entropy g ≤ p.entropy f := by
  rw [entropy_expected, entropy_expected]
  apply neg_le_neg
  apply sum_le_sum
  intro x _
  by_cases hx : p.weight x = 0
  · simp [hx]
  · have hp := lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (p.map_positive f x hp) (p.massAt_le_of_fibers f g h x)) (p.nonneg x)

theorem entropy_eq_of_fibers [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A)
    (g : Ω → B) (h : ∀ x y, f x = f y ↔ g x = g y) :
    p.entropy f = p.entropy g := by
  exact le_antisymm (p.entropy_le_of_fibers g f fun x y => (h x y).mpr)
    (p.entropy_le_of_fibers f g fun x y => (h x y).mp)

theorem entropy_constant [DecidableEq A] (p : Law Ω) (a : A) :
    p.entropy (fun _ => a) = 0 := by
  rw [entropy_expected]
  simp [map, p.total]

/-- Gibbs' inequality. A nonnormalized comparison can be used when its total mass
is at most one. Zero-mass points of the original law contribute zero. -/
theorem log_ratio_nonneg (p : Law Ω) (q : Ω → ℝ)
    (hn : ∀ x, 0 ≤ q x) (ht : (∑ x, q x) ≤ 1)
    (hp : ∀ x, 0 < p.weight x → 0 < q x) :
    0 ≤ ∑ x, p.weight x * (Real.log (p.weight x) - Real.log (q x)) := by
  have point (x : Ω) : p.weight x - q x ≤
      p.weight x * (Real.log (p.weight x) - Real.log (q x)) := by
    by_cases hz : p.weight x = 0
    · simpa [hz] using hn x
    have hx := lt_of_le_of_ne (p.nonneg x) (Ne.symm hz)
    have hq := hp x hx
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hx)
    rw [Real.log_div hq.ne' hx.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    have calcDiv : p.weight x * (q x / p.weight x - 1) = q x - p.weight x := by
      field_simp
    rw [calcDiv] at hmul
    linarith
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset Ω)) => point x)
  rw [sum_sub_distrib, p.total] at hs
  linarith

/-- Entropy of a finite variable never exceeds the logarithm of its alphabet size. -/
theorem entropy_le_log_card [DecidableEq A] [Nonempty A] (p : Law Ω) (f : Ω → A) :
    p.entropy f ≤ Real.log (Fintype.card A) := by
  let q := p.map f
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h := q.log_ratio_nonneg (fun _ => (Fintype.card A : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr hcard.le)
    (by simp [nsmul_eq_mul, hcard.ne']) (fun _ _ => inv_pos.mpr hcard)
  simp only [Real.log_inv, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul,
    q.total, one_mul] at h
  exact neg_le_iff_add_nonneg.mpr (by simpa [q, add_comm] using h)

theorem marginal_fst [DecidableEq A] (p : Law (A × B)) (a : A) :
    (p.map Prod.fst).weight a = ∑ b, p.weight (a,b) := by
  change (∑ x ∈ univ.filter (fun x : A × B => x.1 = a), p.weight x) = _
  rw [sum_filter, Fintype.sum_prod_type]
  have inner (x : A) : (∑ y : B, if x = a then p.weight (x,y) else 0) =
      if x = a then ∑ y : B, p.weight (x,y) else 0 := by split_ifs <;> simp
  simp only [inner, sum_ite_eq', mem_univ, ite_true]

theorem marginal_snd [DecidableEq B] (p : Law (A × B)) (b : B) :
    (p.map Prod.snd).weight b = ∑ a, p.weight (a,b) := by
  change (∑ x ∈ univ.filter (fun x : A × B => x.2 = b), p.weight x) = _
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true]

/-- The ordinary two-variable mutual information is nonnegative for every
finite joint law. The comparison in Gibbs' inequality is the product of marginals. -/
theorem entropy_subadditive [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A)
    (g : Ω → B) : p.entropy (fun x => (f x, g x)) ≤ p.entropy f + p.entropy g := by
  let joint := p.map (fun x => (f x, g x))
  let q : A × B → ℝ := fun x => (joint.map Prod.fst).weight x.1 * (joint.map Prod.snd).weight x.2
  have q_nonneg (x : A × B) : 0 ≤ q x := mul_nonneg ((joint.map Prod.fst).nonneg _)
    ((joint.map Prod.snd).nonneg _)
  have q_sum : (∑ x, q x) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, ← mul_sum, (joint.map Prod.snd).total,
      (joint.map Prod.fst).total, mul_one, le_refl]
  have q_positive x (hx : 0 < joint.weight x) : 0 < q x :=
    mul_pos (joint.map_positive Prod.fst x hx) (joint.map_positive Prod.snd x hx)
  have gibbs := joint.log_ratio_nonneg q q_nonneg q_sum q_positive
  have log_split (x : A × B) :
      joint.weight x * Real.log (q x) = joint.weight x * Real.log ((joint.map Prod.fst).weight x.1) +
      joint.weight x * Real.log ((joint.map Prod.snd).weight x.2) := by
    by_cases hz : joint.weight x = 0
    · simp [hz]
    have hx := lt_of_le_of_ne (joint.nonneg x) (Ne.symm hz)
    rw [show q x = _ from rfl,
        Real.log_mul (joint.map_positive Prod.fst x hx).ne'
          (joint.map_positive Prod.snd x hx).ne', mul_add]
  simp only [mul_sub, log_split, sum_sub_distrib, sum_add_distrib] at gibbs
  have j1 := joint.map_expectation Prod.fst (fun a => Real.log ((joint.map Prod.fst).weight a))
  have j2 := joint.map_expectation Prod.snd (fun b => Real.log ((joint.map Prod.snd).weight b))
  rw [← j1, ← j2, map_comp, map_comp] at gibbs
  unfold entropy
  change -(∑ x, joint.weight x * Real.log (joint.weight x)) ≤ _
  dsimp only [Function.comp_def] at gibbs
  linarith

#print axioms entropy_eq_of_fibers
#print axioms entropy_le_log_card
#print axioms entropy_subadditive

end CircleFiniteProbability.Law
