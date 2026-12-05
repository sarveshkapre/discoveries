import CircleFiniteEntropy

namespace CircleFiniteProbability.Law

open scoped BigOperators
open Finset

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

def point [DecidableEq Ω] (x : Ω) : Law Ω where
  weight y := if y = x then 1 else 0
  nonneg y := by split_ifs <;> simp
  total := by simp

/-- The conditional source law on a fiber. The branch at null fibers has no
effect in any average against the conditioning marginal. -/
noncomputable def condition [DecidableEq Ω] [Nonempty Ω] [DecidableEq A]
    (p : Law Ω) (f : Ω → A) (a : A) : Law Ω := by
  classical
  exact if ha : (p.map f).weight a = 0 then point (Classical.choice ‹Nonempty Ω›) else
    { weight := fun x => (if f x = a then p.weight x else 0) / (p.map f).weight a
      nonneg := by
        intro x
        exact div_nonneg (by split_ifs <;> simp [p.nonneg]) ((p.map f).nonneg a)
      total := by
        simp only [div_eq_mul_inv, ← sum_mul, ← sum_filter]
        change (p.map f).weight a / (p.map f).weight a = 1
        exact div_self ha }

/-- Multiplying a conditional law by the conditioning mass recovers the original
mass on that fiber, including in the case of a null fiber. -/
theorem weighted_condition [DecidableEq Ω] [Nonempty Ω] [DecidableEq A]
    (p : Law Ω) (f : Ω → A) (a : A) (x : Ω) :
    (p.map f).weight a * (p.condition f a).weight x = if f x = a then p.weight x else 0 := by
  classical
  by_cases ha : (p.map f).weight a = 0
  · have hx (he : f x = a) : p.weight x = 0 := by
      by_contra hn
      have hpos := p.map_positive f x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hn))
      rw [he, ha] at hpos
      exact (lt_irrefl 0) hpos
    by_cases he : f x = a <;> simp [he, ha, hx]
  · simp [condition, ha]
    rw [mul_comm, div_mul_cancel₀ _ ha]

/-- The joint law of two observations separates into a marginal and its
conditional kernel. -/
theorem pair_law_condition [DecidableEq Ω] [Nonempty Ω] [DecidableEq A] [DecidableEq B]
    (p : Law Ω) (f : Ω → A) (g : Ω → B) :
    p.map (fun x => (f x, g x)) =
      (p.map f).extend (fun a => (p.condition f a).map g) := by
  apply extWeights
  funext z
  rcases z with ⟨a,b⟩
  change (∑ x ∈ univ.filter (fun x => (f x, g x) = (a,b)), p.weight x) =
    (p.map f).weight a * (∑ x ∈ univ.filter (fun x => g x = b), (p.condition f a).weight x)
  rw [mul_sum]
  simp only [sum_filter, weighted_condition, Prod.mk.injEq]
  apply sum_congr rfl
  intro x _
  by_cases hf : f x = a <;> by_cases hg : g x = b <;> simp [hf, hg]

/-- Entropy chain rule in the concrete finite kernel model. -/
theorem entropy_extend [DecidableEq Ω] [DecidableEq B] (p : Law Ω) (k : Ω → Law B) :
    (p.extend k).entropy id =
      p.entropy id + ∑ x, p.weight x * (k x).entropy id := by
  have localTerm (x : Ω) (y : B) :
      p.weight x * (k x).weight y * Real.log (p.weight x * (k x).weight y) =
        (p.weight x * Real.log (p.weight x)) * (k x).weight y +
          p.weight x * ((k x).weight y * Real.log ((k x).weight y)) := by
    by_cases hp : p.weight x = 0
    · simp [hp]
    by_cases hk : (k x).weight y = 0
    · simp [hk]
    rw [Real.log_mul hp hk]
    ring
  simp only [entropy, map_identity, extend]
  rw [Fintype.sum_prod_type]
  simp only [localTerm, sum_add_distrib, ← mul_sum, (fun x => (k x).total), mul_one,
    mul_neg, sum_neg_distrib, neg_add_rev, add_comm]

theorem entropy_pair_chain [DecidableEq Ω] [Nonempty Ω] [DecidableEq A] [DecidableEq B]
    (p : Law Ω) (f : Ω → A) (g : Ω → B) :
    p.entropy (fun x => (f x, g x)) =
      p.entropy f + ∑ a, (p.map f).weight a * (p.condition f a).entropy g := by
  rw [← show (p.map (fun x => (f x, g x))).entropy id = p.entropy (fun x => (f x, g x)) from
    p.entropy_map _ id, pair_law_condition, entropy_extend]
  simp only [entropy_map]
  rfl

/-- Conditional mutual information is nonnegative for finite joint laws. -/
theorem conditional_mutual_nonneg [DecidableEq Ω] [Nonempty Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (p : Law Ω)
    (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    0 ≤ p.entropy (fun x => (c x, a x)) + p.entropy (fun x => (c x, b x)) -
      p.entropy (fun x => (c x, (a x, b x))) - p.entropy c := by
  rw [entropy_pair_chain, entropy_pair_chain, entropy_pair_chain]
  have hh : 0 ≤ ∑ z, (p.map c).weight z *
      ((p.condition c z).entropy a + (p.condition c z).entropy b -
        (p.condition c z).entropy (fun x => (a x,b x))) := by
    apply sum_nonneg
    intro z _
    exact mul_nonneg ((p.map c).nonneg z) (sub_nonneg.mpr ((p.condition c z).entropy_subadditive a b))
  simp only [mul_sub, mul_add, sum_add_distrib, sum_sub_distrib] at hh
  linarith

#print axioms weighted_condition
#print axioms pair_law_condition
#print axioms conditional_mutual_nonneg

end CircleFiniteProbability.Law
