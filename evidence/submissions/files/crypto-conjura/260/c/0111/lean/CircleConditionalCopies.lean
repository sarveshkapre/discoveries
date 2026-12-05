import CircleConditionalProbability
import CircleIndependentSamples

namespace CircleFiniteProbability.Law

open scoped BigOperators
open Finset

variable {Ω A B C X I J : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype X] [Fintype I] [Fintype J]

/-- Mapping the old context and the new sample amounts to mapping the old law
and the kernel separately when the kernel depends only on that context. -/
theorem extend_observation [DecidableEq A] [DecidableEq C] (p : Law Ω)
    (f : Ω → A) (k : A → Law B) (g : B → C) :
    (p.extend (fun x => k (f x))).map (fun w => (f w.1,g w.2)) =
      (p.map f).extend (fun a => (k a).map g) := by
  apply extWeights
  funext target
  rcases target with ⟨a,c⟩
  rw [weight_eq_indicator ((p.extend _).map _), map_expectation, extend_expectation]
  change (∑ x, p.weight x * ∑ y, (k (f x)).weight y *
    (if (f x,g y) = (a,c) then 1 else 0)) = (p.map f).weight a * ((k a).map g).weight c
  have contribution (x : Ω) :
      (∑ y, (k (f x)).weight y * (if (f x,g y) = (a,c) then 1 else 0)) =
        if f x = a then ((k a).map g).weight c else 0 := by
    by_cases h : f x = a
    · simp only [h, Prod.mk.injEq, true_and, ite_true, mul_ite, mul_one, mul_zero]
      change _ = ∑ y ∈ univ.filter (fun y => g y = c), (k a).weight y
      rw [sum_filter]
    · simp [Prod.mk.injEq, h]
  simp only [contribution]
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rfl

theorem extend_map_right [DecidableEq Ω] [DecidableEq C] (p : Law Ω)
    (k : Ω → Law B) (g : B → C) :
    (p.extend k).map (fun z => (z.1,g z.2)) =
      p.extend (fun a => (k a).map g) := by
  simpa only [id_eq, map_identity] using p.extend_observation id k g

theorem extend_entropy_old [DecidableEq Ω] [DecidableEq X] (p : Law Ω)
    (k : Ω → Law B) (f : Ω → X) :
    (p.extend k).entropy (fun w => f w.1) = p.entropy f := by
  have h := (p.extend k).entropy_map Prod.fst f
  rw [extend_map_fst] at h
  exact h.symm

variable [DecidableEq Ω] [Nonempty Ω] [DecidableEq A] [DecidableEq B] [DecidableEq I]

noncomputable def posterior (p : Law Ω) (ctx : Ω → A) (b : Ω → B) (a : A) : Law B :=
  (p.condition ctx a).map b

/-- Retain the old world and sample new positions independently from the
conditional law of the target given the observed context. -/
noncomputable def conditionalCopies (p : Law Ω) (ctx : Ω → A) (b : Ω → B)
    (I : Type*) [Fintype I] [DecidableEq I] : Law (Ω × (I → B)) :=
  p.extend (fun w => (p.posterior ctx b (ctx w)).independent I)

theorem copy_observed_joint [DecidableEq X] [DecidableEq J] (p : Law Ω)
    (ctx : Ω → A) (b : Ω → B) (obs : Ω → X) (recover : X → A)
    (hctx : ∀ w, ctx w = recover (obs w)) (select : J ↪ I) :
    (p.conditionalCopies ctx b I).map (fun w => (obs w.1, fun j => w.2 (select j))) =
      (p.map obs).extend (fun z => (p.posterior ctx b (recover z)).independent J) := by
  have den : (fun w => (p.posterior ctx b (ctx w)).independent I) =
      (fun w => (p.posterior ctx b (recover (obs w))).independent I) := by
    funext w
    rw [hctx w]
  unfold conditionalCopies
  rw [den]
  trans (p.map obs).extend
      (fun z => ((p.posterior ctx b (recover z)).independent I).map (fun v j => v (select j)))
  · exact p.extend_observation obs (fun z => (p.posterior ctx b (recover z)).independent I)
      (fun v j => v (select j))
  congr 1
  funext z
  exact (p.posterior ctx b (recover z)).independent_restrict select

theorem posterior_entropy_average (p : Law Ω) (ctx : Ω → A) (b : Ω → B) :
    (∑ a, (p.map ctx).weight a * (p.posterior ctx b a).entropy id) =
      p.entropy (fun w => (ctx w,b w)) - p.entropy ctx := by
  have h := p.entropy_pair_chain ctx b
  simp only [posterior, entropy_map, Function.id_comp]
  linarith

/-- When the old observation includes the copy context, each selected copy
contributes the same conditional entropy as the original target. -/
theorem copy_observed_entropy [DecidableEq X] [DecidableEq J] (p : Law Ω)
    (ctx : Ω → A) (b : Ω → B) (obs : Ω → X) (recover : X → A)
    (hctx : ∀ w, ctx w = recover (obs w)) (select : J ↪ I) :
    (p.conditionalCopies ctx b I).entropy (fun w => (obs w.1, fun j => w.2 (select j))) =
      p.entropy obs + (Fintype.card J : ℝ) *
        (p.entropy (fun w => (ctx w,b w)) - p.entropy ctx) := by
  let q := p.conditionalCopies ctx b I
  let f : Ω × (I → B) → X × (J → B) := fun w => (obs w.1, fun j => w.2 (select j))
  have hsum :
      (∑ x, (p.map obs).weight x * (p.posterior ctx b (recover x)).entropy id) =
        ∑ a, (p.map ctx).weight a * (p.posterior ctx b a).entropy id := by
    rw [map_expectation, map_expectation]
    simp only [hctx]
  change q.entropy f = _
  rw [← show (q.map f).entropy id = q.entropy f from q.entropy_map f id]
  rw [show q.map f = _ from p.copy_observed_joint ctx b obs recover hctx select,
      entropy_extend, entropy_map, Function.id_comp]
  simp only [entropy_independent]
  have pull (z : X) :
      (p.map obs).weight z * ((Fintype.card J : ℝ) * (p.posterior ctx b (recover z)).entropy id) =
        (Fintype.card J : ℝ) * ((p.map obs).weight z * (p.posterior ctx b (recover z)).entropy id) := by
    ring
  simp only [pull, ← mul_sum, hsum, posterior_entropy_average]

def adjoinSample (b : B) (copies : I → B) : Option I → B
  | none => b
  | some i => copies i

private def adjoinEquiv : ((A × B) × (I → B)) ≃ (A × (Option I → B)) where
  toFun w := (w.1.1, adjoinSample w.1.2 w.2)
  invFun w := ((w.1,w.2 none), fun i => w.2 (some i))
  left_inv w := rfl
  right_inv w := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      cases i <;> rfl

/-- The old target together with all added copies is conditionally a product
sample. Including the old target is what makes the positions exchangeable. -/
theorem copy_all_joint (p : Law Ω) (ctx : Ω → A) (b : Ω → B) :
    (p.conditionalCopies ctx b I).map (fun w => (ctx w.1, adjoinSample (b w.1) w.2)) =
      (p.map ctx).extend (fun z => (p.posterior ctx b z).independent (Option I)) := by
  let old : Ω → A × B := fun w => (ctx w,b w)
  let k : A × B → Law (I → B) := fun a => (p.posterior ctx b a.1).independent I
  have step :
      (p.conditionalCopies ctx b I).map (fun w => (old w.1, w.2)) = (p.map old).extend k := by
    simpa only [conditionalCopies, old, k, id_eq, map_identity] using
      p.extend_observation old k (id : (I → B) → (I → B))
  calc
    _ = ((p.conditionalCopies ctx b I).map (fun w => (old w.1,w.2))).map
        (adjoinEquiv : ((A × B) × (I → B)) ≃ _) := by rw [map_comp]; rfl
    _ = _ := by
      rw [step]
      apply extWeights
      funext z
      rw [map_equiv_weight]
      have h : p.map old = (p.map ctx).extend (p.posterior ctx b) :=
        p.pair_law_condition ctx b
      rw [h]
      change ((p.map ctx).weight z.1 * (p.posterior ctx b z.1).weight (z.2 none)) *
          (∏ i : I, (p.posterior ctx b z.1).weight (z.2 (some i))) =
        (p.map ctx).weight z.1 * ∏ i : Option I, (p.posterior ctx b z.1).weight (z.2 i)
      rw [Fintype.prod_option, mul_assoc]

/-- Two selections of the same number of distinct positions have the same joint
law with the sampling context. -/
theorem copy_all_restricted [DecidableEq J] (p : Law Ω) (ctx : Ω → A) (b : Ω → B)
    (select : J ↪ Option I) :
    (p.conditionalCopies ctx b I).map
        (fun w => (ctx w.1, fun j => adjoinSample (b w.1) w.2 (select j))) =
      (p.map ctx).extend (fun z => (p.posterior ctx b z).independent J) := by
  let q := p.conditionalCopies ctx b I
  let obs : Ω × (I → B) → A × (Option I → B) :=
    fun w => (ctx w.1, adjoinSample (b w.1) w.2)
  let take : (Option I → B) → (J → B) := fun s j => s (select j)
  change q.map ((fun w => (w.1,take w.2)) ∘ obs) = _
  rw [← map_comp]
  rw [show q.map obs = _ from p.copy_all_joint ctx b, extend_map_right]
  congr 1
  funext z
  exact (p.posterior ctx b z).independent_restrict select

#print axioms copy_observed_entropy
#print axioms copy_all_joint
#print axioms copy_all_restricted

end CircleFiniteProbability.Law
