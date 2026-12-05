import CircleConditionalProbability
import CircleInformation
import Mathlib.Data.Fintype.Pi

namespace CircleFiniteProbability

open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Observing a coalition means observing precisely its labelled coordinates. -/
def observe (x : ∀ i, Ω → V i) (s : Finset ι) (w : Ω) : (i : s) → V i :=
  fun i => x i w

theorem observe_eq_iff (x : ∀ i, Ω → V i) (s : Finset ι) (v w : Ω) :
    observe x s v = observe x s w ↔ ∀ i ∈ s, x i v = x i w := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i i.property

noncomputable def profile (p : Law Ω) (x : ∀ i, Ω → V i) (s : Finset ι) : ℝ :=
  p.entropy (observe x s)

theorem profile_zero (p : Law Ω) (x : ∀ i, Ω → V i) : profile p x ∅ = 0 := by
  let value := observe x ∅ (Classical.choice ‹Nonempty Ω›)
  have h : observe x ∅ = fun _ => value := by
    funext w a
    exact False.elim (Finset.notMem_empty a.val a.property)
  change p.entropy (observe x ∅) = 0
  rw [h, p.entropy_constant value]

theorem profile_mono (p : Law Ω) (x : ∀ i, Ω → V i) : Monotone (profile p x) := by
  intro s t hst
  apply p.entropy_le_of_fibers
  intro a b h
  rw [observe_eq_iff] at h ⊢
  exact fun i hi => h i (hst hi)

theorem profile_union (p : Law Ω) (x : ∀ i, Ω → V i) (s t : Finset ι) :
    profile p x (s ∪ t) = p.entropy (fun w => (observe x s w, observe x t w)) := by
  apply p.entropy_eq_of_fibers
  intro a b
  simp only [observe_eq_iff, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Finset.mem_union_left _ hi), fun i hi => h i (Finset.mem_union_right _ hi)⟩
  · rintro ⟨hs,ht⟩ i hi
    exact (Finset.mem_union.mp hi).elim (hs i) (ht i)

theorem profile_triple (p : Law Ω) (x : ∀ i, Ω → V i) (s t u : Finset ι) :
    profile p x (s ∪ t ∪ u) =
      p.entropy (fun w => (observe x u w, (observe x s w, observe x t w))) := by
  apply p.entropy_eq_of_fibers
  intro a b
  simp only [observe_eq_iff, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Finset.mem_union_right _ hi),
      fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)),
      fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_right _ hi))⟩
  · rintro ⟨hu,hs,ht⟩ i hi
    exact (Finset.mem_union.mp hi).elim (fun hi' => (Finset.mem_union.mp hi').elim (hs i) (ht i)) (hu i)

/-- The entropy profile of labelled variables of any finite law is a polymatroid. -/
theorem profile_shannon (p : Law Ω) (x : ∀ i, Ω → V i) :
    CircleInformation.IsShannon (profile p x) := by
  refine ⟨profile_zero p x, profile_mono p x, fun s t => ?_⟩
  have h := p.conditional_mutual_nonneg (observe x s) (observe x t) (observe x (s ∩ t))
  rw [← profile_union p x (s ∩ t) s, ← profile_union p x (s ∩ t) t,
    ← profile_triple p x s t (s ∩ t)] at h
  have one : s ∩ t ∪ s = s := Finset.union_eq_right.mpr Finset.inter_subset_left
  have two : s ∩ t ∪ t = t := Finset.union_eq_right.mpr Finset.inter_subset_right
  have three : s ∪ t ∪ s ∩ t = s ∪ t := by
    apply Finset.union_eq_left.mpr
    exact Finset.inter_subset_left.trans (Finset.subset_union_left)
  rw [one, two, three] at h
  change 0 ≤ profile p x s + profile p x t - profile p x (s ∪ t) -
    profile p x (s ∩ t) at h
  exact sub_nonneg.mp (by linarith : 0 ≤ profile p x s + profile p x t -
    (profile p x (s ∪ t) + profile p x (s ∩ t)))

theorem profile_singleton (p : Law Ω) (x : ∀ i, Ω → V i) (i : ι) :
    profile p x {i} = p.entropy (x i) := by
  apply p.entropy_eq_of_fibers
  intro a b
  simp only [observe_eq_iff, Finset.mem_singleton]
  exact ⟨fun h => h i rfl, fun h j hj => hj.symm ▸ h⟩

/-- The conditional mutual information in the profile is the ordinary finite
conditional mutual information of the three selected observations. -/
theorem profile_cmi (p : Law Ω) (x : ∀ i, Ω → V i) (a b t : Finset ι) :
    CircleInformation.cmi (profile p x) a b t =
      p.entropy (fun w => (observe x t w, observe x a w)) +
      p.entropy (fun w => (observe x t w, observe x b w)) -
      p.entropy (fun w => (observe x t w, (observe x a w, observe x b w))) -
      p.entropy (observe x t) := by
  rw [← profile_union, ← profile_union, ← profile_triple]
  rw [Finset.union_comm t a, Finset.union_comm t b]
  rfl

#print axioms profile_shannon
#print axioms profile_cmi

end CircleFiniteProbability
