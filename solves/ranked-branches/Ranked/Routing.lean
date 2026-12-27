import Ranked.Insertion
import Ranked.Budget

/-!
# The probabilistic input for insertion

Given the entire field of split probabilities and all preceding
rays, the next ray goes through v with probability equal to its mass.
We state this ordinary conditional probability identity against
bounded test functions, avoiding any choice of conditional versions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Ranked

abbrev Rays (Ω : Type*) := Host → ℕ → Ω → Ray

variable {Ω : Type*} {Z : Array Ω} {F : Rays Ω}

/-- The actual trees, as opposed to their latent masses. -/
def occupiedSet (F : Rays Ω) (a : Host) (n : ℕ) (ω : Ω) :=
  tree (fun i => F a i ω) n

def common (F : Rays Ω) (n : ℕ) (ω : Ω) :=
  occupiedSet F 0 n ω ∩ occupiedSet F 1 n ω

theorem common_closed (F : Rays Ω) (n : ℕ) (ω : Ω) : ClosedUp (common F n ω) := by
  intro u v p h
  exact mem_inter.mpr ⟨tree_closed _ _ p (mem_inter.mp h).1, tree_closed _ _ p (mem_inter.mp h).2⟩

def weight (Z : Array Ω) (a : Host) (v : Address) := mass Z a [] v

abbrev history (Z : Array Ω) (F : Rays Ω) (a : Host) (n : ℕ) : MeasurableSpace Ω :=
  field Z Set.univ ⊔ ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (F a i) inferInstance

theorem past (a : Host) {i n : ℕ} (h : i < n) :
    Measurable[history Z F a n] (F a i) :=
  Measurable.of_comap_le (le_sup_of_le_right
    (le_iSup₂_of_le i (show i ∈ Set.Iio n from h) le_rfl))

theorem known (a : Host) (n : ℕ) (v : Address) :
    Measurable[history Z F a n] (weight Z a v) :=
  (local_mass a [] v (S := Set.univ) (fun _ _ _ => Set.mem_univ _)).mono le_sup_left le_rfl

section
variable [MeasurableSpace Ω]

theorem ray_start {f : Ω → Ray} (hf : Measurable f) (k : ℕ) :
    Measurable fun ω (i : Fin k) => f ω i :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hf

theorem visible {f : Ω → Ray} (hf : Measurable f) (v : Address) :
    MeasurableSet {ω | visits (f ω) v} :=
  measurableSet_setOfPred.mpr ((measurable_of_countable
    (fun g : Fin v.length → ℕ => List.ofFn g = v)).comp (ray_start hf v.length))

theorem next_tree {S : Ω → Finset Address} {f : Ω → Ray} (hs : Measurable S)
    (hf : Measurable f) : Measurable fun ω => insert (arrive (S ω) (f ω)) (S ω) := by
  let readAt (k : ℕ) := fun ω => (S ω, fun i : Fin k => f ω i)
  have m (k : ℕ) : Measurable (readAt k) := hs.prodMk (ray_start hf k)
  exact Measurable.find
    (f := fun k ω => insert (prefixAt (f ω) k) (S ω))
    (p := fun k ω => prefixAt (f ω) k ∉ S ω)
    (fun k => (measurable_of_countable
      (fun p : Finset Address × (Fin k → ℕ) => insert (List.ofFn p.2) p.1)).comp (m k))
    (fun k => measurableSet_setOfPred.mpr ((measurable_of_countable
      (fun p : Finset Address × (Fin k → ℕ) => List.ofFn p.2 ∉ p.1)).comp (m k)))
    (fun ω => gap (S ω) (f ω))

/-- Only the one-tree conditional ray law is needed. No independence
of the two sampling streams given the environments is required. -/
structure Routing (μ : Measure Ω) (Z : Array Ω) (F : Rays Ω) : Prop where
  meas : ∀ a i, Measurable (F a i)
  next : ∀ a n v (Y : Ω → ℝ), Measurable[history Z F a n] Y →
    (∀ ω, Y ω ∈ Set.Icc 0 1) →
    (∫ ω, if visits (F a n ω) v then Y ω else 0 ∂μ) = ∫ ω, Y ω * weight Z a v ω ∂μ

namespace Routing
variable {μ : Measure Ω} (R : Routing μ Z F)
include R

theorem tree_meas (a : Host) (n : ℕ) : Measurable (occupiedSet F a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact next_tree ih (R.meas _ _)

theorem size_meas (n : ℕ) : Measurable (fun ω => (common F n ω).card) :=
  (measurable_of_countable (fun p : Finset Address × Finset Address => (p.1 ∩ p.2).card)).comp
    ((R.tree_meas 0 n).prodMk (R.tree_meas 1 n))

end Routing
end
end Ranked
