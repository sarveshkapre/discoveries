import Ranked.Locations
import Ranked.Routing

/-!
# Probability of finitely many specified ray prefixes

Read the tests in reverse order. At each step the last ray test
can be replaced inside the expectation by its conditional mass.
All earlier tests and every split vector are in the available history.
-/

noncomputable section
open MeasureTheory Real Finset
namespace Ranked

variable {Ω : Type*} {Z : Array Ω} {F : Rays Ω}

/-- Finitely many constraints on the sequence of proposed rays. -/
def runs (g : ℕ → Address) (k : ℕ) (f : ℕ → Ray) : Prop :=
  ∀ i : Fin k, visits (f i.val) (g i.val)

theorem runs_succ (g : ℕ → Address) (k : ℕ) (f : ℕ → Ray) :
    runs g (k+1) f ↔ runs g k f ∧ visits (f k) (g k) :=
  Fin.forall_fin_succ'

def stream (F : Rays Ω) (a : Host) (ω : Ω) (i : ℕ) := F a i ω

theorem runs_past (Z : Array Ω) (F : Rays Ω) (a : Host) (g : ℕ → Address) (k : ℕ) :
    MeasurableSet[history Z F a k] {ω | runs g k (stream F a ω)} := by
  let _ := history Z F a k
  rw [show {ω | runs g k (stream F a ω)} =
      ⋂ i : Fin k, {ω | visits (F a i.val ω) (g i.val)} from Set.ofPred_forall _]
  exact MeasurableSet.iInter fun i => visible (past a i.isLt) _

def clip (x : ℝ) := min 1 (max 0 x)

theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clipped {x : ℝ} (h : 0 < x ∧ x ≤ 1) : clip x = x :=
  (congrArg (min 1) (max_eq_right h.1.le)).trans (min_eq_right h.2)

theorem known_weight (a : Host) (v : Address) :
    Measurable[field Z Set.univ] (weight Z a v) :=
  local_mass _ _ _ fun _ _ _ => Set.mem_univ _

namespace Splits
variable [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Row}
    (A : Splits μ ν Z) (R : Routing μ Z F)
include A R

theorem cylinder (a : Host) (g : ℕ → Address) (k : ℕ)
    (Y : Ω → ℝ) (m : Measurable[field Z Set.univ] Y) (b : ∀ ω, Y ω ∈ Set.Icc 0 1) :
    (∫ ω, {w | runs g k (stream F a w)}.indicator Y ω ∂μ) =
      ∫ ω, Y ω * ∏ i ∈ range k, weight Z a (g i) ω ∂μ := by
  induction k generalizing Y with
  | zero =>
    have e : {w | runs g 0 (stream F a w)} = Set.univ := by ext; simp [runs]
    simp [e]
  | succ k ih =>
    let B := {w | runs g k (stream F a w)}
    let W := weight Z a (g k)
    let T := fun ω => Y ω * clip (W ω)
    have old : Measurable[history Z F a k] (B.indicator Y) :=
      (m.mono le_sup_left le_rfl).indicator (runs_past _ _ _ _ _)
    have ok (ω : Ω) : B.indicator Y ω ∈ Set.Icc 0 1 := by
      by_cases h : ω ∈ B
      · rw [Set.indicator_of_mem h]
        exact b _
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_rfl,zero_le_one⟩
    have mt : Measurable[field Z Set.univ] T :=
      m.mul ((show Measurable clip by unfold clip; fun_prop).comp (known_weight _ _))
    have bt (ω : Ω) : T ω ∈ Set.Icc 0 1 :=
      ⟨mul_nonneg (b ω).1 (clip_mem _).1, mul_le_one₀ (b ω).2 (clip_mem _).1 (clip_mem _).2⟩
    refine Eq.trans ?_ ((R.next a k (g k) _ old ok).trans ?_)
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      let C := {w | runs g (k+1) (stream F a w)}
      have j : ω ∈ C ↔ ω ∈ B ∧ visits (F a k ω) (g k) := runs_succ _ _ _
      change C.indicator Y ω = if visits (F a k ω) (g k) then B.indicator Y ω else 0
      by_cases e : visits (F a k ω) (g k)
      · rw [if_pos e]
        by_cases d : ω ∈ B
        · rw [Set.indicator_of_mem (j.mpr ⟨d,e⟩), Set.indicator_of_mem d]
        · rw [Set.indicator_of_notMem (fun h => d (j.mp h).1),
            Set.indicator_of_notMem d]
      · rw [if_neg e, Set.indicator_of_notMem (fun h => e (j.mp h).2)]
    refine Eq.trans ?_ ((ih T mt bt).trans ?_)
    · apply integral_congr_ae
      filter_upwards [A.bounds] with ω h
      have e : clip (W ω) = W ω := clipped (h a [] (g k))
      change B.indicator Y ω * W ω = B.indicator T ω
      by_cases r : ω ∈ B
      · rw [Set.indicator_of_mem r, Set.indicator_of_mem r]
        exact (congrArg (Y ω * ·) e).symm
      · rw [Set.indicator_of_notMem r, Set.indicator_of_notMem r, zero_mul]
    · apply integral_congr_ae
      filter_upwards [A.bounds] with ω h
      have e : clip (W ω) = W ω := clipped (h a [] (g k))
      simp only [T, e, prod_range_succ]
      unfold W
      ring

end Splits

namespace Parents
variable {n : ℕ} (p : Parents n) (b : Label p)

def plan (k : ℕ) := if h : k < n+1 then address p b ⟨k,h⟩ else []

theorem from_plan (f : ℕ → Ray) : runs (plan p b) (n+1) f ↔ Trace p b f := by
  unfold runs Trace Vertex
  apply forall_congr'
  intro i
  rw [plan, dif_pos i.isLt]

theorem trace_meas : MeasurableSet {f | Trace p b f} := by
  unfold Trace
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => visible (measurable_pi_apply _) _

end Parents
end Ranked
