import Ranked.Coordinates

/-!
# Independent uniform cuts

The first piece has mass U. Divide all remaining pieces by 1-U to
recover an independent copy. At this stage the pieces are still in
order of creation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Ranked

/-- Product measure on the sequence of cutting fractions. -/
abbrev cuts := iid ℕ uniform

def remain (x : Row) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 - x j)

def stick (x : Row) : Row := fun i => x i * remain x i

def rest (x : Row) : Row := fun j => x (j+1)

def join (u : ℝ) (x : Row) : Row
  | 0 => u
  | i+1 => x i

def scaled (t : ℝ) (x : Row) : Row := fun j => t*x j

def prepend (u : ℝ) (x : Row) := join u (scaled (1-u) x)

theorem rest_meas : Measurable rest :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem remain_meas (n : ℕ) : Measurable fun x => remain x n :=
  Finset.measurable_prod _ fun _ _ => measurable_const.sub (measurable_pi_apply _)

theorem stick_meas : Measurable stick :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).mul (remain_meas i)

section
variable {Ω : Type*} [MeasurableSpace Ω] {t : Ω → ℝ} {x : Ω → Row}

theorem join_meas (m : Measurable t) (h : Measurable x) :
    Measurable (fun ω => join (t ω) (x ω)) := by
  apply measurable_pi_iff.mpr
  rintro (_|i)
  · exact m
  · exact (measurable_pi_apply i).comp h

theorem scaled_meas (m : Measurable t) (h : Measurable x) :
    Measurable (fun ω => scaled (t ω) (x ω)) :=
  measurable_pi_iff.mpr fun _ => m.mul ((measurable_pi_apply _).comp h)

theorem prepend_meas (m : Measurable t) (h : Measurable x) :
    Measurable (fun ω => prepend (t ω) (x ω)) :=
  join_meas m (scaled_meas (measurable_const.sub m) h)

end

theorem remain_shift (x : Row) (j : ℕ) :
    remain x (j+1) = (1-x 0) * remain (rest x) j := by
  rw [remain, prod_range_succ', mul_comm]
  rfl

theorem first_stick (x : Row) : stick x 0 = x 0 := by simp [stick, remain]

theorem next_stick (x : Row) (j : ℕ) :
    stick x (j+1) = (1-x 0)*stick (rest x) j := by
  simp only [stick, remain_shift, rest]
  ring

theorem assemble (x : Row) : stick x = prepend (x 0) (stick (rest x)) := by
  funext j
  cases j with
  | zero => exact first_stick x
  | succ i => exact next_stick _ _

theorem rest_law : HasLaw rest cuts cuts := by
  have h := iIndepFun.precomp (g := fun i : ℕ => i+1) (by intro i j e; exact Nat.succ.inj e)
    (iid_independent (ν := uniform))
  exact h.hasLaw_infinitePi (fun i => iid_law (i+1)) rest_meas.aemeasurable

theorem rest_indep : IndepFun (fun x : Row => x 0) rest cuts := by
  apply data_independent (read_at (mem_singleton 0)) (T := Set.Ioi 0)
  · let _ : MeasurableSpace Row := dataAt (Set.Ioi 0)
    exact measurable_pi_iff.mpr fun i => read_at (show i+1 ∈ Set.Ioi 0 by exact Nat.succ_pos _)
  · simp

/-- The law before sorting. -/
def gem : Measure Row := cuts.map stick

theorem stick_law : HasLaw stick gem cuts := ⟨stick_meas.aemeasurable,rfl⟩

instance gem_probability : IsProbabilityMeasure gem :=
  stick_law.isProbabilityMeasure_iff.mp inferInstance

theorem seed_law :
    HasLaw (fun x : Row => (x 0,stick (rest x))) (uniform.prod gem) cuts :=
  IndepFun.hasLaw_prod (iid_law 0) (stick_law.comp rest_law)
    (rest_indep.comp measurable_id stick_meas)

theorem prepend_law : HasLaw (fun p : ℝ × Row => prepend p.1 p.2) gem (uniform.prod gem) := by
  have m := prepend_meas (Ω := ℝ × Row) measurable_fst measurable_snd
  refine ⟨m.aemeasurable, ?_⟩
  have s : Measurable (fun x : Row => (x 0,stick (rest x))) :=
    (measurable_pi_apply 0).prodMk (stick_meas.comp rest_meas)
  rw [← seed_law.map_eq, Measure.map_map m s]
  have e : (fun p : ℝ × Row => prepend p.1 p.2) ∘ (fun x : Row => (x 0,stick (rest x))) =
      stick := funext fun x => (assemble x).symm
  rw [e]
  rfl

end Ranked
