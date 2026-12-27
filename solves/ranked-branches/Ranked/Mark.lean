import Ranked.Triangle

/-!
# Marking a piece

A mark records a chosen length and the other lengths in their
original order, without rescaling. A test can inspect both.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

abbrev Mark := ℝ × Row

/-- Enumerate every index except j, in increasing order. -/
def omitAt (j k : ℕ) := if k < j then k else k+1

theorem omitAt_ne (j k : ℕ) : omitAt j k ≠ j := by unfold omitAt; split <;> omega

theorem omitAt_inj (j : ℕ) : Function.Injective (omitAt j) := by
  intro i k h
  unfold omitAt at h
  split_ifs at h <;> omega

theorem omitAt_surj {j i : ℕ} (h : i ≠ j) : ∃ k, omitAt j k = i := by
  by_cases a : i < j
  · exact ⟨i,if_pos a⟩
  · refine ⟨i-1,?_⟩
    unfold omitAt
    split <;> omega

def mark (j : ℕ) (w : Row) : Mark := (w j, w ∘ omitAt j)

theorem mark_meas (j : ℕ) : Measurable (mark j) :=
  (measurable_pi_apply j).prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem first_mark (u : ℝ) (w : Row) : mark 0 (prepend u w) = (u, scaled (1-u) w) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  simp [mark, omitAt, prepend, join]

def addFront (u : ℝ) (p : Mark) : Mark := ((1-u)*p.1,prepend u p.2)

theorem addFront_meas {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ} {p : Ω → Mark}
    (a : Measurable u) (b : Measurable p) : Measurable fun x => addFront (u x) (p x) :=
  ((measurable_const.sub a).mul b.fst).prodMk (prepend_meas a b.snd)

theorem next_mark (u : ℝ) (w : Row) (j : ℕ) :
    mark (j+1) (prepend u w) = addFront u (mark j w) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  cases i with
  | zero => simp [mark, addFront, omitAt, prepend, join]
  | succ i =>
    by_cases h : i < j <;> simp [mark, addFront, omitAt, prepend, join, scaled, h]

structure Probe (f : Mark → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  bounds : ∀ p, f p ∈ Icc (0:ℝ) C

theorem weight_mem {c x C : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) C) :
    c*x ∈ Icc (0:ℝ) C :=
  ⟨mul_nonneg hc.1 hx.1,(mul_le_of_le_one_left hx.1 hc.2).trans hx.2⟩

theorem complement_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 1-u ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hu.2.le,sub_le_self _ hu.1.le⟩

def pull (f : Mark → ℝ) (p : Mark) := ∫ u, (1-u)*f (addFront u p) ∂uniform

def first (f : Mark → ℝ) := ∫ w, f (mark 0 w) ∂gem

def term (f : Mark → ℝ) (j : ℕ) := ∫ w, w j * f (mark j w) ∂gem

namespace Probe
variable {f : Mark → ℝ} {C : ℝ} (h : Probe f C)
include h

theorem cap : 0 ≤ C := (h.bounds (0,0)).1.trans (h.bounds (0,0)).2

theorem iter : Probe (pull f) ((1/2)*C) := by
  constructor
  · exact inner_meas uniform ((measurable_const.sub measurable_snd).mul
      (h.meas.comp (addFront_meas measurable_snd measurable_fst)))
  · intro p
    have a : ∀ᵐ u ∂uniform, (1-u)*f (addFront u p) ∈ Icc (0:ℝ) C :=
      unit_support.mono fun _ hu => weight_mem (complement_mem hu) (h.bounds _)
    refine ⟨integral_nonneg_of_ae (a.mono fun _ hx => hx.1),?_⟩
    rw [← mean_remaining, ← integral_mul_const]
    apply integral_mono_ae
    · exact bounded ((measurable_const.sub measurable_id).mul
        (h.meas.comp (addFront_meas measurable_id measurable_const))) C a
    · exact (bounded (measurable_const.sub measurable_id) 1
        (unit_support.mono fun _ hu => complement_mem hu)).mul_const C
    · exact unit_support.mono fun _ hu =>
        mul_le_mul_of_nonneg_left (h.bounds _).2 (complement_mem hu).1

theorem first_mem : first f ∈ Icc (0:ℝ) C := by
  refine ⟨integral_nonneg fun _ => (h.bounds _).1,?_⟩
  have i := bounded (h.meas.comp (mark_meas 0)) C (μ := gem)
    (ae_of_all _ fun w => h.bounds (mark 0 w))
  have a := integral_mono i (integrable_const C) fun w => (h.bounds (mark 0 w)).2
  simpa only [first, Function.comp_apply, integral_const, probReal_univ, one_smul] using a

theorem term_int (j : ℕ) : Integrable (fun w : Row => w j*f (mark j w)) gem :=
  bounded ((measurable_pi_apply j).mul (h.meas.comp (mark_meas j))) C
    (gem_valid.mono fun _ hw => weight_mem (hw.mem _) (h.bounds _))

theorem term_nonneg (j : ℕ) : 0 ≤ term f j :=
  integral_nonneg_of_ae (gem_valid.mono fun _ hw => mul_nonneg (hw.mem j).1 (h.bounds _).1)

end Probe
end Ranked
