import Ranked.Paintbox

/-!
# Forget the artificial ranks

There is a countable choice of distinct child labels at each of
finitely many vertices. Summing the probabilities of the disjoint
histories gives a product of Ewens probabilities, hence 1/n!.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace Ranked

/-- Distribute countable sums over a finite dependent product. -/
theorem product_sum {n : ℕ} (X : Fin n → Type) (g : ∀ i, X i → ℝ≥0∞) :
    (∑' a : ∀ i, X i, ∏ i, g i (a i)) = ∏ i, ∑' x, g i x := by
  induction n with
  | zero =>
    rw [tsum_eq_single (fun i => Fin.elim0 i)]
    · simp
    · intro a h
      exact False.elim (h (funext fun i => Fin.elim0 i))
  | succ n ih =>
    rw [← (Fin.consEquiv X).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ih (fun i => X i.succ) (fun i => g i.succ)]

namespace Parents
variable {n : ℕ}

def event (p : Parents n) : Set (ℕ → Ray) := ⋃ b : Label p, {f | Trace p b f}

theorem event_meas (p : Parents n) : MeasurableSet (event p) := by
  have := labels_countable p
  exact MeasurableSet.iUnion fun b => trace_meas p b

theorem events_disjoint {p q : Parents n} (h : p ≠ q) : Disjoint (event p) (event q) := by
  apply Set.disjoint_left.mpr
  intro f hf hg
  obtain ⟨_, a⟩ := Set.mem_iUnion.mp hf
  obtain ⟨_, b⟩ := Set.mem_iUnion.mp hg
  exact h (same_parents a b)

end Parents

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Row} {Z : Array Ω}
    {F : Rays Ω} {n : ℕ}

theorem Routing.stream_meas (R : Routing μ Z F) (a : Host) : Measurable (stream F a) :=
  measurable_pi_iff.mpr fun _ => R.meas _ _

namespace Splits
variable (A : Splits μ ν Z) (R : Routing μ Z F)
open Parents
include A

theorem integrate_paths (t : Host) (p : Parents n) (b : Label p) :
    (∫ ω, ∏ v, weight Z t (address p b v) ω ∂μ) =
       ∏ v, paint_mean ν (counts p v) (b v) := by
  let key := fun v => (t,address p b v)
  let f := fun v => paint (counts p v) (b v)
  have m (v) : Measurable (f v) := paint_meas _ _
  have i : Function.Injective key := fun _ _ h => address_inj _ _ (congrArg Prod.snd h)
  have h := (iIndepFun.precomp i A.independent).comp f m
  have j (v) := ((m v).comp (A.meas (key v))).aestronglyMeasurable (μ := μ)
  refine Eq.trans ?_ ((h.integral_fun_prod_eq_prod_integral j).trans ?_)
  · apply integral_congr_ae
    filter_upwards [A.bounds] with ω hw
    exact factor_weight p b t fun v => (hw _ _ v).1
  · exact prod_congr rfl fun v _ => (A.law (key v)).integral_comp
      (m v).aestronglyMeasurable

include R

theorem trace_probability [IsProbabilityMeasure μ] (t : Host) (p : Parents n) (b : Label p) :
    μ (stream F t ⁻¹' {f | Trace p b f}) =
      ∏ v, ENNReal.ofReal (paint_mean ν (counts p v) (b v)) := by
  have m := (R.stream_meas t) (trace_meas p b)
  have e : (stream F t ⁻¹' {f | Trace p b f}) =
      {w | runs (plan p b) (n+1) (stream F t w)} :=
    Set.ext fun _ => (from_plan p b _).symm
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← integral_indicator_one m,
    e, A.cylinder R t (plan p b) (n+1) 1 measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)]
  simp only [Pi.one_apply, one_mul, ← Fin.prod_univ_eq_prod_range]
  have k (i : Vertex n) : plan p b i.val = address p b i := dif_pos i.isLt
  simp only [k]
  rw [A.integrate_paths, ENNReal.ofReal_prod_of_nonneg (fun _ _ => paint_nonneg A.deletion _ _)]

/-- The finite law is exactly that of independent uniform parent choices. -/
theorem uniform [IsProbabilityMeasure μ] (E : Ewens ν) (t : Host) (p : Parents n) :
    μ (stream F t ⁻¹' event p) = ENNReal.ofReal (1/(n.factorial:ℝ)) := by
  have := labels_countable p
  rw [event, Set.preimage_iUnion, measure_iUnion]
  · simp_rw [A.trace_probability R t p]
    rw [product_sum (fun v => Kids p v ↪ ℕ)
      (fun v b => ENNReal.ofReal (paint_mean ν (counts p v) b))]
    have g (v) := E (counts p v) (fun _ => size_pos _ _)
    simp_rw [g]
    rw [← ENNReal.ofReal_prod_of_nonneg, partition_product]
    intro v _
    unfold partitionWeight
    positivity
  · intro a b h
    exact Set.disjoint_left.mpr fun _ u v => h (same_labels u v)
  · exact fun b => (R.stream_meas t) (trace_meas p b)

end Splits
end Ranked
