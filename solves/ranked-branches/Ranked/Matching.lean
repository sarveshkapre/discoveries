import Ranked.Uniform
import Ranked.Lower

/-!
# Actual embeddings in uniform attachment trees

The sample space has n! parent arrays on n+1 vertices. The numerator
below counts ordered pairs for which no prefix-closed tree of the
specified size embeds, even with the roots prescribed. All auxiliary
ranks, split masses and sampled rays have disappeared from that fraction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace Ranked
open Parents

/-- A root-preserving copy of S in a parent array. -/
def Copy {n : ℕ} (p : Parents n) (S : Finset Address) : Prop :=
  ∃ e : Address → Vertex n, Set.InjOn e S ∧ e [] = 0 ∧
    ∀ (u : Address) (j : ℕ), u++[j] ∈ S →
      ∃ i : Fin n, e (u++[j]) = i.succ ∧ e u = prev p i

/-- In particular the unlabelled, unrooted common subtree has at
least the same number of vertices. -/
def Match {n : ℕ} (p q : Parents n) (x : ℝ) : Prop :=
  ∃ S : Finset Address, ClosedUp S ∧ x ≤ S.card ∧ Copy p S ∧ Copy q S

theorem trace_copy {n : ℕ} {p : Parents n} {b : Label p} {f : ℕ → Ray}
    (h : Trace p b f) {S : Finset Address} (sub : S ⊆ tree f (n+1)) : Copy p S := by
  let e := Function.invFun (address p b)
  have left : Function.LeftInverse e (address p b) :=
    Function.leftInverse_invFun (address_inj _ _)
  have right (u : Address) (hu : u ∈ S) : address p b (e u) = u := by
    have g := sub hu
    rw [← onto h] at g
    obtain ⟨v,_,rfl⟩ := mem_image.mp g
    exact congrArg _ (left _)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro u hu v hv p
    exact (right u hu).symm.trans ((congrArg _ p).trans (right v hv))
  · simpa only [address_zero] using left 0
  · intro u j hu
    have hv := right (u++[j]) hu
    rcases Fin.eq_zero_or_eq_succ (e (u++[j])) with t | ⟨i, t⟩
    · simp [t, address_zero] at hv
    · rw [t, address_succ] at hv
      have g := (strip_last hv).1
      exact ⟨i, t, (congrArg e g.symm).trans (left _)⟩

abbrev Pair (n : ℕ) := Parents n × Parents n

def failures (n : ℕ) (x : ℝ) : Finset (Pair n) := by
  classical
  exact univ.filter fun c => ¬ Match c.1 c.2 x

theorem failure_iff {n : ℕ} (c : Pair n) (x : ℝ) :
    c ∈ failures n x ↔ ¬ Match c.1 c.2 x := by
  classical
  simp [failures]

def fraction (n : ℕ) (x : ℝ) : ℝ :=
  ((failures n x).card : ℝ) / (Fintype.card (Pair n) : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Row}
    {Z : Array Ω} {F : Rays Ω} {n : ℕ}

def pairEvent (F : Rays Ω) (c : Pair n) : Set Ω :=
  (stream F 0 ⁻¹' event c.1) ∩ (stream F 1 ⁻¹' event c.2)

omit [MeasurableSpace Ω] in
theorem pair_separate {c b : Pair n} (h : c ≠ b) :
    Disjoint (pairEvent F c) (pairEvent F b) := by
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨e,f⟩ ⟨g,k⟩
  apply h
  exact Prod.ext (Classical.byContradiction fun t => Set.disjoint_left.mp (events_disjoint t) e g)
    (Classical.byContradiction fun t => Set.disjoint_left.mp (events_disjoint t) f k)

omit [MeasurableSpace Ω] in
theorem pair_copy {c : Pair n} {ω : Ω} (h : ω ∈ pairEvent F c) :
    Copy c.1 (common F (n+1) ω) ∧ Copy c.2 (common F (n+1) ω) := by
  obtain ⟨b, g⟩ := Set.mem_iUnion.mp h.1
  obtain ⟨a, k⟩ := Set.mem_iUnion.mp h.2
  exact ⟨trace_copy g inter_subset_left, trace_copy k inter_subset_right⟩

namespace Splits
variable [IsProbabilityMeasure μ] (A : Splits μ ν Z) (R : Routing μ Z F)
    (E : Ewens ν) (I : IndepFun (stream F 0) (stream F 1) μ)
include A R E I

theorem transfer (n : ℕ) :
    fraction n (((n+1:ℕ):ℝ)^target) ≤ μ.real (small F (n+1)) := by
  let x := ((n+1:ℕ):ℝ)^target
  have sub : (⋃ c ∈ failures n x, pairEvent F c) ⊆ small F (n+1) := by
    intro ω h
    obtain ⟨c, hc, e⟩ := Set.mem_iUnion₂.mp h
    exact lt_of_not_ge fun a => (failure_iff c x).mp hc
      ⟨_, common_closed F _ _, a, pair_copy e⟩
  have d : (↑(failures n x) : Set (Pair n)).PairwiseDisjoint (pairEvent F) :=
    fun _ _ _ _ ne => pair_separate ne
  have m (c : Pair n) : MeasurableSet (pairEvent F c) :=
    ((R.stream_meas 0) (event_meas c.1)).inter ((R.stream_meas 1) (event_meas c.2))
  have u (c : Pair n) :
      μ.real (pairEvent F c) = 1/(n.factorial:ℝ) * (1/(n.factorial:ℝ)) := by
    rw [measureReal_def, pairEvent, I.measure_inter_preimage_eq_mul _ _
      (event_meas _) (event_meas _), A.uniform R E, A.uniform R E, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  refine (le_of_eq ?_).trans (measureReal_mono sub)
  rw [measureReal_biUnion_finset d (fun c _ => m c)]
  simp only [u, sum_const, nsmul_eq_mul, fraction, Pair, Fintype.card_prod, parents_card,
    Nat.cast_mul, x, div_eq_mul_inv, mul_inv, one_mul]

/-- Exact finite uniform parent spaces. The only infinite model used
is a witness for the ordinary split, partition and ray laws. -/
theorem uniform_attachment :
    Tendsto (fun n : ℕ => fraction n (((n+1:ℕ):ℝ)^(23/25:ℝ))) atTop (𝓝 0) := by
  have h := (A.high_probability R).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => by unfold fraction; positivity) (fun n => A.transfer R E I n)

end Splits
end Ranked
