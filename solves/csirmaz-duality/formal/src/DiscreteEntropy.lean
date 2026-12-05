import ShannonFinite
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Discrete probability laws with possibly countable support. Truncating
the joint law on increasing finite sets of rows approximates each finite
marginal entropy whenever the marginal entropy is finite. -/
namespace CsirmazAudit
open Finset Real Filter Topology
open scoped Classical

structure DiscreteLaw (R : Type) where
  mass : R → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : HasSum mass 1

noncomputable def dmargin {R X : Type} (f : R → X) (p : R → ℝ) (x : X) : ℝ :=
  ∑' r, if f r = x then p r else 0

theorem dmargin_summable {R X : Type} (p : DiscreteLaw R) (f : R → X) (x : X) :
    Summable (fun r ↦ if f r = x then p.mass r else 0) :=
  p.total.summable.of_nonneg_of_le (fun r ↦ by split <;> simp [p.nonneg])
    (fun r ↦ by split <;> simp [p.nonneg])

noncomputable def dmargin_push {R X : Type} (p : DiscreteLaw R) (f : R → X) :
    DiscreteLaw X := by
  refine ⟨dmargin f p.mass, fun x ↦ tsum_nonneg (fun r ↦ by split <;> simp [p.nonneg]), ?_⟩
  have eq (x : X) : (∑' b : ↑(f ⁻¹' {x} : Set R), p.mass b.val) = dmargin f p.mass x := by
    have e : Function.support (fun r ↦ if f r = x then p.mass r else 0) ⊆
        Set.range (Subtype.val : (f ⁻¹' {x} : Set R) → R) := by
      intro r hr
      have m : f r = x := by
        by_contra no
        exact hr (if_neg no)
      exact ⟨⟨r,m⟩,rfl⟩
    calc
      _ = ∑' b : ↑(f ⁻¹' {x} : Set R), if f b.val = x then p.mass b.val else 0 := by
        exact tsum_congr (fun b ↦ (if_pos b.property).symm)
      _ = _ := Subtype.val_injective.tsum_eq e
  simpa only [eq] using p.total.tsum_fiberwise f

theorem DiscreteLaw.mass_le_one {R : Type} (p : DiscreteLaw R) (r : R) : p.mass r ≤ 1 := by
  have h := p.total.summable.sum_le_tsum {r} (fun x _ ↦ p.nonneg x)
  simpa [p.total.tsum_eq] using h

noncomputable def discreteEntropy {X : Type} (p : X → ℝ) : ℝ :=
  ∑' x, negMulLog (p x)

structure DiscreteObservations (P : Type) where
  Row : Type
  law : DiscreteLaw Row
  Alphabet : P → Type
  coordinate : (i : P) → Row → Alphabet i

def DiscreteObservations.view {P : Type} (D : DiscreteObservations P) (S : Finset P) (x : D.Row)
    (i : S) : D.Alphabet i.val := D.coordinate i.val x

noncomputable def DiscreteObservations.profile {P : Type} (D : DiscreteObservations P)
    (S : Finset P) : ℝ := discreteEntropy (dmargin (D.view S) D.law.mass)

def DiscreteObservations.finiteEntropy {P : Type} (D : DiscreteObservations P) : Prop :=
  ∀ S : Finset P, Summable (fun x ↦ negMulLog (dmargin (D.view S) D.law.mass x))

noncomputable def keptMass {R : Type} (p : DiscreteLaw R) (F : Finset R) : ℝ :=
  ∑ r ∈ F, p.mass r

noncomputable def keptMargin {R X : Type} (f : R → X) (p : DiscreteLaw R) (F : Finset R)
    (x : X) : ℝ := ∑ r ∈ F, if f r = x then p.mass r else 0

private theorem kept_nonneg {R X : Type} (f : R → X) (p : DiscreteLaw R) (F : Finset R)
    (x : X) : 0 ≤ keptMargin f p F x :=
  Finset.sum_nonneg (fun r _ ↦ by split <;> simp [p.nonneg])

private theorem kept_le {R X : Type} (f : R → X) (p : DiscreteLaw R) (F : Finset R)
    (x : X) : keptMargin f p F x ≤ dmargin f p.mass x :=
  (dmargin_summable p f x).sum_le_tsum F (fun r _ ↦ by split <;> simp [p.nonneg])

private theorem negMulLog_bound {x y : ℝ} (nx : 0 ≤ x) (xy : x ≤ y) (yone : y ≤ 1) :
    |negMulLog x| ≤ negMulLog y + y := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg nx (xy.trans yone))]
  by_cases eq : y = 0
  · have ex : x = 0 := le_antisymm (xy.trans_eq eq) nx
    simp [eq,ex]
  · have yp : 0 < y := lt_of_le_of_ne (nx.trans xy) (Ne.symm eq)
    let t := x / y
    have tn : 0 ≤ t := div_nonneg nx yp.le
    have t1 : t ≤ 1 := (div_le_one₀ yp).mpr xy
    have pr : y * t = x := mul_div_cancel₀ _ eq
    have a := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self tn) yp.le
    have yφ := Real.negMulLog_nonneg yp.le yone
    have b := mul_le_mul_of_nonneg_right t1 yφ
    rw [← pr, Real.negMulLog_mul]
    nlinarith

theorem kept_entropy_limit {R X : Type} (p : DiscreteLaw R) (f : R → X)
    (fin : Summable (fun y ↦ negMulLog (dmargin f p.mass y))) :
    Tendsto (fun F : Finset R ↦ discreteEntropy (keptMargin f p F)) atTop
      (𝓝 (discreteEntropy (dmargin f p.mass))) := by
  let q := dmargin_push p f
  have b : Summable (fun y ↦ negMulLog (q.mass y) + q.mass y) := fin.add q.total.summable
  apply tendsto_tsum_of_dominated_convergence b
  · intro y
    have l : Tendsto (fun F : Finset R ↦ keptMargin f p F y) atTop (𝓝 (q.mass y)) :=
      (dmargin_summable p f y).hasSum
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp l
  · apply Filter.Eventually.of_forall
    intro F y
    exact negMulLog_bound (kept_nonneg f p F y) (kept_le f p F y) (q.mass_le_one y)

private noncomputable abbrev DiscreteObservations.truncatePositive {P : Type}
    (D : DiscreteObservations P) (F : Finset D.Row) (pos : 0 < keptMass D.law F) : ObservationLaw P where
  Row := F
  finiteRow := inferInstance
  law := ⟨fun x ↦ D.law.mass x.val / keptMass D.law F,
    fun x ↦ div_nonneg (D.law.nonneg x.val) pos.le, by
      rw [← Finset.sum_div]
      change (∑ r ∈ F.attach, D.law.mass r.val) / keptMass D.law F = 1
      rw [Finset.sum_attach]
      exact div_self pos.ne'⟩
  Alphabet i := Set.range (fun x : F ↦ D.coordinate i x.val)
  finiteAlphabet _ := Fintype.ofFinite _
  eqAlphabet _ := Classical.decEq _
  coordinate i x := ⟨D.coordinate i x.val, Set.mem_range_self x⟩

noncomputable def DiscreteObservations.truncate {P : Type} (D : DiscreteObservations P)
    (F : Finset D.Row) : ObservationLaw P :=
  if pos : 0 < keptMass D.law F then D.truncatePositive F pos else constantObservations P

private theorem finite_profile_tsum {P : Type} [DecidableEq P]
    (D : ObservationLaw P) (S : Finset P) :
    D.profile S = ∑' v, negMulLog (margin (D.restrict S) D.law.prob v) := by
  rw [tsum_fintype]
  rfl

set_option maxHeartbeats 1000000 in
private theorem truncate_formula {P : Type} [DecidableEq P] (D : DiscreteObservations P)
    (F : Finset D.Row) (pos : 0 < keptMass D.law F) (S : Finset P) :
    (D.truncate F).profile S =
      discreteEntropy (keptMargin (D.view S) D.law F) / keptMass D.law F +
        log (keptMass D.law F) := by
  rw [DiscreteObservations.truncate,dif_pos pos]
  let E := D.truncatePositive F pos
  let e : ((i : S) → E.Alphabet i.val) ↪ ((i : S) → D.Alphabet i.val) :=
    ⟨fun x i ↦ (x i).val, fun x y eq ↦ funext fun i ↦ Subtype.ext (congrFun eq i)⟩
  let q := keptMass D.law F
  let type := (i : S) → E.Alphabet i.val
  let decideView : DecidableEq type := fun a b ↦
    @Fintype.decidablePiFintype S (fun i ↦ E.Alphabet i.val)
      (fun i ↦ E.eqAlphabet i.val) (Finset.Subtype.fintype S) a b
  let p := @margin E.Row type E.finiteRow decideView (E.restrict S) E.law.prob
  have unit : (∑ v, p v) = 1 :=
    (@margin_total E.Row type E.finiteRow inferInstance decideView _ _).trans E.law.total
  have atom (v : (i : S) → E.Alphabet i.val) : keptMargin (D.view S) D.law F (e v) = q * p v := by
    unfold keptMargin p margin
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.sum_attach F]
    rw [Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro r _
    have eq : D.view S r.val = e v ↔ E.restrict S r = v := by
      change e (E.restrict S r) = e v ↔ _
      exact e.injective.eq_iff
    by_cases same : E.restrict S r = v
    · rw [if_pos same, if_pos (eq.mpr same)]
      exact (mul_div_cancel₀ _ pos.ne').symm
    · rw [if_neg same, if_neg (fun h ↦ same (eq.mp h)), mul_zero]
  have outside (v : (i : S) → D.Alphabet i.val) (h : v ∉ Set.range e) :
      keptMargin (D.view S) D.law F v = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply if_neg
    intro eq
    exact h ⟨E.restrict S ⟨r,hr⟩,eq⟩
  have push : (∑' v : (i : S) → E.Alphabet i.val,
        negMulLog (keptMargin (D.view S) D.law F (e v))) =
      discreteEntropy (keptMargin (D.view S) D.law F) := by
    unfold discreteEntropy
    apply e.injective.tsum_eq (f := fun v ↦ negMulLog (keptMargin (D.view S) D.law F v))
    intro v m
    by_contra h
    exact m (by simp [outside _ h])
  have he : E.profile S = ∑' v, negMulLog (p v) := finite_profile_tsum E S
  have scale : (∑' v, negMulLog (q * p v)) = negMulLog q + q * (∑' v, negMulLog (p v)) := by
    simp only [tsum_fintype, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, unit, one_mul]
  change E.profile S = discreteEntropy (keptMargin (D.view S) D.law F) / q + log q
  rw [he, ← push]
  simp only [atom]
  change (∑' v : type, negMulLog (p v)) = (∑' v : type, negMulLog (q * p v)) / q + log q
  rw [scale, show negMulLog q = -q * log q by rfl]
  have qnz : q ≠ 0 := pos.ne'
  field_simp [qnz]
  ring

theorem DiscreteObservations.truncate_limit {P : Type} [DecidableEq P] (D : DiscreteObservations P)
    (fin : D.finiteEntropy) (S : Finset P) :
    Tendsto (fun F ↦ (D.truncate F).profile S) atTop (𝓝 (D.profile S)) := by
  have mass : Tendsto (keptMass D.law) atTop (𝓝 1) := D.law.total
  have positive := (tendsto_order.mp mass).1 0 zero_lt_one
  have hl := (kept_entropy_limit D.law (D.view S) (fin S)).div mass one_ne_zero
  have lg := (Real.continuousAt_log one_ne_zero).tendsto.comp mass
  have sum := hl.add lg
  rw [div_one, log_one, add_zero] at sum
  apply sum.congr'
  filter_upwards [positive] with F weight
  exact (truncate_formula D F weight S).symm

#print axioms DiscreteObservations.truncate_limit
end CsirmazAudit
