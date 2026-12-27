import Ranked.Forest

/-!
# One path at a time

For an individual word, taking the s-th moment multiplies the
one-rank coefficients. Different words in a tree are allowed to
share all but the last step. Only the two hosts must be independent
when squaring the expectation.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace Ranked

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Row} {Z : Array Ω}

namespace Splits
variable (A : Splits μ ν Z)
include A

omit A [MeasurableSpace Ω] in
theorem at_root (a : Host) (v : Address) (j : ℕ) :
    Measurable[field Z {(a,v)}] (fun ω => Z (a,v) ω j) :=
  (measurable_pi_apply j).comp (read (Set.mem_singleton (a,v)))

theorem root_independent (a : Host) (v : Address) (j : ℕ) (w : Address) :
    IndepFun (fun ω => Z (a,v) ω j) (mass Z a (v++[j]) w) μ := by
  apply A.separate (at_root a v j) (in_cone _ _ _)
  refine Set.disjoint_singleton_left.mpr ?_
  intro h
  have l : (v++[j]).length ≤ v.length := List.IsPrefix.length_le h
  simp at l

theorem distinct (v w : Address) :
    IndepFun (mass Z 0 v w) (mass Z 1 v w) μ := by
  let S (a : Host) := {x : Key | x.1 = a}
  refine A.separate (S := S 0) (T := S 1)
    (local_mass _ _ _ (fun _ _ _ => rfl)) (local_mass _ _ _ (fun _ _ _ => rfl)) ?_
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact (zero_ne_one (α := Host)) (Eq.trans (Eq.symm hi) hj)

variable [IsProbabilityMeasure μ]

/-- A path of prescribed ranks has the same law at every start. -/
theorem same_path (a b : Host) (v u w : Address) :
    IdentDistrib (mass Z a v w) (mass Z b u w) μ μ := by
  induction w generalizing v u with
  | nil => exact IdentDistrib.refl measurable_const.aemeasurable
  | cons j w ih =>
    have h := ((A.law (a,v)).identDistrib (A.law (b,u))).comp (measurable_pi_apply j)
    have d := h.prodMk (ih (v++[j]) (u++[j])) (A.root_independent a v j w)
        (A.root_independent b u j w)
    exact d.comp (u := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop)

theorem path_discount (a : Host) (v w : Address) :
    (∫ ω, mass Z a v w ω ^ order ∂μ) = (w.map (coeff ν)).prod := by
  induction w generalizing v with
  | nil => simp [mass]
  | cons j w ih =>
    let X := fun ω => Z (a,v) ω j
    let Y := mass Z a (v++[j]) w
    have hm := (continuous_rpow_const order_pos.le).measurable
    have mx : Measurable X := (measurable_pi_apply j).comp (A.meas _)
    have my : Measurable Y := A.measurable_mass _ _ _
    have d := (A.root_independent a v j w).comp hm hm
    have eq : (fun ω => mass Z a v (j::w) ω ^ order) =ᵐ[μ]
        fun ω => X ω ^ order * Y ω ^ order := by
      filter_upwards [A.support, A.bounds] with ω h g
      exact mul_rpow (h _ _).1.le (g _ _ _).1.le
    have l : (∫ ω, X ω ^ order ∂μ) = coeff ν j :=
      (A.law (a,v)).integral_comp (f := fun z => z j ^ order)
        (hm.comp (measurable_pi_apply _)).aestronglyMeasurable
    have e : (∫ ω, X ω ^ order * Y ω ^ order ∂μ) =
        (∫ ω, X ω ^ order ∂μ) * (∫ ω, Y ω ^ order ∂μ) :=
      d.integral_fun_mul_eq_mul_integral (hm.comp mx).aestronglyMeasurable
        (hm.comp my).aestronglyMeasurable
    rw [integral_congr_ae eq, e, l, show (∫ ω, Y ω ^ order ∂μ) = _ from ih (v++[j]),
      List.map_cons, List.prod_cons]

theorem word_discount (a : Host) (v : Address) {r : ℕ} (w : Word r) :
    (∫ ω, mass Z a v (word w) ω ^ order ∂μ) = ∏ i, coeff ν (w i) := by
  rw [A.path_discount, word, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Sum of squared first moments at any finite height. -/
theorem generation (r : ℕ) :
    (∑ w : Word r, (∫ ω, mass Z 0 [] (word w) ω ^ order ∂μ)^2) = gain ν ^ r := by
  have h := Fintype.prod_sum (fun (_i : Fin r) (j : Width) => (coeff ν j)^2)
  simp only [prod_const, card_univ, Fintype.card_fin, Finset.prod_pow] at h
  simp only [A.word_discount]
  exact h.symm

end Splits
end Ranked
