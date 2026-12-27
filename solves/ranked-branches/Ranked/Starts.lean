import Ranked.Second

/-!
# Many attempts, at a fixed initial cost

Use the first L children of the root. For fixed L all their masses
are positive almost surely. The bound below is uniform in the number
of blocks. Thus L can be chosen before sending the tree size to infinity.
-/

noncomputable section
open MeasureTheory Finset
namespace Ranked

def attempts {Ω : Type*} (Z : Array Ω) (r d L l : ℕ) (ω : Ω) :=
  ∑ i : Fin L, brood Z r d l [i.val] ω

namespace Splits
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Row} {Z : Array Ω} (A : Splits μ ν Z)
include A

theorem attempts_mean (r d L l : ℕ) :
    (∫ ω, attempts Z r d L l ω ∂μ) = L * mean μ Z r d ^ l := by
  unfold attempts
  rw [integral_finsetSum]
  · simp [A.first]
  · intro i _
    exact bounded (A.brood_meas _ _ _ _) (width r^l)
      (Filter.Eventually.of_forall (brood_mem _ _ _ _ _))

theorem attempts_second {r d : ℕ} (hm : 1 < mean μ Z r d) (L l : ℕ) :
    (∫ ω, (attempts Z r d L l ω)^2 ∂μ) ≤
      L * (spread r (mean μ Z r d) * (mean μ Z r d ^ l)^2) + (L * mean μ Z r d ^ l)^2 := by
  let X := fun (i : Fin L) => brood Z r d l [i.val]
  have off (i j : Fin L) (h : i ≠ j) : (∫ ω, X i ω * X j ω ∂μ) ≤ (mean μ Z r d ^ l)^2 := by
    apply le_of_eq
    exact A.separate_starts _ _ _ (u := [i.val]) (v := [j.val]) rfl
      (fun e => h (Fin.ext (List.cons.inj e).1))
  have e := pair_bound X (fun i => A.brood_meas _ _ _ _)
    (fun i => brood_mem Z r d l [i.val]) (fun i => A.second hm l [i.val]) off
  simpa only [attempts, X, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow] using e

theorem small_attempts {r d L : ℕ} (hm : 1 < mean μ Z r d)
    (hL : 0 < L) (l : ℕ) :
    μ.real {ω | attempts Z r d L l ω < L * mean μ Z r d ^ l / 2} ≤
        4 * spread r (mean μ Z r d) / L := by
  have m : Measurable (attempts Z r d L l) :=
    Finset.measurable_sum univ fun i _ => A.brood_meas _ _ _ _
  have b (ω : Ω) : attempts Z r d L l ω ∈ Set.Icc 0 (L * width r ^ l) := by
    constructor
    · exact sum_nonneg fun _ _ => (brood_mem _ _ _ _ _ _).1
    · have e := sum_le_card_nsmul univ (fun i : Fin L => brood Z r d l [i.val] ω)
        (width r ^ l) (fun _ _ => (brood_mem _ _ _ _ _ _).2)
      simpa only [attempts, nsmul_eq_mul, card_univ, Fintype.card_fin] using e
  have p := zero_lt_one.trans hm
  have v : 0 < (L:ℝ)*mean μ Z r d ^ l := by positivity
  have c := chebyshev v m b (A.attempts_mean r d L l) (A.attempts_second hm L l)
  apply le_of_mul_le_mul_left _ (show 0 < ((L:ℝ)*mean μ Z r d ^ l/2)^2 by positivity)
  refine c.trans (le_of_eq ?_)
  field_simp
  norm_num

end Splits
end Ranked
