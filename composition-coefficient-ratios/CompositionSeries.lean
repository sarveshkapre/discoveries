module

public import CompositionBounds

@[expose] public section

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

abbrev Series := PowerSeries ℝ

theorem steps_subst (p q : ℝ) : HasSubst (steps p q) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [steps, ← coeff_zero_eq_constantCoeff, coeff_monomial]

def geom (r : ℝ) : Series := mk fun n => r^n

theorem geom_spec (r : ℝ) : geom r * (1-C r*X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub,
    show geom r * (C r*X) = C r*(X*geom r) by ac_rfl,
    coeff_C_mul]
  cases n with
  | zero => simp [geom, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, geom, coeff_mk, coeff_mk, coeff_one,
      if_neg (by omega), pow_succ]
    ring

theorem coeff_subst_steps (B : Series) (p q : ℝ) (n L : ℕ)
    (hL : n/2+1 ≤ L) :
    coeff n (B.subst (steps p q)) = ∑ k ∈ range L, coeff k B * weight p q k n := by
  rw [coeff_subst' (steps_subst p q)]
  simp only [smul_eq_mul, coeff_steps_pow]
  rw [finsum_eq_finsetSum_of_support_subset (s := range L)]
  intro k hk
  change k ∈ range L
  by_contra! h
  have hd := Nat.le_of_not_gt (fun hl => h (mem_range.mpr hl))
  exact hk (by
    change coeff k B * weight p q k n = 0
    rw [weight_zero_left (by omega), mul_zero])

theorem coeff_geom_subst (B : Series) (r p q : ℝ) (n : ℕ) :
    coeff n (geom r * B.subst (steps p q)) =
      ∑ j ∈ range (n+1), r^j * ∑ k ∈ range (n/2+1), coeff k B * weight p q k (n-j) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geom, coeff_mk]
  exact sum_congr rfl fun j _ => by
    rw [coeff_subst_steps B p q (n-j) (n/2+1) (by omega)]

theorem recurrence_of_series {B : Series} {r p q : ℝ}
    (h0 : constantCoeff B = 1) (he : (1-C r*X)*B = B.subst (steps p q)) :
    Recurrence r p q (fun n => coeff n B) := by
  refine ⟨by simpa only [coeff_zero_eq_constantCoeff] using h0, ?_⟩
  intro n _
  have hb : B = geom r * B.subst (steps p q) := by
    rw [← he, ← mul_assoc, geom_spec, one_mul]
  conv_lhs => rw [hb]
  exact coeff_geom_subst B r p q n

private def coefficients (r p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ j ∈ range (n+2), r^j *
      ∑ k : Fin ((n+1)/2+1), coefficients r p q k * weight p q k (n+1-j)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private theorem coefficients_recurrence (r p q : ℝ) :
    Recurrence r p q (coefficients r p q) := by
  refine ⟨by rw [coefficients], ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [coefficients]
    apply sum_congr rfl
    intro j _
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ => coefficients r p q k * weight p q k (n+1-j)) ((n+1)/2+1)

theorem existsUnique_series (r p q : ℝ) :
    ∃! B : Series, constantCoeff B = 1 ∧ (1-C r*X)*B = B.subst (steps p q) := by
  let B : Series := mk (coefficients r p q)
  have hcoeff (n : ℕ) : coeff n B = coefficients r p q n := coeff_mk _ _
  have hrec := coefficients_recurrence r p q
  have h0 : constantCoeff B = 1 := by rw [← coeff_zero_eq_constantCoeff, hcoeff, hrec.first]
  have hB : B = geom r * B.subst (steps p q) := by
    ext n
    rw [coeff_geom_subst]
    cases n with
    | zero => simp [hcoeff, weight, binomial]
    | succ n =>
      simp only [hcoeff]
      exact hrec.equation (n+1) (by omega)
  refine ⟨B, ⟨h0, ?_⟩, ?_⟩
  · calc
      _ = ((1-C r*X)*geom r) * B.subst (steps p q) := by
        rw [mul_assoc, ← hB]
      _ = _ := by rw [mul_comm (1-C r*X), geom_spec, one_mul]
  · intro A hA
    have hrec' := recurrence_of_series hA.1 hA.2
    ext n
    rw [hcoeff]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hrec'.first, hrec.first]
      | succ n =>
        rw [hrec'.equation (n+1) (by omega), hrec.equation (n+1) (by omega)]
        apply sum_congr rfl
        intro j _
        congr 1
        apply sum_congr rfl
        intro k hk
        have hkn : k < n+1 := by have := mem_range.mp hk; omega
        rw [ih k hkn]

theorem existsUnique_original_series (α β : ℝ) :
    ∃! A : Series, constantCoeff A = 1 ∧ (1-X)*A = A.subst (steps α β) := by
  simpa only [map_one, one_mul] using existsUnique_series 1 α β

private theorem rescale_steps (r α β : ℝ) :
    rescale r (steps α β) = r • steps (α*r) (β*r^2) := by
  ext n
  rw [coeff_rescale, map_smul]
  simp only [steps, map_add, coeff_monomial, smul_eq_mul]
  split_ifs with h h' <;> first | omega | subst n <;> ring | ring

private theorem rescale_subst_steps (A : Series) (r α β : ℝ) :
    rescale r (A.subst (steps α β)) = (rescale r A).subst (steps (α*r) (β*r^2)) := by
  rw [rescale_eq_subst, rescale_eq_subst r A, subst_comp_subst_apply (steps_subst α β)
    (HasSubst.smul_X' r), subst_comp_subst_apply (HasSubst.smul_X' r)
    (steps_subst (α*r) (β*r^2)), ← rescale_eq_subst, rescale_steps,
    subst_smul (steps_subst (α*r) (β*r^2)), subst_X (steps_subst (α*r) (β*r^2))]

theorem normalized_recurrence {A : Series} {r α β : ℝ} (h0 : constantCoeff A = 1)
    (he : (1-X)*A=A.subst (steps α β)) :
    Recurrence r (α*r) (β*r^2) (fun n => r^n*coeff n A) := by
  have hz : constantCoeff (rescale r A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, h0]
  have h := congrArg (rescale r) he
  simp only [map_mul, map_sub, map_one, rescale_X] at h
  rw [rescale_subst_steps] at h
  have hrec := recurrence_of_series hz h
  have heq : (fun n => coeff n (rescale r A)) = (fun n => r^n*coeff n A) :=
    funext fun n => coeff_rescale A r n
  rwa [heq] at hrec

end
end CompositionRatios
