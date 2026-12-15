import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Probability accounting for restricted randomized-verifier reductions

This file proves finite scalar/expectation inequalities used by the reductions.
It does not define cryptographic oracle algorithms or prove their security.
The connection between each algorithm and its acceptance masses is explicit in
the accompanying research note. No new axioms or unproved declarations occur.
-/

open scoped BigOperators

namespace MerkleROM.ReductionAccounting

theorem product_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (i : ι) :
    (∏ j, a j) ≤ a i := by
  have hrest : (∏ j ∈ Finset.univ.erase i, a j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => ha0 j) (fun j _ => ha1 j)
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)]
  simpa using mul_le_mul_of_nonneg_left hrest (ha0 i)

/-- The indicator of any threshold completeness failure is paid for by the
original joint failure probability, with no union-bound factor. -/
theorem threshold_completeness_pointwise {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ) (α : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    (1 - α) * (if ∃ i, a i < α then (1 : ℝ) else 0) ≤ 1 - ∏ i, a i := by
  classical
  by_cases hbad : ∃ i, a i < α
  · simp only [if_pos hbad, mul_one]
    obtain ⟨i, hi⟩ := hbad
    have hprod := product_le_factor a ha0 ha1 i
    linarith
  · simp only [if_neg hbad, mul_zero]
    have hprod : (∏ i, a i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => ha0 i) (fun i _ => ha1 i)
    linarith

/-- Independent verification gives the product `a*b`. Both threshold-passing
openings therefore contribute at least `α^2`. -/
theorem threshold_binding_pointwise {α a b : ℝ}
    (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α ^ 2 * (if α ≤ a ∧ α ≤ b then (1 : ℝ) else 0) ≤ a * b := by
  classical
  by_cases hgood : α ≤ a ∧ α ≤ b
  · simp only [if_pos hgood, mul_one]
    have h := mul_le_mul hgood.1 hgood.2 hα ha
    simpa [pow_two] using h
  · simp only [if_neg hgood, mul_zero]
    exact mul_nonneg ha hb

/-- A pointwise reduction loss transfers to any nonnegative finite weighting.
Normalization is unnecessary for this purely linear inequality. -/
theorem finite_error_transfer {Ω : Type*} [Fintype Ω]
    (p d loss : Ω → ℝ) (c ε : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hc : 0 < c)
    (hpoint : ∀ z, c * d z ≤ loss z)
    (hloss : ∑ z, p z * loss z ≤ ε) :
    (∑ z, p z * d z) ≤ ε / c := by
  have hsum : c * (∑ z, p z * d z) ≤ ε := by
    calc
      c * (∑ z, p z * d z) = ∑ z, c * (p z * d z) := Finset.mul_sum ..
      _ ≤ ∑ z, p z * loss z := by
        apply Finset.sum_le_sum
        intro z _
        have h := mul_le_mul_of_nonneg_left (hpoint z) (hp z)
        simpa [mul_left_comm, mul_comm, mul_assoc] using h
      _ ≤ ε := hloss
  apply (le_div_iff₀ hc).2
  simpa [mul_comm] using hsum

theorem threshold_completeness_transfer {Ω ι : Type*} [Fintype Ω]
    [Fintype ι] [DecidableEq ι] (p : Ω → ℝ) (a : Ω → ι → ℝ) (α ε : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hα : α < 1)
    (ha0 : ∀ z i, 0 ≤ a z i) (ha1 : ∀ z i, a z i ≤ 1)
    (hloss : ∑ z, p z * (1 - ∏ i, a z i) ≤ ε) :
    (∑ z, p z * (if ∃ i, a z i < α then (1 : ℝ) else 0)) ≤ ε / (1 - α) := by
  classical
  exact finite_error_transfer p _ _ (1 - α) ε hp (by linarith)
    (fun z => threshold_completeness_pointwise (a z) α (ha0 z) (ha1 z)) hloss

theorem threshold_binding_transfer {Ω : Type*} [Fintype Ω]
    (p a b : Ω → ℝ) (α β : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hα : 0 < α)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hbind : ∑ z, p z * (a z * b z) ≤ β) :
    (∑ z, p z * (if α ≤ a z ∧ α ≤ b z then (1 : ℝ) else 0)) ≤ β / α ^ 2 := by
  classical
  exact finite_error_transfer p _ _ (α ^ 2) β hp (sq_pos_of_pos hα)
    (fun z => threshold_binding_pointwise hα.le (ha z) (hb z)) hbind

noncomputable def acceptanceMass {R : Type*} [Fintype R]
    (μ : R → ℝ) (accepts : R → Prop) : ℝ := by
  classical
  exact ∑ r, if accepts r then μ r else 0

/-- Moving independently sampled verification tapes into the honest opening
preserves its exact joint acceptance probability. -/
theorem sampled_tapes_joint_acceptance {ι R : Type*} [Fintype ι] [Fintype R]
    [DecidableEq ι] (μ : R → ℝ) (accepts : ι → R → Prop)
    [∀ i, DecidablePred (accepts i)] :
    (∑ tapes : ι → R, if ∀ i, accepts i (tapes i)
      then (∏ i, μ (tapes i)) else 0) =
      ∏ i, acceptanceMass μ (accepts i) := by
  classical
  unfold acceptanceMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro tapes _
  by_cases hall : ∀ i, accepts i (tapes i)
  · simp [hall]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    rw [if_neg hall]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem acceptanceMass_nonneg {R : Type*} [Fintype R]
    (μ : R → ℝ) (accepts : R → Prop) (hμ : ∀ r, 0 ≤ μ r) :
    0 ≤ acceptanceMass μ accepts := by
  classical
  unfold acceptanceMass
  exact Finset.sum_nonneg (fun r _ => by split_ifs <;> simp [hμ r])

/-- An accepting tape contributes its whole atom to the acceptance probability. -/
theorem accepted_atom_le_mass {R : Type*} [Fintype R]
    (μ : R → ℝ) (accepts : R → Prop) (hμ : ∀ r, 0 ≤ μ r)
    (r : R) (hr : accepts r) :
    μ r ≤ acceptanceMass μ accepts := by
  classical
  unfold acceptanceMass
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun s => if accepts s then μ s else 0)
    (fun s _ => by split_ifs <;> simp [hμ s]) (Finset.mem_univ r)
  simpa [hr] using h

/-- Two supplied accepting tapes with atom mass at least `m` give independent
verification success at least `m^2`, even if the tapes differ. -/
theorem finite_tape_binding_loss {R : Type*} [Fintype R]
    (μ : R → ℝ) (accepts₀ accepts₁ : R → Prop) (m : ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (hm : 0 ≤ m)
    (r₀ r₁ : R) (hr₀ : accepts₀ r₀) (hr₁ : accepts₁ r₁)
    (hm₀ : m ≤ μ r₀) (hm₁ : m ≤ μ r₁) :
    m ^ 2 ≤ acceptanceMass μ accepts₀ * acceptanceMass μ accepts₁ := by
  have h₀ := hm₀.trans (accepted_atom_le_mass μ accepts₀ hμ r₀ hr₀)
  have h₁ := hm₁.trans (accepted_atom_le_mass μ accepts₁ hμ r₁ hr₁)
  have h := mul_le_mul h₀ h₁ hm (acceptanceMass_nonneg μ accepts₀ hμ)
  simpa [pow_two] using h

end MerkleROM.ReductionAccounting
