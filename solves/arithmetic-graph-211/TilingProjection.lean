import Mathlib

/-! A full packing with r translates projects bijectively onto a prime
    cyclic factor when the prime does not divide r. -/
namespace TilingProjection

noncomputable section
open AddMonoidAlgebra

variable {p r : ℕ} [Fact p.Prime]
abbrev R (p : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod p)
def atom (i : ZMod p) : R p := single i 1

theorem invertible (b : Fin r → ZMod p) (hr : ¬ p ∣ r) :
    IsUnit ((∑ i, atom (b i)) ^ p) := by
  classical
  let charP : CharP (R p) p := charP_of_injective_ringHom
    (singleZeroRingHom (R := ZMod p) (M := ZMod p)).injective p
  let expP : ExpChar (R p) p := .prime (Fact.out : p.Prime)
  have each (i : Fin r) : frobenius (R p) p (atom (b i)) = 1 := by
    rw [frobenius_def, atom, single_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        one_pow, AddMonoidAlgebra.one_def]
  rw [← frobenius_def, map_sum]
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have ok : (r : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hr
  have h := (isUnit_iff_ne_zero.mpr ok).map (singleZeroRingHom (M := ZMod p))
  rw [map_natCast] at h
  exact h

theorem cancel (b : Fin r → ZMod p) (hr : ¬ p ∣ r) {a c : R p}
    (h : a * ∑ i, atom (b i) = c * ∑ i, atom (b i)) : a = c := by
  let B := ∑ i, atom (b i)
  have step : a * B = c * B := h
  apply (invertible b hr).mul_right_cancel
  change a * B ^ p = c * B ^ p
  have power : B ^ p = B * B ^ (p-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.Prime.pos (Fact.out : p.Prime))]
  rw [power, ← mul_assoc, step, mul_assoc]

theorem projects (a : Fin p → ZMod p) (b : Fin r → ZMod p) (hr : ¬ p ∣ r)
    (tile : (Fin p × Fin r) ≃ (ZMod p × Fin r))
    (h : ∀ z, (tile z).1 = a z.1 + b z.2) : Function.Bijective a := by
  classical
  have total : (∑ i, atom (a i)) * ∑ j, atom (b j) =
      (∑ x : ZMod p, atom x) * ∑ j, atom (b j) := by
    have part (j : Fin r) : (∑ x : ZMod p, atom (x + b j)) = ∑ x : ZMod p, atom x :=
      Equiv.sum_comp (Equiv.addRight (b j)) atom
    have all := Equiv.sum_comp tile (fun z => atom z.1)
    simp only [h, Fintype.sum_prod_type] at all
    simp only [Finset.sum_mul, Finset.mul_sum, atom, single_mul_single, one_mul] at *
    conv_lhs => rw [Finset.sum_comm]
    rw [all]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (part j).symm
  have equal := cancel b hr total
  apply (Fintype.bijective_iff_surjective_and_card a).mpr
  refine ⟨?_, by simp [ZMod.card]⟩
  intro x
  by_contra none
  have ne : ∀ i, a i ≠ x := fun i hi => none ⟨i,hi⟩
  have atCoefficient := congrArg (fun v : R p => v.coeff x) equal
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, atom, Finsupp.single_apply,
    ne] at atCoefficient

#print axioms projects
end
end TilingProjection
