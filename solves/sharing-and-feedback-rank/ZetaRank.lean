import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic

/-! Universal matrices indexed by absent raw input sets. -/

open scoped BigOperators Matrix
open Matrix Finset

namespace ZetaRank
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Columns index input words and rows index multilinear monomials. -/
def zeta (R : Type*) [Zero R] [One R] : Matrix (Finset ι) (Finset ι) R :=
  fun s a => if s ⊆ a then 1 else 0

def cubeMatrix {R : Type*} [AddCommMonoid R] (c : Finset ι → R) :
    Matrix (Finset ι) (Finset ι) R :=
  fun a b => ∑ s, if s ⊆ a ∩ b then c s else 0

theorem zeta_det (R : Type*) [CommRing R] : (zeta (ι := ι) R).det = 1 := by
  classical
  have ht : (zeta (ι := ι) R).BlockTriangular Finset.card := by
    intro i j h
    have hn : ¬ i ⊆ j := fun hij => (Nat.not_le_of_lt h) (Finset.card_le_card hij)
    simp [zeta, hn]
  rw [ht.det]
  apply Finset.prod_eq_one
  intro n _
  have hd : (zeta (ι := ι) R).toSquareBlock Finset.card n = 1 := by
    ext i j
    change (if i.val ⊆ j.val then (1 : R) else 0) = _
    by_cases h : i = j
    · subst j
      simp
    · have hs : ¬i.val ⊆ j.val := fun hs => h (Subtype.ext
          (Finset.eq_of_subset_of_card_le hs (le_of_eq (j.property.trans i.property.symm))))
      simp [hs, h]
  rw [hd, Matrix.det_one]

theorem factor {R : Type*} [CommRing R] (c : Finset ι → R) :
    cubeMatrix c = (zeta R)ᵀ * diagonal c * zeta R := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  unfold cubeMatrix
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases ha : s ⊆ a <;> by_cases hb : s ⊆ b <;>
    simp [zeta, Finset.subset_inter_iff, ha, hb]

theorem integral_congruence (c : Finset ι → ℤ) :
    ∃ V : Matrix (Finset ι) (Finset ι) ℤ,
      V.det = 1 ∧ cubeMatrix c = Vᵀ * diagonal c * V :=
  ⟨zeta ℤ, zeta_det ℤ, factor c⟩

theorem rank_coeff {K : Type*} [Field K] (c : Finset ι → K) :
    (cubeMatrix c).rank = Nat.card {s // c s ≠ 0} := by
  classical
  have h : (zeta (ι := ι) K).det ≠ 0 := by rw [zeta_det]; exact one_ne_zero
  rw [factor, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ h,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by simpa only [Matrix.det_transpose] using h),
      Matrix.rank_diagonal, Nat.card_eq_fintype_card]

/-- Outside characteristic zero, nonzero signed coefficients still have nonzero images. -/
theorem rank_over_every_field (K : Type*) [Field K] (c : Finset ι → ℤ)
    (hs : ∀ s, c s = 0 ∨ c s = 1 ∨ c s = -1) :
    (cubeMatrix (fun s => (c s : K))).rank = Nat.card {s // c s ≠ 0} := by
  rw [rank_coeff]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro s
  rcases hs s with h | h | h <;> simp [h]

theorem real_form_equivalent (c : Finset ι → ℝ) :
    (cubeMatrix c).toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ c) := by
  classical
  let V := zeta (ι := ι) ℝ
  have hu : IsUnit V := by
    apply (Matrix.isUnit_iff_isUnit_det V).2
    simp [V,zeta_det]
  let e := V.toLinearEquiv' hu.invertible
  refine ⟨{e with map_app' := ?_}⟩
  intro x
  rw [QuadraticMap.weightedSumSquares_apply]
  change (∑ i, c i • ((V *ᵥ x) i * (V *ᵥ x) i)) = _
  rw [factor]
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  change _ = x ⬝ᵥ (((Vᵀ * diagonal c) * V) *ᵥ x)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  simp only [smul_eq_mul]
  ring

theorem real_inertia (c : Finset ι → ℝ) :
    sigPos (cubeMatrix c).toQuadraticForm' = {s | 0 < c s}.ncard ∧
      sigNeg (cubeMatrix c).toQuadraticForm' = {s | c s < 0}.ncard :=
  ⟨QuadraticForm.sigPos_of_equiv_weightedSumSquares (real_form_equivalent c),
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares (real_form_equivalent c)⟩

theorem signed_inertia (c : Finset ι → ℤ)
    (hs : ∀ s, c s = 0 ∨ c s = 1 ∨ c s = -1) (h1 : ∑ s, c s = 1) :
    let M := cubeMatrix (fun s => (c s : ℝ))
    sigPos M.toQuadraticForm' = (M.rank + 1) / 2 ∧
      sigNeg M.toQuadraticForm' = (M.rank - 1) / 2 := by
  classical
  let P := Finset.univ.filter (fun s => 0 < c s)
  let N := Finset.univ.filter (fun s => c s < 0)
  let U := Finset.univ.filter (fun s => c s ≠ 0)
  have peq : {s | (0 : ℝ) < c s} = (↑P : Set (Finset ι)) := by
    ext s
    simp [P]
  have neq : {s | (c s : ℝ) < 0} = (↑N : Set (Finset ι)) := by
    ext s
    simp [N]
  have ueq : {s | c s ≠ 0} = (↑U : Set (Finset ι)) := by
    ext s
    simp [U]
  have hp := (real_inertia (fun s => (c s : ℝ))).1
  have hn := (real_inertia (fun s => (c s : ℝ))).2
  rw [peq,Set.ncard_coe_finset] at hp
  rw [neq,Set.ncard_coe_finset] at hn
  have hu := rank_over_every_field ℝ c hs
  change _ = Set.ncard {s | c s ≠ 0} at hu
  rw [ueq, Set.ncard_coe_finset] at hu
  have vals : ∀ s, c s =
      (if 0 < c s then (1 : ℤ) else 0) - (if c s < 0 then 1 else 0) := by
    intro s
    rcases hs s with h | h | h <;> norm_num [h]
  have balance : (P.card : ℤ) - N.card = 1 := by
    calc
      _ = ∑ s, ((if 0 < c s then (1 : ℤ) else 0) - (if c s < 0 then 1 else 0)) := by
        simp [P,N,Finset.sum_sub_distrib]
      _ = ∑ s, c s := Finset.sum_congr rfl (fun s _ => (vals s).symm)
      _ = 1 := h1
  have partition : P ∪ N = U := by
    ext s
    simp [P,N,U]
    omega
  have disj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro s sp sn
    simp [P,N] at sp sn
    omega
  have total := Finset.card_union_of_disjoint disj
  rw [partition] at total
  dsimp only
  rw [hp,hn,hu]
  omega

#print axioms integral_congruence
#print axioms rank_over_every_field
#print axioms signed_inertia

end
end ZetaRank
