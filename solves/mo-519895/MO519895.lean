import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A simultaneous congruence obstruction in dimension three

[Tim Leach's revised MathOverflow question](https://mathoverflow.net/questions/519895).
Two real symmetric, invertible matrices with the same three simple eigenvalues
need not admit a common congruence giving each a repeated nonzero eigenvalue.
-/

open Matrix Module Module.End Polynomial

namespace SimultaneousCongruence

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ

/-- The two forms differ only in the sign of the last off-diagonal pair. -/
def form (c : ℝ) : Mat := !![0, 0, 3; 0, 2, c; 3, c, -4]

theorem symmetric (c : ℝ) : (form c).IsSymm := by
  unfold IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem invertible (c : ℝ) : IsUnit (form c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [form, det_fin_three, Matrix.cons_val_two, vecHead, vecTail]

/-- The eigenvalues are −6, 1 and 3. In particular the two positive
eigenvalues are distinct before the change of coordinates. -/
theorem characteristic {c : ℝ} (hc : c = -2 ∨ c = 2) :
    (form c).charpoly = (X + 6) * (X - 1) * (X - 3) := by
  rcases hc with rfl | rfl <;>
    simp +decide [Matrix.charpoly, det_fin_three, charmatrix, form, Matrix.diagonal,
      Matrix.cons_val_two, vecHead, vecTail, map_ofNat] <;> ring

/-- Algebraic multiplicity, allowing even the triple-root case. -/
def Repeated (A : Mat) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ 2 ≤ A.charpoly.rootMultiplicity r

private theorem eigenspace_bound {A : Mat} (ha : A.IsSymm) {r : ℝ}
    (hr : 2 ≤ A.charpoly.rootMultiplicity r) :
    2 ≤ finrank ℝ (eigenspace A.toEuclideanLin r) := by
  have hs := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr ha)
  rw [← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_eq]
  have h : A.toEuclideanLin.charpoly = A.charpoly :=
    Matrix.charpoly_toLin A (PiLp.basisFun 2 ℝ (Fin 3))
  rwa [h]

private theorem common_vector {A B : Mat} (ha : A.IsSymm) (hb : B.IsSymm)
    {r s : ℝ} (hr : 2 ≤ A.charpoly.rootMultiplicity r)
    (hs : 2 ≤ B.charpoly.rootMultiplicity s) :
    ∃ v : Vec, v ≠ 0 ∧ A *ᵥ v = r • v ∧ B *ᵥ v = s • v := by
  let U := eigenspace A.toEuclideanLin r
  let V := eigenspace B.toEuclideanLin s
  have hU : 2 ≤ finrank ℝ U := eigenspace_bound ha hr
  have hV : 2 ≤ finrank ℝ V := eigenspace_bound hb hs
  have h : U ⊓ V ≠ ⊥ := by
    intro e
    have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [e, finrank_bot] at dim
    have bound := (U ⊔ V).finrank_le
    rw [finrank_euclideanSpace_fin] at bound
    omega
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hv
  refine ⟨v.ofLp, fun e => hv₀ (WithLp.ofLp_injective 2 e), ?_, ?_⟩
  · exact congrArg WithLp.ofLp (mem_eigenspace_iff.mp h₁)
  · exact congrArg WithLp.ofLp (mem_eigenspace_iff.mp h₂)

private theorem form_mul (c : ℝ) (x : Vec) :
    form c *ᵥ x =
      ![3 * x 2, 2 * x 1 + c * x 2, 3 * x 0 + c * x 1 - 4 * x 2] := by
  ext i
  fin_cases i <;> simp [form, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    vecHead, vecTail]
  ring

/-- Every nonzero solution of the pencil equation lies on the first
coordinate axis, where the first quadratic form vanishes. -/
private theorem isotropic {x : Vec} {r s : ℝ} (hr : r ≠ 0)
    (h : r • (form 2 *ᵥ x) = s • (form (-2) *ᵥ x)) :
    x ⬝ᵥ form (-2) *ᵥ x = 0 := by
  rw [form_mul, form_mul] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [Matrix.cons_val_two, vecHead, vecTail] at h₀ h₁ h₂
  have hx : x 2 = 0 ∧ x 1 = 0 := by
    by_cases e : r = s
    · subst s
      have eq₁ := mul_left_cancel₀ hr h₁
      have eq₂ := mul_left_cancel₀ hr h₂
      constructor <;> linarith
    · have hx₂ := h₀.resolve_left e
      simp [hx₂, e] at h₁
      exact ⟨hx₂, h₁⟩
  rw [form_mul]
  simp [dotProduct, Fin.sum_univ_three, hx.1, hx.2]

private theorem symmetric_congruence (M : Mat) (c : ℝ) :
    (Mᵀ * form c * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (symmetric c).eq,
    Matrix.mul_assoc]

/-- No real invertible congruence gives both matrices even one
nonzero eigenvalue each of algebraic multiplicity at least two.
The two eigenvalues are allowed to differ. -/
theorem obstruction (M : Mat) (hM : IsUnit M) :
    ¬ (Repeated (Mᵀ * form (-2) * M) ∧ Repeated (Mᵀ * form 2 * M)) := by
  rintro ⟨⟨r, hr, ha⟩, ⟨s, _, hb⟩⟩
  obtain ⟨v, hv, hA, hB⟩ :=
    common_vector (symmetric_congruence M (-2)) (symmetric_congruence M 2) ha hb
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hA hB
  have pencil : r • (form 2 *ᵥ M *ᵥ v) = s • (form (-2) *ᵥ M *ᵥ v) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_transpose M).mpr hM)
    rw [mulVec_smul, mulVec_smul, hA, hB, smul_comm]
  have vanish := isotropic hr pencil
  have om : v ⬝ᵥ Mᵀ *ᵥ form (-2) *ᵥ M *ᵥ v = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose]
    exact vanish
  rw [hA, dotProduct_smul, smul_eq_mul] at om
  exact hv (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp om).resolve_left hr))

end SimultaneousCongruence
