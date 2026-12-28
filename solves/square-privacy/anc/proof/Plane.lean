import Sufficient
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

/-! An explicit field plane. The rule accepts a prescribed half of the
nonzero second-coordinate values, rounded up to (r+1)/2. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical
variable {K : Type} [Field K]

/-- Squaring in the basis 1,i, with i² = d. -/
def plane (d : K) (x : K × K) : K × K := (x.1^2 + d*x.2^2, 2*x.1*x.2)

lemma plane_quad (d : K) : QuadraticOver K (plane d) := by
  intro c x s
  ext <;> simp [plane, smul_eq_mul] <;> ring

lemma determinant {d : K} (hd : ¬IsSquare d) {a : K × K} (ha : a ≠ 0) :
    a.1^2 - d*a.2^2 ≠ 0 := by
  intro h
  by_cases hy : a.2 = 0
  · apply ha
    ext
    · simpa [hy] using h
    · exact hy
  · apply hd
    rw [isSquare_iff_exists_sq]
    exact ⟨a.1/a.2, by rw [div_pow, eq_div_iff (pow_ne_zero _ hy)]; linear_combination -h⟩

variable [Fintype K]

lemma plane_planar {d : K} (hd : ¬IsSquare d) (h₂ : (2:K) ≠ 0) :
    Planar (plane d) := by
  refine ⟨by simp [plane], ?_, ?_, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y he => ?_,rfl⟩
    have h : (2:K) • x = (2:K) • y := by simpa [two_smul] using he
    exact (smul_right_injective _ h₂) h
  · intro x y
    ext <;> simp [plane] <;> ring
  · intro a ha
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y he => ?_,rfl⟩
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [plane, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hy
    have ne := mul_ne_zero h₂ (determinant hd ha)
    ext
    · apply mul_left_cancel₀ ne
      linear_combination a.1 * hx - d*a.2 * hy
    · apply mul_left_cancel₀ ne
      linear_combination a.1 * hy - a.2 * hx

lemma stripe_mean (B : Finset K) (hB : 2 * B.card = Fintype.card K + 1) :
    av (fun x => sign (decide (x ∈ B))) = 1 / Fintype.card K := by
  have h : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have e (x : K) : sign (decide (x ∈ B)) = 2 * (if x ∈ B then (1:ℝ) else 0) - 1 := by
    by_cases hx : x ∈ B <;> norm_num [sign,hx]
  unfold av
  simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hc : 2 * (B.card : ℝ) = Fintype.card K + 1 := by exact_mod_cast hB
  rw [hc, add_sub_cancel_left]

lemma stripe_eigen (d : K) (h₂ : (2:K) ≠ 0) (g : K → ℝ) (hg : av g = 0) :
    Scaled K (plane d) (fun x => g x.2) (Fintype.card K) := by
  intro c hc u
  rw [av_prod]
  have eq (a : K) :
      (av fun b : K => g ((u + c • plane d (a,b)).2)) =
      if a = 0 then g u.2 else 0 := by
    by_cases ha : a = 0
    · simp [ha, plane]
    · let e := (Equiv.mulLeft₀ (c*(2*a)) (mul_ne_zero hc (mul_ne_zero h₂ ha))).trans
        (Equiv.addLeft u.2)
      rw [ite_eq_right ha, ← hg, ← av_equiv e g]
      refine av_congr fun b => congrArg g ?_
      change u.2 + c * (2*a*b) = u.2 + c*(2*a)*b
      ring
  simp_rw [eq]
  rw [av, Fintype.sum_ite_eq']
  ring

/-- A concrete rule over a field of the given cardinality. -/
theorem plane_exists (h₂ : (2:K) ≠ 0) (hp : ringChar K ≠ 2)
    (ho : Odd (Fintype.card K)) (hr : 3 ≤ Fintype.card K) :
    ∃ (d : K) (B : Finset K), ¬IsSquare d ∧ 0 ∉ B ∧ 2*B.card = Fintype.card K+1 ∧
      Planar (plane d) ∧ QuadraticOver K (plane d) ∧
      ∀ k, PrivateAt (plane d) (fun x => sign (decide (x.2 ∈ B))) k
        (optimum (Fintype.card K)) := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare hp
  have ht : (Fintype.card K+1)/2 ≤ (univ.erase (0:K)).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨B,hsub,hcard⟩ := exists_subset_card_eq ht
  have hz : 0 ∉ B := fun h => (mem_erase.mp (hsub h)).1 rfl
  have hb : 2*B.card = Fintype.card K+1 := by rw [Nat.odd_iff] at ho; omega
  refine ⟨d,B,hd,hz,hb,plane_planar hd h₂,plane_quad d,?_⟩
  let g := fun x => sign (decide (x ∈ B))
  have hm : av g = 1 / Fintype.card K := stripe_mean B hb
  have he : av (fun x => g x - 1/Fintype.card K) = 0 := by
    rw [av_sub,av_const,hm,sub_self]
  apply sufficient (plane_planar hd h₂) (plane_quad d) h₂ (by exact_mod_cast hr)
    (by rw [Fintype.card_prod, Nat.cast_mul, sq])
  · intro x
    by_cases hx : x.2 ∈ B <;> simp [sign,hx]
  · rw [av_prod]
    exact (av_const (U := K) (av g)).trans hm
  · exact stripe_eigen d h₂ _ he
  · simp [sign, hz]

end WeakPrivacy.Square
