import Limit
import Mathlib.Tactic.Module

/-! Direct evaluation of a centered sign on a total-sum slice. The proof
integrates one share at a time, including the exceptional rank drop. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] {F : G → G}
variable {K : Type*} [Field K] [Module K G]

/-- Expansion of a homogeneous quadratic under a line translation. -/
def QuadraticOver (K : Type*) [Field K] [Module K G] (F : G → G) : Prop :=
  ∀ (c : K) (x s : G), F (x - c • s) =
    F x - c • (F x + F s - F (s-x)) + c^2 • F s

/-- Eigenfunction condition for every nonzero scalar. -/
def Scaled (K : Type*) [Field K] [Module K G] (F : G → G) (g : G → ℝ) (r : ℝ) : Prop :=
  ∀ (c : K), c ≠ 0 → ∀ u, (av fun x => g (u + c • F x)) = (1/r)*g u

omit [Fintype G] in
lemma complete_square (hq : QuadraticOver K F) {a : K} (ha : a ≠ 0) (hb : a+1 ≠ 0)
    (x s : G) :
    F x + a⁻¹ • F (s-x) =
      (a+1)⁻¹ • F s + ((a+1)/a) • F (x - (a+1)⁻¹ • s) := by
  rw [hq]
  match_scalars <;> field_simp <;> ring

omit [Fintype G] in
lemma balanced_difference (h : Planar F) {s : G} (hs : s ≠ 0) :
    Function.Bijective (fun x => F x - F (s-x)) := by
  have hn (x : G) : F (-x) = F x := by
    have he := h.pair 0 x
    simp [h.zero] at he
    exact he
  convert (h.diff s hs).comp (Equiv.subRight s).bijective using 1
  ext x
  change _ = F (x-s+s) - F (x-s)
  rw [sub_add_cancel]
  rw [← hn (s-x), neg_sub]

/-- At k free entries, the index rank is k except when k+1 vanishes.
The exceptional slice is supported only at total zero after centering. -/
theorem rank_formula (h : Planar F) (hq : QuadraticOver K F) {g : G → ℝ}
    {r : ℝ} (hc : (Fintype.card G : ℝ) = r^2)
    (he : Scaled K F g r) (hg : av g = 0) (n : ℕ) (s u : G) :
    table F g n s u = if (n:K)+1 = 0 then
      (if s = 0 then (1/r)^(n-1) * g u else 0)
    else (1/r)^n * g (u + ((n:K)+1)⁻¹ • F s) := by
  induction n generalizing s u with
  | zero => simp
  | succ n ih =>
    rw [table_step, Nat.cast_succ]
    simp_rw [ih]
    by_cases ha : (n:K)+1 = 0
    · have hn : n ≠ 0 := by rintro rfl; simp at ha
      have eq (x : G) :
          (if s-x = 0 then (1/r)^(n-1) * g (u + F x) else 0) =
          if s = x then (1/r)^(n-1) * g (u + F s) else 0 := by
        by_cases e : s = x <;> simp [sub_eq_zero, e]
      simp only [ha, zero_add, one_ne_zero, ↓reduceIte, inv_one, one_smul, eq,
        av, Fintype.sum_ite_eq, hc]
      rw [show n+1 = n-1+2 by omega, pow_add]
      ring
    · simp only [ite_eq_right ha]
      by_cases hb : (n:K)+1+1 = 0
      · have hv : (n:K)+1 = -1 := eq_neg_of_add_eq_zero_left hb
        rw [ite_eq_left hb, av_mul]
        simp only [hv, inv_neg, inv_one, neg_smul, one_smul, ← sub_eq_add_neg,
          add_sub_assoc]
        by_cases hs : s = 0
        · have hn (x : G) : F (-x) = F x := by
            simpa [h.zero] using h.pair 0 x
          simp [hs, hn]
        · let e := Equiv.ofBijective _ (balanced_difference h hs)
          rw [ite_eq_right hs]
          have hz : (av fun x => g (u + (F x - F (s-x)))) = 0 :=
            (av_equiv (e.trans (Equiv.addLeft u)) g).trans hg
          simp [hz]
      · rw [ite_eq_right hb, av_mul]
        have hm := he (((n:K)+1+1)/((n:K)+1)) (div_ne_zero hb ha)
          (u + ((n:K)+1+1)⁻¹ • F s)
        rw [← av_equiv (Equiv.subRight (((n:K)+1+1)⁻¹ • s))] at hm
        simp only [add_assoc, complete_square hq ha hb]
        rw [pow_succ, mul_assoc]
        exact congrArg ((1/r)^n * ·) (by simp only [add_assoc] at hm ⊢; exact hm)

end WeakPrivacy.Square
