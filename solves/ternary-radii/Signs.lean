import FreeCore
namespace Ternary.Quad.Radii.Walsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


structure Board (I : Type) [Fintype I] where
  e : I
  h : I → I → ℚ
  sign : ∀ i j, h i j = 1 ∨ h i j = -1
  top : ∀ j, h e j = 1
  both : ∀ i j, h i j = h j i
  orth : ∀ i j, (∑ t, h i t * h j t) =
    if i = j then (Fintype.card I : ℚ) else 0

def seed : Board Unit where
  e := ()
  h := fun _ _ => 1
  sign := by simp
  top := by simp
  both := by simp
  orth := by simp

def grow {I : Type} [Fintype I] (B : Board I) : Board (Bool × I) where
  e := (false,B.e)
  h := fun x y => if x.1 && y.1 then -(B.h x.2 y.2) else B.h x.2 y.2
  sign := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> rcases B.sign i j with h|h <;> simp [h]
  top := by simp [B.top]
  both := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> simp [B.both j i]
  orth := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases a <;> cases b <;>
      simp [neg_mul,mul_neg,sum_neg_distrib,B.orth,Fintype.card_prod] <;>
      split <;> ring

abbrev G := Bool × Bool × Bool × Bool × Bool × Bool × Unit
def W : Board G := grow (grow (grow (grow (grow (grow seed)))))
lemma order : Fintype.card G = 64 := by simp [G,Fintype.card_prod]
lemma orth (i j : G) : (∑ t, W.h i t * W.h j t) = if i = j then 64 else 0 := by
  rw [W.orth,order]
  norm_num

lemma row_sum (i : G) : (∑ j, W.h i j) = if i = W.e then 64 else 0 := by
  simpa only [W.top,mul_one] using orth i W.e

def coeff (f : G → ℚ) (i : G) := ∑ j, W.h i j * f j

lemma parseval (f : G → ℚ) :
    ∑ i, (coeff f i)^2 = 64 * ∑ j, (f j)^2 := by
  have e (i : G) : (coeff f i)^2 = ∑ j, ∑ k, W.h j i * W.h k i * (f j * f k) := by
    rw [pow_two,coeff,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [W.both j i,W.both k i]
    ring
  simp only [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [←sum_mul,orth,ite_mul,zero_mul,pow_two]
  rw [sum_eq_single j]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

lemma trivial (f : G → ℚ) (h : ∀ i, coeff f i = 0) (j : G) : f j = 0 := by
  have e := parseval f
  simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at e
  have g := single_le_sum (s := univ) (f := fun x => (f x)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith

lemma spike (f : G → ℚ) (h : ∀ j, (f j)^2 = 1) (he : |coeff f W.e| < 8)
    (hall : ∀ i, |coeff f i| ≤ 8) : False := by
  have gt : ∑ i, (coeff f i)^2 < ∑ _i : G, (64:ℚ) := by
    apply sum_lt_sum
    · intro i _
      nlinarith [abs_le.mp (hall i)]
    · exact ⟨W.e,mem_univ _,by nlinarith [abs_lt.mp he]⟩
  rw [parseval] at gt
  norm_num [h,sum_const,card_univ,order] at gt

#print axioms spike

end
end Ternary.Quad.Radii.Walsh
