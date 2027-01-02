import Sharing.Model.Families
import Sharing.Lines.LineSplitting
import Mathlib.Algebra.Field.ZMod

/-! # Two incidence directions suffice regardless of edge size

A missing holder u has a prescribed projection A + z(u) B. Choose a second
coordinate y(u) for each missing holder so that the resulting two-vectors
sum to (A,B). We use the affine splitting lemma on the hidden set.
-/
namespace Slope
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

def offset (z : Fin n → F) (I : Edge n) (A B : F) (i : Fin n) :=
  if i ∈ I then 0 else A+z i*B

omit [NeZero n] in
theorem balance (inj : Function.Injective z) {I U : Edge n}
    (hu : u ∈ U) (miss : u ∉ I) (A B : F) :
    ∃ y : Fin n → F, (∀ i ∈ I, y i = 0) ∧
      (∑ i ∈ U, y i) = B ∧
      (∑ i ∈ U, z i * y i) = (∑ i ∈ U, offset z I A B i) - A := by
  have nonempty : (U \ I).Nonempty := ⟨u,mem_sdiff.mpr ⟨hu,miss⟩⟩
  obtain ⟨y,slopes,lines⟩ := OnlineSharing.split_affine inj nonempty A B
  let f (i : Fin n) := if i ∈ I then 0 else y i
  have drop (w : Fin n → F) :
      (∑ i ∈ U, if i ∈ I then 0 else w i) = ∑ i ∈ U \ I, w i := by
    rw [show U \ I = U.filter (fun i ↦ i ∉ I) by ext; simp, sum_filter]
    simp
  refine ⟨f,fun _ hi ↦ if_pos hi,(drop y).trans slopes,?_⟩
  -- Evaluate the identity at zero to obtain the required intercept.
  have intercept := lines 0
  simp only [zero_mul,add_zero,zero_sub,neg_mul,←sub_eq_add_neg,sum_sub_distrib] at intercept
  simp only [f,offset,mul_ite,mul_zero,drop]
  linear_combination -intercept

theorem projected (inj : Function.Injective z) {I : Edge n}
    (no : ¬wins T I) (he : e ∈ T) (hv : last e ∈ I) (A B : F) :
    ∃ f : Fin n → F, (∀ i ∈ I, f i = 0) ∧
      (∑ i ∈ prev e, f i) = A+z (last e)*B ∧
      (∑ i ∈ prev e, (f i - offset z I A B i)/(z (last e)-z i)) = B := by
  obtain ⟨u,hu,m⟩ := missing no he hv
  obtain ⟨y,a,b,c⟩ := balance inj hu m A B
  refine ⟨fun i ↦ offset z I A B i + (z (last e)-z i)*y i,?_,?_,?_⟩
  · intro i hi
    simp [offset,hi,a i hi]
  · simp only [sub_mul,sum_add_distrib,sum_sub_distrib,←mul_sum,b,c]
    ring
  · refine Eq.trans ?_ b
    apply sum_congr rfl
    intro i hi
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (inj.ne (in_prev.mp hi).2.ne'))]

end
end Slope
