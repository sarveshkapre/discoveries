import Sharing.Three.History

/-! # Linearity of the scalar and plane coordinates
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable (t : F) (r u : Tape F n) (s q : ExtraKey F) (z : Fin n → F) (T : Family n)

theorem mix_book (i j : Fin n) :
    book T (t • r + u) i j = t * book T r i j + book T u i j := by
  unfold book
  split <;> rfl

omit [NeZero n] in
theorem mix_mask (p : Edge n) : mask (t • r + u) p = t * mask r p + mask u p := by
  unfold mask
  split
  · rfl
  simp

theorem mix_inside (e : Edge n) : inside T (t • r + u) e = t • inside T r e + inside T u e := by
  simp only [inside,mix_mask,sum_add_distrib,Prod.smul_mk,Prod.mk_add_mk,
    smul_eq_mul,mul_sum,smul_zero,add_zero]

theorem mix_spare (i : Fin n) :
    spare T (t • r + u) i = t * spare T r i + spare T u i := by
  unfold spare
  split
  · exact mix_book _ _ _ _ _ _
  rfl

theorem mix_tilt (i : Fin n) :
    tilt T (t • r + u) i = t * tilt T r i + tilt T u i := by
  unfold tilt
  split
  · split <;> exact mix_book _ _ _ _ _ _
  rfl

theorem mix_entry (e : Edge n) (i : Fin n) :
    entry z T (t • r + u) e i (t • s + q) = t • entry z T r e i s + entry z T u e i q := by
  simp only [entry,mix_spare,mix_tilt,Prod.smul_mk,Prod.mk_add_mk,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  apply Prod.ext
  · unfold rate
    split <;> rfl
  simp only [vector,smul_add,smul_comm (scale T e F) t]
  split
  · rw [add_smul,mul_smul,add_add_add_comm]
  simp

theorem mix_core (i : Fin n) :
    core z T (t • s + q) (t • r + u) i = t • core z T s r i + core z T q u i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases c : building T i
    case neg =>
      rw [core.eq_def z T _ _ i,core.eq_def z T s r i,core.eq_def z T q u i,
        dif_neg c,dif_neg c,dif_neg c]
      rfl
    rw [balance c,balance c,balance c,mix_inside,smul_sub,smul_sub,smul_sum,
      ←add_sub_add_comm,←add_sub_add_comm,←sum_add_distrib]
    apply congrArg₂ (· - ·) _ rfl
    apply congrArg (t • s + q - ·)
    refine sum_congr rfl fun j m ↦ ?_
    rw [give,ih _ (previous c m),mix_entry]
    rfl

theorem mix_give (e : Edge n) (i : Fin n) :
    give z T (t • s + q) (t • r + u) e i = t • give z T s r e i + give z T q u e i := by
  rw [give,mix_core,mix_entry]
  rfl

end
end Three
