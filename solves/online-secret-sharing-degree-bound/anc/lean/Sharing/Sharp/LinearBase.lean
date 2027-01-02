import Sharing.Sharp.LinearPads
import Sharing.Sharp.Dealer

/-! # Linear dependence of residuals on the key and tape
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable (t : F) (r u : Seeds F n) (s q : Plane F) (z : Fin n → F) (T : Family n)

theorem mix_bonus (e : Edge n) (i : Fin n) :
    bonus z T (t • r + u) e i = t • bonus z T r e i + bonus z T u e i := by
  unfold bonus
  split
  · rw [mix_slot,add_smul,mul_smul]
  simp

theorem mix_base (i : Fin n) :
    base z T (t • s + q) (t • r + u) i = t • base z T s r i + base z T q u i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases l : Links T i
    case neg =>
      rw [base.eq_def z T _ _ i,base.eq_def z T s r i,base.eq_def z T q u i,
        dif_neg l,dif_neg l,dif_neg l]
      rfl
    rw [first_sum l,first_sum l,first_sum l,smul_sub,smul_sum,←add_sub_add_comm,←sum_add_distrib]
    apply congrArg (t • s + q - ·)
    apply sum_congr rfl
    intro j m
    rw [ih j (Extra.earlier l m),mix_bonus,smul_add,add_add_add_comm]

theorem mix_residual (e : Edge n) :
    residual z T (t • s + q) (t • r + u) e =
      t • residual z T s r e + residual z T q u e := by
  simp only [residual,mix_base,mix_bonus,mix_interior,sum_add_distrib,smul_sub,smul_add,smul_sum]
  abel

theorem mix_along (c : F) :
    along c (t • s + q) = t * along c s + along c q := by
  simp only [along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem mix_projected (e : Edge n) :
    projected z T (t • s + q) (t • r + u) e =
      t * projected z T s r e + projected z T q u e := by
  rw [projected,mix_residual,mix_along]
  rfl

theorem mix_joint (v : Fin n) :
    joint z T (t • s + q) (t • r + u) v = t * joint z T s r v + joint z T q u v := by
  simp only [joint,mix_base,mix_outer,Prod.fst_add,Prod.smul_fst,smul_eq_mul,
    sum_add_distrib,mul_sub,mul_sum]
  abel

end
end Incidence
