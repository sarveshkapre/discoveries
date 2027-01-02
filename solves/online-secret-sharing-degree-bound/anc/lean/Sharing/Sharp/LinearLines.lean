import Sharing.Lines.Privacy
import Sharing.Lines.Recovery

/-! # The ordinary copies are linear over the same field
-/
namespace Incidence
open Hyper Finset
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

open Ordinary
variable {h d : ℕ}
variable (t : F) (r u : Ordinary.Seed F n d h) (s q : Ordinary.Key F h)
  (z : Fin n → F) (T : Family n)

omit [NeZero n] in
theorem mix_proj (i : Fin n) (l : Fin h) :
    proj z (t • s + q) i l = t * proj z s i l + proj z q i l := by
  simp [proj]; ring

theorem mix_ticket (i : Fin n) (e : Edge n) (l : Fin h) :
    ticket T (t • r + u) i e l = t * ticket T r i e l + ticket T u i e l := rfl

theorem mix_left (e : Edge n) (l : Fin h) :
    leftSum T (t • r + u) e l = t * leftSum T r e l + leftSum T u e l := by
  simp only [leftSum,mix_ticket,sum_add_distrib,mul_sum]

theorem mix_anchor (i : Fin n) (l : Fin h) :
    anchor z T (t • s + q) (t • r + u) i l = t * anchor z T s r i l + anchor z T q u i l := by
  simp only [anchor,mix_proj,mix_left,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  split <;> ring

theorem mix_right (e : Edge n) (l : Fin h) :
    rightSum z T (t • s + q) (t • r + u) e l = t * rightSum z T s r e l + rightSum z T q u e l := by
  rw [rightSum,rightSum,rightSum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mix_ticket,mix_anchor]
  ring

theorem mix_symbol (v : Fin n) (p : Ordinary.Part n h) :
    symbol z T v (t • s + q) (t • r + u) p =
      t * symbol z T v s r p + symbol z T v q u p := by
  rcases p with l|⟨j,l⟩|⟨e,b,l⟩
  · simp [symbol,mix_proj]; ring
  · rfl
  cases b <;> simp [symbol,output,mix_left,mix_right,mix_proj] <;> ring

end
end Incidence
