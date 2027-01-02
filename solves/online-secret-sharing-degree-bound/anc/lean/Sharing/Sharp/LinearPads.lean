import Sharing.Sharp.Padding

/-! # Linearity of every scalar pad and both kinds of sums
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable (t : F) (r u : Seeds F n)

theorem mix_slot (T : Family n) (i j : Fin n) :
    slot T (t • r + u) i j = t * slot T r i j + slot T u i j := by
  unfold slot
  split <;> rfl

theorem mix_pad (T : Family n) (A B p : Edge n) :
    pad T (t • r + u) A B p = t * pad T r A B p + pad T u A B p := mix_slot t r u T _ _

theorem mix_outer (T : Family n) (v : Fin n) :
    outer T (t • r + u) v = t * outer T r v + outer T u v := by
  simp only [outer,mix_pad,sum_add_distrib,mul_sum]

theorem mix_interior (T : Family n) (e : Edge n) :
    interior T (t • r + u) e = t • interior T r e + interior T u e := by
  simp only [interior,mix_pad,add_smul,sum_add_distrib,smul_sum,mul_smul]

end
end Incidence
