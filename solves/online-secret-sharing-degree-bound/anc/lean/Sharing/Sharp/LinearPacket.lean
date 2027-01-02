import Sharing.Sharp.LinearBase
import Sharing.Sharp.LinearLines
import Sharing.Sharp.History
import Sharing.Linear.Uniform

/-! # Every transmitted field element is linear
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {h : ℕ}
theorem mix_pair (t : F) (r u : Seeds F n) (s q : Plane F) (z : Fin n → F)
    (T : Family n) (v : Fin n) :
    pair z T (t • s + q) (t • r + u) v = t • pair z T s r v + pair z T q u v := by
  unfold pair
  split
  · exact mix_base _ _ _ _ _ _ _ _
  split
  · split <;> simp only [mix_projected,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,mul_zero,add_zero]
  split
  · exact mix_residual _ _ _ _ _ _ _ _
  simp

theorem mix_send (t : F) (r u : Seeds F n) (s q : Plane F) (z : Fin n → F)
    (T : Family n) (v : Fin n) (p : Part n) :
    send z T (t • s + q) (t • r + u) v p =
      t * send z T s r v p + send z T q u v p := by
  rcases p with b|_|j
  · cases b <;> simp [send,mix_pair]
  · exact mix_joint _ _ _ _ _ _ _ _
  exact mix_slot _ _ _ _ _ _

abbrev Key (F : Type) (h : ℕ) := Ordinary.Key F h × Plane F
abbrev Seed (F : Type) (n h : ℕ) := Ordinary.Seed F n 2 h × Seeds F n
abbrev Packet (F : Type) (h : ℕ) (a : Report n) :=
  (Ordinary.positions a.1 a.2 2 h → F) × (places a.1 a.2 → F)

def encode (z : Fin n → F) (a : Report n) :
    (Key F h × Seed F n h) →ₗ[F] Packet F h a :=
  OnlineLinear.ofMix (fun x ↦
    (fun i ↦ Ordinary.symbol z a.1 a.2 x.1.1 x.2.1 i.val,
     fun i ↦ send z a.1 x.1.2 x.2.2 a.2 i.val)) (by
      intro t x y
      apply Prod.ext
      · funext i
        exact mix_symbol t x.2.1 y.2.1 x.1.1 y.1.1 z a.1 a.2 i.val
      funext i
      exact mix_send t x.2.2 y.2.2 x.1.2 y.1.2 z a.1 a.2 i.val)

end
end Incidence
