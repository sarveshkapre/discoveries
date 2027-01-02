import Sharing.Three.Linear

/-! # The complete linear encoder on a report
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

theorem mix_rest (e : Edge n) :
    rest z T (t • s + q) (t • r + u) e = t • rest z T s r e + rest z T q u e := by
  simp only [rest,Prod.snd_add,Prod.smul_snd,mix_give,smul_sub,smul_sum,sum_add_distrib]
  abel

theorem mix_dues (v : Fin n) :
    dues z T (t • s + q) (t • r + u) v = t * dues z T s r v + dues z T q u v := by
  unfold dues
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold fee
  split
  · simp only [mix_core,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  exact mix_mask _ _ _ _

theorem mix_packet (v : Fin n) :
    packet z T (t • s + q) (t • r + u) v = t • packet z T s r v + packet z T q u v := by
  unfold packet
  split
  · simp only [mix_dues,mix_rest,Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.smul_mk,
      Prod.mk_add_mk,mul_sub,add_sub_add_comm]
  rw [mix_core]
  rfl

theorem mix_send (v : Fin n) (p : Part n) :
    send z T (t • s + q) (t • r + u) v p = t * send z T s r v p + send z T q u v p := by
  rcases p with _|c|d|j
  · simp [send,mix_packet]
  · cases c <;> simp [send,mix_packet]
  · cases d <;> simp [send,mix_packet]
  exact mix_book _ _ _ _ _ _

abbrev Key (F : Type) (h : ℕ) := Ordinary.Key F h × ExtraKey F
abbrev Seed (F : Type) (n h : ℕ) := Ordinary.Seed F n 2 h × Tape F n
abbrev Packet (F : Type) (h : ℕ) (a : Report n) :=
  (Ordinary.positions a.1 a.2 2 h → F) × (places a.1 a.2 → F)

def encode {h : ℕ} (z : Fin n → F) (a : Report n) :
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
end Three
