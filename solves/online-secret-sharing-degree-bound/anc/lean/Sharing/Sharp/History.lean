import Sharing.Sharp.Reports

/-! # The actual packets depend only on the reported prefix
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem known (T : Family n) (v : Fin n) : places (past T v) v = places T v := by
  simp only [places,seen_live T (le_refl v),seen_thin T (le_refl v)]

theorem seen_residual (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n)
    (l : last e ≤ v) : residual z (past T v) s r e = residual z T s r e := by
  by_cases a : Early (last e)
  case neg => rw [full_report l a]
  have eq (U : Family n) : interior U r e = 0 := by simp [interior,internal,Short,a]
  rw [residual,residual,eq,eq]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [seen_base T z s r ((in_prev.mp hi).2.le.trans l),seen_bonus T z r l]

theorem seen_projection (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n)
    (l : last e ≤ v) : projected z (past T v) s r e = projected z T s r e := by
  simp only [projected,slope,Extra.seen_first T l,seen_residual T z s r l]

theorem seen_pair (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n)
    (v : Fin n) : pair z (past T v) s r v = pair z T s r v := by
  have u := le_refl v
  have m : second (past T v) v = second T v := by simp only [second,Extra.seen_first T u,seen T u]
  have a : Sink (past T v) v ↔ Sink T v := by simp only [Sink,seen T u]
  simp only [pair,seen_live T u,seen_base T z s r u,seen_thin T u,a,
    Extra.seen_first T u,m,seen T u]
  split
  · rfl
  split
  · next t =>
    rw [seen_projection T z s r (advancing (Thin.head t)).le]
    split
    · next b => rw [seen_projection T z s r (advancing (two le_rfl b).2.1).le]
    rfl
  split
  · next ne =>
    have k : first T v ∈ back T v := selected ne
    rw [seen_residual T z s r (advancing k).le]
  rfl

theorem seen_joint (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n)
    (t : Thin T v) : joint z (past T v) s r v = joint z T s r v := by
  have u := le_refl v
  have l : left (past T v) v = left T v := by simp only [left,Extra.seen_first T u]
  have k : Sink (past T v) v ↔ Sink T v := by simp only [Sink,seen T u]
  have b : right (past T v) v = right T v := by
    rcases t with c|c
    · simp only [right,k,if_pos c,second,Extra.seen_first T u,seen T u]
    rw [terminal c.1.1]
  have m : across (past T v) v = across T v := by simp only [across,l,b,k]
  simp only [joint,common,outer,grid,pad,l,b,m]
  apply congrArg₂ (· - ·)
  · apply congrArg (s.1 - ·)
    apply sum_congr rfl
    intro i hi
    have f : Future T v i := ⟨_,t.head,(mem_inter.mp hi).1⟩
    rw [seen_base T z s r f.lt.le]
  apply sum_congr rfl
  intro p hp
  have f : Future T v (address (left T v) (across T v) p).1 := ⟨_,t.head,(addressed hp).1⟩
  exact seen_slot T r f.lt.le _

theorem history (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n) (v : Fin n)
    (p : Part n) (m : p ∈ places T v) :
    send z (past T v) s r v p = send z T s r v p := by
  rcases p with b|u|j
  · cases b <;> simp [send,seen_pair]
  · have t : Thin T v := by by_contra a; simp [places,a] at m
    exact seen_joint T z s r t
  exact seen_slot T r (le_refl v) _

end
end Incidence
