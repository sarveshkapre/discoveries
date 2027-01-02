import Sharing.Three.Read

/-! # The full sum on an ordinary row and each plane at a double
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {s : ExtraKey F} {r : Tape F n}
namespace Silent
variable (a : Silent z T s r I)
include a

theorem plane_zero (h : Shape T) (m : i ∈ I) (k : ¬Sink T i) (e : Edge n) :
    (give z T s r e i).2 = 0 := by
  by_cases w : inclined T e i
  · simp [give,entry,vector,w,a.core_zero m k,a.tilt_zero h m k w]
  simp [give,entry,vector,w,a.core_zero m k]

theorem inner_zero (h : Shape T) (sub : e ⊆ I) : inside T r e = 0 := by
  refine Prod.ext ?_ rfl
  change (∑ p ∈ inner T e, mask r p) = 0
  apply sum_eq_zero
  intro p u
  rw [inner] at u
  split at u
  · next t =>
    obtain ⟨i,x,j,y,ne,rfl⟩ := Extra.crossing.mp u
    exact a.mask_zero h (sub x) (t.1.2.before (le_last x)) (t.1.2.before (le_last y))
      ne (no_opening t _)
  exact (notMem_empty p u).elim

theorem single_zero (h : Shape T) (c : Single T e) (sub : e ⊆ I) : s = 0 := by
  rw [←ordinary_sum (z:=z) (r:=r) (s:=s) h c, a.inner_zero h sub, add_zero]
  apply sum_eq_zero
  intro i m
  have k : ¬ Sink T i := by
    rcases (le_last m).eq_or_lt with rfl|l
    · exact c.2
    exact (live_before h.1 c.1 (in_prev.mpr ⟨m,l⟩)).nonsink
  refine Prod.ext ?_ (a.plane_zero h (sub m) k e)
  by_cases u : solo T e i
  · simp [give,entry,rate,u,a.spare_zero h (sub m) k c u]
  simp [give,entry,rate,u,a.core_zero (sub m) k]

theorem residual_zero (s' : Sink T v) (m : e ∈ back T v) (hv : v ∈ I) :
    rest z T s r e = 0 := by
  rcases either s' m with rfl|rfl
  · simpa only [packet,if_pos s',Prod.snd_zero] using congrArg Prod.snd (a.main_zero hv)
  simpa only [packet,if_pos s'] using a.extra_zero hv (at_two s')

theorem plane_recovery (h : Shape T) (s' : Sink T v) (m : e ∈ back T v) (sub : e ⊆ I) :
    s.2 = 0 := by
  have he := (in_back.mp m).1
  have hv : v ∈ I := advancing m ▸ sub (h.1.mem he)
  rw [show s.2 = _ from sub_eq_zero.mp (show s.2 - ∑ i ∈ prev e, (give z T s r e i).2 = 0 from
    a.residual_zero s' m hv)]
  exact sum_eq_zero fun i y ↦
    a.plane_zero h (sub (in_prev.mp y).1) (live_before h.1 he y).nonsink e

end Silent

end
end Three
