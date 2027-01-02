import Sharing.Sharp.Dealer

/-! # Reading all the terms on either side of a double completion
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {z : Fin n → F} {s : Plane F} {r : Seeds F n}
namespace Silent
variable (a : Silent z T s r I)
include a

theorem pair_zero (hv : v ∈ I) : pair z T s r v = 0 :=
  Prod.ext (a v hv (.inl false) (by simp [places])) (a v hv (.inl true) (by simp [places]))

theorem base_zero (l : Live T i) (hi : i ∈ I) : base z T s r i = 0 := by
  simpa only [pair,if_pos l] using a.pair_zero hi

theorem slot_zero (l : Live T i) (hi : i ∈ I) (j0 : Early j) (ne : j ≠ i) :
    slot T r i j = 0 :=
  a i hi (.inr (.inr j)) (by simp [places,l,Extra.partners,j0,l.1,ne])

theorem joint_zero (t : Thin T v) (hv : v ∈ I) : joint z T s r v = 0 :=
  a v hv (.inr (.inl ())) (by simp [places,t])

theorem bonus_zero (h : Valid T 2) (he : e ∈ T) (hi : i ∈ I) : bonus z T r e i = 0 := by
  unfold bonus
  split
  · next m =>
    obtain ⟨u,v⟩ := m.address h he
    rw [a.slot_zero (live_before h he m.1) hi u v,zero_smul]
  rfl

theorem interior_zero (h : Valid T 2) (he : e ∈ T) (sub : e ⊆ I) :
    interior T r e = 0 := by
  apply sum_eq_zero
  intro p m
  unfold internal at m
  split at m
  · obtain ⟨l,w,ne,_⟩ := addressed m
    have u := (mem_filter.mp l).1
    rw [pad,a.slot_zero (live_before h he u) (sub (in_prev.mp u).1)
      (before (mem_filter.mp w).1) ne.symm,zero_smul]
  exact (notMem_empty _ m).elim

theorem residual_eq (h : Valid T 2) (he : e ∈ T) (sub : e ⊆ I) :
    residual z T s r e = s := by
  have p : ∑ i ∈ prev e, (base z T s r i + bonus z T r e i) = 0 := by
    refine sum_eq_zero fun i m ↦ ?_
    have y := sub (in_prev.mp m).1
    rw [a.base_zero (live_before h he m) y,a.bonus_zero h he y,add_zero]
  rw [residual,p,a.interior_zero h he sub,sub_zero,sub_zero]

theorem outer_zero (h : Valid T 2) (t : Thin T v) (he : e ∈ back T v) (sub : e ⊆ I) :
    outer T r v = 0 := by
  apply sum_eq_zero
  intro p m
  obtain ⟨l,w,ne,_⟩ := addressed m
  obtain ⟨u,b,_⟩ := partner h t l w
  rw [pad]
  by_cases eq : e = first T v
  · exact a.slot_zero (u.live h) (sub (eq.symm ▸ (in_prev.mp l).1)) b.1 ne.symm
  have d : Sink T v := t.resolve_right (fun k ↦ eq (k.single he))
  have z' := (either d he).resolve_left eq
  have jw : (address (left T v) (across T v) p).2 ∈ prev e := by
    rw [z']
    exact (show across T v = prev (second T v) by rw [across,if_pos d,right,if_pos d]) ▸ w
  rw [shared h u ⟨_,he,jw⟩ ne]
  exact a.slot_zero b (sub (in_prev.mp jw).1) (u.live h).1 ne

end Silent

end
end Incidence
