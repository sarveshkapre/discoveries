import Sharing.Sharp.Padding

/-! # Realizing the hidden variables by changing the dealer's tape
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {x : Changes F n} {z : Fin n → F} {β : Plane F}
def tape (T : Family n) (x : Changes F n) : Seeds F n :=
  (x.1,fun i j ↦ if Spent T i j then x.2.1 i else x.2.2 {i,j})

omit [Field F] in
theorem private_value (he : e ∈ T) (u : Uses T i e) (x : Changes F n) :
    slot T (tape T x) i (mark T (last e)) = x.2.1 i := by
  have m : Spent T i (mark T (last e)) := ⟨_,he,u,rfl⟩
  rw [m.private_slot,tape]
  exact if_pos m

omit [Field F] in
theorem pair_value (bi : Live T i) (m : ¬Spent T i j) (x : Changes F n) :
    slot T (tape T x) i j = x.2.2 {i,j} := by
  unfold slot
  split
  · next b =>
    rw [tape]
    simp only [if_neg (Borrow.other b bi),pair_comm j i]
  exact if_neg m

theorem Adjustment.fixed (a : Adjustment T I z β x) (bi : Live T i) (hi : i ∈ I) (j : Fin n) :
    slot T (tape T x) i j = 0 := by
  by_cases m : Spent T i j
  · rw [m.private_slot,tape]
    simp only [if_pos m,a.reserve i hi]
  rw [pair_value bi m]
  exact a.pair i hi _ (by simp)

omit [Field F] in
theorem pad_value {A B : Edge n} (h : Valid T 2) (a : p ∈ Extra.cross A B)
    (good : ∀ i ∈ A, ∀ j ∈ B, Future T v i ∧ Live T j ∧ j < v)
    (x : Changes F n) : pad T (tape T x) A B p = x.2.2 p := by
  obtain ⟨l,r,_,q⟩ := addressed a
  obtain ⟨u,b,t⟩ := good _ l _ r
  have bi := u.live h
  obtain ⟨e,he,hi⟩ := u
  rw [pad,pair_value bi (unspent h (in_back.mp he).1 hi b (t.trans_eq (advancing he).symm))]
  exact congrArg x.2.2 q.symm

theorem outer_value (h : Valid T 2) (t : Thin T v) (x : Changes F n) :
    outer T (tape T x) v = ∑ p ∈ grid T v, x.2.2 p := by
  exact sum_congr rfl fun _ m ↦ pad_value (v:=v) h m (fun _ i _ j ↦ partner h t i j) x

theorem interior_value (h : Valid T 2) (he : e ∈ T) (a : Adjustment T I z β x) :
    interior T (tape T x) e = ∑ p ∈ inside T I e, x.2.2 p • up F := by
  rw [inside,sum_filter]
  apply sum_congr rfl
  intro p m
  have good (i) (l : i ∈ singles T e) : Future T (last e) i :=
    ⟨_,back_mem he,(mem_filter.mp l).1⟩
  have b : p ∈ Extra.cross (singles T e) (singles T e) := by
    unfold internal at m
    split at m
    · exact m
    exact (notMem_empty _ m).elim
  rw [pad_value h b (fun _ i _ j ↦ ⟨good _ i,(good _ j).live h,(good _ j).lt⟩)]
  split
  · rfl
  · next u =>
    push Not at u
    obtain ⟨i,mi,si⟩ := u
    rw [a.pair i si p mi,zero_smul]

end
end Incidence
