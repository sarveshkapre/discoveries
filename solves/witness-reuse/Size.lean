import Nineteen
import Result
namespace Reused
open scoped Classical
open WitnessDescent WitnessDescent.Gate Finset
open Valley (E U localWalk outside)
variable {u : ℕ → ℤ} {N : ℕ}

lemma empty_cut (u : ℕ → ℤ) (N : ℕ) : tax u 0 N = E u N := by
  have z : outside u 0 N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j m
    obtain ⟨_,⟨_,s,w⟩,all⟩ := mem_filter.mp m
    exact (Nat.not_lt_zero s) (all s w)
  have eq := Valley.loss_split u 0 N
  have id : localWalk u 0 = u := by funext i; simp [localWalk]
  simpa only [id,Nat.sub_zero,z,tax,needs,image_empty,card_empty] using eq.symm

theorem length (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) :
    11 ≤ E u N ∧ 32 ≤ U u N ∧ 52 ≤ N := by
  have hd : 20 ≤ (downs u 0 N).card := by
    by_contra! le
    exact bad.not_ge (Tight.nineteen h (by omega))
  have count := Valley.count u N
  have id : localWalk u 0 = u := by funext i; simp [localWalk]
  have eight : 8 ≤ E u N := by
    by_contra! y
    have z : U (localWalk u 0) (N-0) ≤ 17 :=
      budget h (a:=0) (t:=N) (k:=7) (Nat.zero_le _) le_rfl (by rw [empty_cut];omega) (by decide)
    rw [id,Nat.sub_zero] at z
    omega
  unfold E at eight
  have more : 11 ≤ E u N := by
    by_contra! few
    have z := ten_costs h (a:=0) (t:=N) (Nat.zero_le _) le_rfl
      (by rw [empty_cut];omega)
    rw [id,Nat.sub_zero] at z
    omega
  have := Valley.split_steps h
  unfold E at *
  omega

theorem peak (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) :
    ∃ n ≤ N, 52 ≤ n ∧ u 0 + 12 ≤ u n := by
  rw [rises_eq] at bad
  obtain ⟨n,hn,walk,m,st⟩ := first_bad h rise_mark (by unfold balance; omega)
  have le : n ≤ N := by
    by_contra! y
    have := (st N y).2
    unfold balance at this
    omega
  have neg := deficit_one walk m st hn
  have fail : (downs u 0 n).card < (rises u n).card := by
    rw [rises_eq]; unfold balance at neg;omega
  obtain ⟨many,_,size⟩ := length walk fail
  have eq := account walk m (le_refl n)
  have ok := empty_cut u n
  have no : needs u 0 n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi,_⟩ := mem_image.mp hx
    obtain ⟨_,⟨_,s,w⟩,all⟩ := mem_filter.mp hi
    exact (Nat.not_lt_zero s) (all s w)
  rw [tax,no,card_empty] at ok
  unfold credit at eq
  exact ⟨n,le,size,by omega⟩
end Reused
#print axioms Reused.peak
#print axioms Reused.length
