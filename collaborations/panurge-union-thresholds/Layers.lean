import Generators
import Sharp
open Finset
namespace Panurge
lemma H_mono {a b : ℕ} (h : a ≤ b) (i : ℕ) : H a i ≤ H b i :=
  sum_le_sum fun j _ => Nat.choose_le_choose j h

lemma H_step (a i : ℕ) : H (a+1) (i+1) = H a i + H a (i+1) := by
  induction i with
  | zero => simp [H,sum_range_succ]; omega
  | succ i ih =>
    have step (b j : ℕ) : H b (j+1) = H b j + b.choose (j+1) := sum_range_succ _ _
    rw [step (a+1) (i+1),ih,step a (i+1),step a i,Nat.choose_succ_succ a (i+1)]
    simp only [Nat.succ_eq_add_one]
    omega

lemma H_shift (a i b : ℕ) : H (a+b) i ≤ 2^b * H a i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, pow_succ',Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    cases i with
    | zero => simp [H]
    | succ i =>
      rw [H_step]
      have h : H (a+b) i ≤ H (a+b) (i+1) := by
        unfold H
        rw [sum_range_succ _ (i+1)]
        exact Nat.le_add_right _ _
      omega

lemma lower_rank {k i t n : ℕ} (hn : n ≤ k+t) (hk : 2^t * (i+1) ≤ k) :
    H n i ≤ H (k+(i+1)) (i+1) := by
  let a := k+i
  have h : 2^t * H a i ≤ ∑ j ∈ range (i+1), (a+1).choose (j+1) := by
    unfold H
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have le : 2^t * (j+1) ≤ a+1 :=
      (Nat.mul_le_mul_left _ (mem_range.mp hj)).trans (hk.trans (by unfold a; omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    rw [Nat.mul_right_comm,← Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul_right _ le
  have g := ((H_mono (show n ≤ a+t by unfold a; omega) i).trans (H_shift a i t)).trans h
  rw [← Nat.add_assoc]
  unfold H
  rw [sum_range_succ' _ (i+1)]
  exact g.trans (Nat.le_add_right _ _)

namespace Model
variable {k t d u : ℕ} (M : Model k t) {A W : Finset ℕ}

lemma charge (hw : W ⊆ M.U) (good : W.card+k ≤ M.U.card ∨ W ∈ M.G) :
    (M.D.filter (fun B => M.cl B ⊆ W)).card + (M.U.card - (k+W.card)) ≤ t := by
  rw [M.count]
  exact M.price hw good

lemma ground_bound : M.U.card ≤ k+t := by
  have h := M.price (empty_subset _) (.inr M.empty)
  rw [card_empty] at h
  omega

lemma budget (ha : A ∈ M.D) :
    2^A.card + (M.U.card - (k+A.card)) ≤ t := by
  obtain ⟨au,ag,_⟩ := M.gen.mp ha
  let R := M.cl A \ A
  let I := R.image fun i => ({i} : Finset ℕ)
  have hd : Disjoint A.powerset I := by
    rw [disjoint_left]
    intro B hb h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hi).2 (singleton_subset_iff.mp (mem_powerset.mp hb))
  have sub : A.powerset ∪ I ⊆ M.D.filter fun B => M.cl B ⊆ M.cl A := by
    intro B hb
    apply mem_filter.mpr
    rcases mem_union.mp hb with h|h
    · have hh := mem_powerset.mp h
      exact ⟨M.lower hh ha,M.least ag (hh.trans (M.ext au))⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hx := (mem_sdiff.mp hi).1
      exact ⟨M.vertex (M.ground _ ag hx),M.least ag (singleton_subset_iff.mpr hx)⟩
  have h := card_le_card sub
  have hi : I.card = (M.cl A).card - A.card :=
    (card_image_of_injective R (fun _ _ e => singleton_inj.mp e)).trans
      (card_sdiff_of_subset (M.ext au))
  rw [card_union_of_disjoint hd,hi,card_powerset] at h
  have := M.charge (M.ground _ ag) (.inr ag)
  omega

lemma bounded (n : ℕ) (hn : M.U.card ≤ n) (hd : ∀ A ∈ M.D, A.card ≤ d) :
    M.G.card ≤ H n d := by
  have hs : M.D ⊆ M.U.powerset.filter (fun A => A.card ≤ d) :=
    fun A ha => mem_filter.mpr ⟨mem_powerset.mpr (M.gen.mp ha).1,hd A ha⟩
  have := card_le_card hs
  rw [M.card_eq,small_count] at this
  exact this.trans (H_mono hn _)

lemma rank_le (hu : t < 2^(d+1)) (ha : A ∈ M.D) : A.card ≤ d := by
  have := M.budget ha
  by_contra! bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  omega

lemma reduce_rank (i : ℕ) (hk : 2^t * (i+1) ≤ k) (ht : t < 2^(i+1+1)) :
    M.G.card ≤ H (k+(i+1)) (i+1) ∨
      (k+(i+1) < M.U.card ∧ 2^(i+1) + (M.U.card - (k+(i+1))) ≤ t) := by
  by_cases hn : M.U.card ≤ k+(i+1)
  · exact .inl (M.bounded _ hn (fun _ ha => M.rank_le ht ha))
  by_cases he : ∃ A ∈ M.D, A.card = i+1
  · obtain ⟨A,ha,hc⟩ := he
    have h := M.budget ha
    rw [hc] at h
    exact .inr ⟨by omega,h⟩
  · push Not at he
    exact .inl ((M.bounded _ le_rfl (d := i) (fun A ha => by
      have := M.rank_le ht ha
      have := he A ha
      omega)).trans (lower_rank M.ground_bound hk))
end Model
end Panurge
