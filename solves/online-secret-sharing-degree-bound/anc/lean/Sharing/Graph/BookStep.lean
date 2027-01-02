import Sharing.Graph.TopUp

/-! # Appending the new packet preserves the label rules -/

namespace Frontier.Filled
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j : ℕ} {S V : Packet} {t u : Ticket} {c : ℕ → Ticket}

theorem old_point (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (ht : t ∈ P i) (hu : u ∈ S) (eq : u.1 = t.1) :
    u ∈ V ∨ (i ∈ invite E k h ∧ c i = t ∧ u = t) := by
  rcases a.part hu with v|⟨j,m,rfl⟩|f
  · exact .inl v
  · obtain ⟨rfl, rfl⟩ := (a.pick j m).sole hi ht eq.symm
    exact .inr ⟨m,rfl,rfl⟩
  · exact ((z.bound _ hi t ht).not_ge (eq ▸ (unused_label f).1)).elim

theorem unique_main (a : Filled E P k h V S c) (z : Labels E P k h)
    (ht : t ∈ V) (hu : u ∈ S) (eq : t.1 = u.1) : t = u := by
  obtain ⟨l,hl,e,v,hv,ev⟩ := (a.main.backed _ ht).old
  rcases a.old_point z hl hv hu (eq.symm.trans ev.symm) with y|⟨m,_⟩
  · exact a.main.simple ht y eq
  · exact ((invited.mp m).2.2.2.2.1 e).elim

theorem simple (a : Filled E P k h V S c) (z : Labels E P k h) : Simple S := by
  intro t ht u hu eq
  by_cases tv : t ∈ V
  · exact a.unique_main z tv hu eq
  by_cases uv : u ∈ V
  · exact (a.unique_main z uv ht eq.symm).symm
  rcases (a.part ht).resolve_left tv with ⟨i,m,rfl⟩|f
  · have h := (a.pick i m).on_left i (by simp)
    exact (((a.old_point z (invited.mp m).1 h hu eq.symm).resolve_left uv).2.2).symm
  rcases (a.part hu).resolve_left uv with ⟨i,m,rfl⟩|g
  · have h := (a.pick i m).on_left i (by simp)
    exact ((a.old_point z (invited.mp m).1 h ht eq).resolve_left tv).2.2
  exact Prod.ext eq ((unused_label f).2.2.trans (unused_label g).2.2.symm)

theorem limit (a : Filled E P k h V S c) (z : Labels E P k h) (ht : t ∈ S) :
    t.1 < (k+1)*width h := by
  rw [Nat.succ_mul]
  rcases a.part ht with v|⟨j,m,rfl⟩|f
  · obtain ⟨l,hl,_,u,hu,eq⟩ := (a.main.backed _ v).old
    exact lt_of_eq_of_lt eq.symm ((z.bound _ hl _ hu).trans_le (Nat.le_add_right _ _))
  · exact (z.bound _ (invited.mp m).1 _ ((a.pick _ m).on_left _ (by simp))).trans_le
      (Nat.le_add_right _ _)
  · exact (unused_label f).2.1.trans_le (Nat.add_le_add_left (Nat.sub_le _ _) _)

theorem neighbor (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (ht : t ∈ P i) (hu : u ∈ S) (eq : u.1 = t.1) (ne : u.2 ≠ t.2) :
    E k i := by
  rcases a.old_point z hi ht hu eq with v|⟨_,_,rfl⟩
  · exact ((a.main.backed _ v).exact_at i hi t ht eq.symm).mpr ne.symm
  · contradiction

theorem labels (a : Filled E P k h V S c) (z : Labels E P k h)
    (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h) (hk : k < h+3) :
    Labels E (append P k S) (k+1) h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|old
    · rw [new_packet]; exact a.size g hh hk
    · rw [previous old]; exact z.budget _ old
  · intro i hi t ht
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|old
    · rw [new_packet] at ht; exact a.limit z ht
    · rw [previous old] at ht
      exact (z.bound _ old _ ht).trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|old
    · rw [new_packet]; exact a.simple z
    · rw [previous old]; exact z.simple _ old
  · intro i hi j hj t ht u hu eq ne
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with now|old
    · subst i
      rw [new_packet] at ht
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
      · rw [new_packet] at hu
        exact (ne (congrArg Prod.snd (a.simple z ht hu eq))).elim
      rw [previous lt] at hu
      exact a.neighbor z lt hu ht eq ne
    rw [previous old] at ht
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · rw [new_packet] at hu
      exact g.symm _ _ (a.neighbor z old ht hu eq.symm ne.symm)
    rw [previous lt] at hu
    exact z.safe i old j lt t ht u hu eq ne
  · intro i j ij hj e
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · rw [previous ij, new_packet]
      apply (a.main.pays i ij (g.symm _ _ e)).trans
      apply card_le_card
      intro t p
      obtain ⟨ht,u,hu,eq,ne⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨ht,u,a.belongs hu,eq,ne⟩
    rw [previous lt, previous (ij.trans lt)]
    exact z.enough _ _ ij lt e

theorem fresh (a : Filled E P k h V S c) (z : Labels E P k h) :
    Supply (append P k S) (k+1) {k} ∅ (spare E k h) := by
  refine ⟨unused k h (spare E k h), unused_size _ _ _, fun t ht ↦ ?_⟩
  have no (i) (hi : i < k) (u) (hu : u ∈ P i) (eq : u.1 = t.1) : False :=
    (z.bound _ hi u hu).not_ge (eq.symm ▸ (unused_label ht).1)
  have absent : Trace P k t ∅ ∅ := by
    refine ⟨by rw [(unused_label ht).2.2]; decide, by simp, by simp, ?_⟩
    exact fun i hi u hu eq ↦ (no i hi u hu eq).elim
  exact absent.add (by simp) (a.simple z) (by rw [a.full]; exact mem_union_right _ ht)

end
end Frontier.Filled
