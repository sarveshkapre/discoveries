import Sharing.Star.Potential

/-! # What must be affordable at any position of a quiet prefix
-/
namespace StarPrefix
open Finset CsirmazAudit
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P}
  {B U Q L : Finset P} {d : ℕ} {t : ℝ}

/-- Three tests on one old law. B stays in the conditioning set.
Every d fresh positions can still be made the neighbors of a center. -/
structure Demand (D : FiniteScheme P) (B U : Finset P) (d : ℕ) (t : ℝ) : Prop where
  cap : ∀ a ∈ U, D.shareEntropy a ≤ t * D.secretEntropy
  last : ∀ Q ⊆ U, d + #Q ≤ #U → ∀ a ∈ U \ Q,
    D.secretEntropy ≤ inc D a (Q ∪ B)
  pay : ∀ Q ⊆ U, ∀ L ⊆ U \ Q, #L = d →
    gain D L (Q ∪ B) + d * D.secretEntropy ≤
      (∑ a ∈ L, inc D a (Q ∪ B)) + t * D.secretEntropy

theorem Demand.shift (h : Demand D B U d t) {a : P} (ha : a ∈ U) :
    Demand D (insert a B) (U.erase a) d t := by
  have fresh {Q : Finset P} (s : Q ⊆ U.erase a) :
      insert a Q ⊆ U ∧ a ∉ Q ∧ U.erase a \ Q = U \ insert a Q := by
    refine ⟨insert_subset ha (s.trans (erase_subset _ _)),fun m ↦ notMem_erase _ _ (s m),?_⟩
    ext z
    simp [and_assoc,and_left_comm]
  refine ⟨fun i m ↦ h.cap i (mem_erase.mp m).2,?_,?_⟩
  · intro Q s size i m
    obtain ⟨q,no,eq⟩ := fresh s
    have pos := card_pos.mpr (show U.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha] at size
    rw [eq] at m
    rw [union_insert,← insert_union]
    exact h.last _ q (by rw [card_insert_of_notMem no]; omega) i m
  intro Q s L m size
  obtain ⟨q,_,eq⟩ := fresh s
  rw [eq] at m
  rw [union_insert,← insert_union]
  exact h.pay _ q _ m size

theorem Demand.decrease (h : Demand D B U d t) (hd : 0 < d) (more : d ≤ #U) :
    ∃ a ∈ U, potential D (insert a B) (U.erase a) d + (d-t)*D.secretEntropy ≤
      potential D B U d := by
  obtain ⟨a,ha,top⟩ := exists_max_image U (fun i ↦ inc D i B)
    (card_pos.mp (hd.trans_le more))
  obtain ⟨L,s,size,eq⟩ := attains D B more
  have cost := h.pay ∅ (empty_subset _) L (by simpa) size
  rw [empty_union] at cost
  have bound := sum_le_sum (s:=L) fun z hz ↦ top z (s hz)
  rw [sum_const,size,nsmul_eq_mul] at bound
  have drop := one_step D B ha more
  rw [eq] at drop
  refine ⟨a,ha,?_⟩
  linarith only [cost,bound,drop]

theorem Demand.still (h : Demand D B U d t) (s : L ⊆ U) (size : d+#L ≤ #U+1) :
    #L * D.secretEntropy ≤ gain D L B := by
  induction L using Finset.induction_on with
  | empty => simp [gain]
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha] at size
    have sub := (insert_subset_iff.mp s).2
    have last := h.last L sub (by omega) a (mem_sdiff.mpr ⟨(insert_subset_iff.mp s).1,ha⟩)
    rw [chain,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (ih sub (by omega)) last

end
end StarPrefix
