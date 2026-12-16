import PackingBound

namespace SixPointPacking
namespace Packing

variable {v b : ℕ} (P : Packing v b)

def degree (x : Fin v) := (Finset.univ.filter (fun i => x ∈ P.block i)).card

/-- The points other than x whose pair with x belongs to no block. -/
def leave (x : Fin v) := Finset.univ.filter (fun y => y ≠ x ∧ ∀ i, x ∈ P.block i → y ∉ P.block i)

def support := Finset.univ.filter (fun x => 0 < (P.leave x).card)

private theorem support_eq : (Finset.univ.filter (fun x => (P.leave x).Nonempty)) = P.support := by
  simp [support]

private theorem leave_symm {x y : Fin v} (h : y ∈ P.leave x) : x ∈ P.leave y := by
  obtain ⟨hne,h⟩ := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,fun i hy hx => h i hx hy⟩

theorem leave_degree (x : Fin v) : (P.leave x).card + 5*P.degree x + 1 = v := by
  classical
  let star := Finset.univ.filter (fun i => x ∈ P.block i)
  let covered := star.biUnion (fun i => (P.block i).erase x)
  have disj : (star : Set (Fin b)).PairwiseDisjoint (fun i => (P.block i).erase x) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro y yi yj
    exact (Finset.mem_erase.mp yi).1 (Finset.card_le_one.mp (P.overlaps i j ne) y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp yi).2,(Finset.mem_erase.mp yj).2⟩) x
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩))
  have cardC : covered.card = 5*P.degree x := by
    change (star.biUnion (fun i => (P.block i).erase x)).card = _
    rw [Finset.card_biUnion disj]
    have term (i) (hi : i ∈ star) : ((P.block i).erase x).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2,P.card_block]
    simp [Finset.sum_congr rfl term,degree,star,Nat.mul_comm]
  have union : P.leave x ∪ covered = Finset.univ.erase x := by
    ext y
    simp only [leave,covered,star,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_biUnion,Finset.mem_erase,and_true]
    by_cases h : y = x
    · simp [h]
    · simp [h]; grind
  have separate : Disjoint (P.leave x) covered := by
    apply Finset.disjoint_left.mpr
    intro y hy hc
    obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hy).2.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_erase.mp hit).2
  have count := Finset.card_union_of_disjoint separate
  rw [union,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,cardC] at count
  have positive : 0 < v := Nat.zero_lt_of_lt x.isLt
  omega

theorem sum_degree : ∑ x, P.degree x = 6*b := by
  let rel (i : Fin b) (x : Fin v) := x ∈ P.block i
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=Finset.univ) (t:=Finset.univ) rel
  have row (i : Fin b) : Finset.univ.bipartiteAbove rel i = P.block i := by ext x; simp [rel]
  simpa [row,P.card_block,degree,Finset.bipartiteBelow,rel,Nat.mul_comm] using h.symm

theorem sum_leave : (∑ x, (P.leave x).card) + 30*b+v = v*v := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => P.leave_degree x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,P.sum_degree,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega

private theorem leave_support (x : Fin v) (hx : 0 < (P.leave x).card) :
    (P.leave x).card < P.support.card := by
  have incl : P.leave x ⊆ P.support.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨x,P.leave_symm hy⟩⟩⟩
  have h := Finset.card_le_card incl
  have mem : x ∈ P.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [Finset.card_erase_of_mem mem] at h
  have pos := Finset.card_pos.mpr ⟨x,mem⟩
  omega

private theorem support_bound_56 {b : ℕ} (P : Packing 56 b) :
    5*P.support.card ≤ ∑ x, (P.leave x).card := by
  have term (x : Fin 56) : (if 0 < (P.leave x).card then 5 else 0) ≤ (P.leave x).card := by
    have e := P.leave_degree x
    split <;> omega
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => term x)
  simpa [Finset.sum_ite_irrel,Finset.sum_ite,support,Nat.mul_comm] using h

/-- In a 101-block packing at length 56, the leave is a 5-regular graph on
    exactly ten nonisolated vertices. -/
theorem leave_101 (P : Packing 56 101) :
    P.support.card = 10 ∧ ∀ x, (P.leave x).card = 0 ∨ (P.leave x).card = 5 := by
  have total := P.sum_leave
  have cap := support_bound_56 P
  have deg (x) : (P.leave x).card = 0 ∨ (P.leave x).card = 5 := by
    have e := P.leave_degree x
    by_cases h : 0 < (P.leave x).card
    · have c := P.leave_support x h
      omega
    · omega
  have eq (x) : (P.leave x).card = if 0 < (P.leave x).card then 5 else 0 := by
    rcases deg x with h|h <;> simp [h]
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
  simp [Finset.sum_ite,P.support_eq] at s
  exact ⟨by omega,deg⟩

/-- In a 100-block packing at length 56, the positive leave degrees are five
    and ten. The support size determines exactly how many vertices have degree ten. -/
theorem leave_100 (P : Packing 56 100) :
    11 ≤ P.support.card ∧ P.support.card ≤ 16 ∧
    P.support.card+(Finset.univ.filter (fun x => (P.leave x).card=10)).card = 16 ∧
    ∀ x, (P.leave x).card = 0 ∨ (P.leave x).card = 5 ∨ (P.leave x).card = 10 := by
  have total := P.sum_leave
  have cap := support_bound_56 P
  have bound : P.support.card ≤ 16 := by omega
  have small (x) : (P.leave x).card = 0 ∨ (P.leave x).card = 5 ∨
      (P.leave x).card = 10 ∨ (P.leave x).card = 15 := by
    by_cases h : 0 < (P.leave x).card
    · have c := P.leave_support x h
      have e := P.leave_degree x
      omega
    · omega
  have base (x) : (if 0 < (P.leave x).card then 5 else 0) +
      (if (P.leave x).card = 15 then 10 else 0) ≤ (P.leave x).card := by
    rcases small x with h|h|h|h <;> simp [h]
  have aux := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => base x)
  simp [Finset.sum_add_distrib,Finset.sum_ite,P.support_eq] at aux
  have deg (x) : (P.leave x).card = 0 ∨ (P.leave x).card = 5 ∨ (P.leave x).card = 10 := by
    rcases small x with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have z := P.leave_support x (by omega)
      have pos : 0 < (Finset.univ.filter (fun y => (P.leave y).card = 15)).card :=
        Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      omega
  have eq (x) : (P.leave x).card = (if 0 < (P.leave x).card then 5 else 0) +
      (if (P.leave x).card = 10 then 5 else 0) := by
    rcases deg x with h|h|h <;> simp [h]
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
  simp [Finset.sum_add_distrib,Finset.sum_ite,P.support_eq] at s
  have l : 11 ≤ P.support.card := by
    by_contra! hh
    have emp : (Finset.univ.filter (fun y => (P.leave y).card=10)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have e := (Finset.mem_filter.mp hx).2
      have c := P.leave_support x (by omega)
      omega
    rw [emp,Finset.card_empty] at s
    omega
  exact ⟨l,bound,by omega,deg⟩

private theorem insert_block {v b : ℕ} (P : Packing v b) (w : Finset (Fin v)) (six : w.card = 6)
    (compatible : ∀ i, (P.block i ∩ w).card ≤ 1) :
    ∃ Q : Packing v (b+1), ∃ f : Fin b ↪ Fin (b+1), ∀ i, Q.block (f i) = P.block i := by
  classical
  let choose : Fin b ⊕ Unit → Finset (Fin v) := Sum.elim P.block (fun _ => w)
  have c : Fintype.card (Fin b ⊕ Unit) = b+1 := by simp
  let e : Fin (b+1) ≃ (Fin b ⊕ Unit) := (Fintype.equivFinOfCardEq c).symm
  have cardB (u) : (choose u).card = 6 := by
    cases u with
    | inl i => exact P.card_block i
    | inr _ => exact six
  have overlap (u z) (h : u ≠ z) : (choose u ∩ choose z).card ≤ 1 := by
    cases u with
    | inl i =>
      cases z with
      | inl j => exact P.overlaps i j (fun eq => h (congrArg Sum.inl eq))
      | inr _ => exact compatible i
    | inr a =>
      cases z with
      | inl j => simpa [choose,Finset.inter_comm] using compatible j
      | inr c => exact False.elim (h (congrArg Sum.inr (Subsingleton.elim a c)))
  let Q : Packing v (b+1) := {
    block := fun j => choose (e j)
    card_block := fun j => cardB (e j)
    overlaps := fun j k h => overlap (e j) (e k) (fun eq => h (e.injective eq)) }
  let f : Fin b ↪ Fin (b+1) := ⟨fun i => e.symm (Sum.inl i),
    fun _ _ eq => Sum.inl.inj (e.symm.injective eq)⟩
  refine ⟨Q, f, fun i => ?_⟩
  change choose (e (e.symm (Sum.inl i))) = P.block i
  rw [e.apply_symm_apply]
  rfl

/-- If only eleven points occur in uncovered pairs, the five points with ten
    uncovered neighbors and any one of the other six support points form an extra block. -/
theorem extend_support_eleven (P : Packing 56 100) (h : P.support.card = 11) :
    ∃ Q : Packing 56 101, ∃ f : Fin 100 ↪ Fin 101, ∀ i, Q.block (f i)=P.block i := by
  classical
  let high := Finset.univ.filter (fun x => (P.leave x).card=10)
  obtain ⟨_,_,num,_⟩ := P.leave_100
  have highCard : high.card = 5 := by dsimp [high]; omega
  have highSub : high ⊆ P.support := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have e := (Finset.mem_filter.mp hx).2; omega⟩
  have lowCard : (P.support \ high).card = 6 := by rw [Finset.card_sdiff_of_subset highSub,h,highCard]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (P.support \ high).card by omega)
  have xnot := (Finset.mem_sdiff.mp hx).2
  let w := insert x high
  have six : w.card=6 := by simp [w,Finset.card_insert_of_notMem xnot,highCard]
  have full (z) (hz : z ∈ high) : P.leave z = P.support.erase z := by
    have incl : P.leave z ⊆ P.support.erase z := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨z,P.leave_symm hy⟩⟩⟩
    apply Finset.eq_of_subset_of_card_le incl
    rw [Finset.card_erase_of_mem (highSub hz),h,(Finset.mem_filter.mp hz).2]
  have ws : w ⊆ P.support := Finset.insert_subset (Finset.mem_sdiff.mp hx).1 highSub
  have pair {y z : Fin 56} (hy : y ∈ w) (hz : z ∈ w) (hne : y ≠ z) : z ∈ P.leave y := by
    rcases Finset.mem_insert.mp hy with rfl|highY
    · rcases Finset.mem_insert.mp hz with rfl|highZ
      · exact False.elim (hne rfl)
      · apply P.leave_symm
        rw [full z highZ]
        exact Finset.mem_erase.mpr ⟨hne,ws hy⟩
    · rw [full y highY]
      exact Finset.mem_erase.mpr ⟨hne.symm,ws hz⟩
  apply insert_block P w six
  intro i
  apply Finset.card_le_one.mpr
  intro y hy z hz
  by_contra ne
  have unused := (Finset.mem_filter.mp (pair (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hz).2 ne)).2.2
  exact unused i (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hz).1

end Packing
end SixPointPacking

#print axioms SixPointPacking.Packing.leave_100
#print axioms SixPointPacking.Packing.leave_101
#print axioms SixPointPacking.Packing.extend_support_eleven
