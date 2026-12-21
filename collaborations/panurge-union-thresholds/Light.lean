import Rounding
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B A : Pt}

noncomputable def faults (R : Pt) := (R.powersetCard (r+1)).filter fun A =>
  ¬ (A ∈ S.D ∧ S.cl A ⊆ A ∪ (S.U \ R))
noncomputable def cost (R B : Pt) := (S.halo B (S.U \ R)).card
noncomputable def thin (R : Pt) := (R.powersetCard r).filter fun B => S.cost R B < v
noncomputable def rich (R : Pt) := (R.powersetCard r).filter fun B => v < S.cost R B
noncomputable def flaws (R : Pt) := S.faults R ∪ (S.rich R).biUnion
  (fun B => R.image (fun x => insert x B))
noncomputable def light (b : ℕ) := S.U.filter fun z => (S.adj z).card ≤ b

lemma fault_mem (a : A ⊆ R) (hc : A.card = r+1) (h : A ∉ S.faults R) :
    A ∈ S.D ∧ S.cl A ⊆ A ∪ (S.U \ R) := by
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,hc⟩,hn⟩)

lemma heavy_count (hr : 1 ≤ r) (b : ℕ) :
    b * (S.n - (S.light b).card) ≤ (v*(r+1)*C r * S.n)*2 := by
  let Z := S.U \ S.light b
  have h : b * Z.card ≤ ∑ x ∈ Z, (S.adj x).card := by
    have le : ∀ x ∈ Z, b ≤ (S.adj x).card := by
      intro x hx
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
      exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hu,h⟩)
    simpa [mul_comm b Z.card] using sum_le_sum le
  unfold Z at h
  rw [card_sdiff_of_subset (show S.light b ⊆ S.U from filter_subset _ _)] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans
    (S.degree.trans (Nat.mul_le_mul_right _ (S.sparse hr))))

lemma two (ha : A ∈ S.D) (hc : A.card = r+1) {z : ℕ} (hz : z ∈ S.cl A) (hn : z ∉ A) :
    ∃ i ∈ S.adj z, ∃ j ∈ S.adj z, i ≠ j ∧ ({i,j} : Pt) ⊆ A := by
  obtain ⟨B,ba,hb⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  obtain ⟨i,hi,iz⟩ := S.partner ha hc hz hn hb ba
  have ia := ba hi
  obtain ⟨j,hj,jz⟩ := S.partner ha hc hz hn
    (show (A.erase i).card = r by rw [card_erase_of_mem ia,hc]; omega) (erase_subset _ _)
  exact ⟨i,iz,j,jz,Ne.symm (mem_erase.mp hj).1,by grind⟩

def F0 (r v b : ℕ) := v*(r+1)+b*b

lemma fault_bound (hr : 1 ≤ r) (b : ℕ) :
    (S.faults (S.light b)).card ≤ F0 r v b * S.n^r := by
  let L := S.light b
  have lu : L ⊆ S.U := filter_subset _ _
  let f := fun z => (L.powersetCard (r+1)).filter fun A =>
    ∃ i ∈ S.adj z, ∃ j ∈ S.adj z, i ≠ j ∧ ({i,j} : Pt) ⊆ A
  have sub : S.faults L ⊆ S.miss ∪ L.biUnion f := by
    intro A hA
    obtain ⟨hs,no⟩ := mem_filter.mp hA
    obtain ⟨a,c⟩ := mem_powersetCard.mp hs
    by_cases ha : A ∈ S.D
    · obtain ⟨z,hz,hn⟩ := not_subset.mp (show ¬ S.cl A ⊆ A ∪ (S.U \ L) from fun hh => no ⟨ha,hh⟩)
      have zu := S.m.ground _ (S.act ha) hz
      have zl : z ∈ L := by change z ∈ S.U at zu; grind
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨z,zl,mem_filter.mpr ⟨hs,S.two ha c hz (by grind)⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨a.trans lu,c⟩,ha⟩)
  have sz : ∀ z ∈ L, (f z).card ≤ b*b*S.n^(r-1) := by
    intro z hz
    let I := S.adj z ×ˢ S.adj z
    let g := fun p : ℕ × ℕ => (L.powersetCard (r+1)).filter
      (fun A => p.1 ≠ p.2 ∧ ({p.1,p.2} : Pt) ⊆ A)
    have h : I.card ≤ b*b := by
      rw [show I.card = _ from card_product _ _]
      exact Nat.mul_le_mul (mem_filter.mp hz).2 (mem_filter.mp hz).2
    refine le_trans (cover_bound I (f z) g (S.n^(r-1)) ?_ ?_) (Nat.mul_le_mul_right _ h)
    · intro A ha
      obtain ⟨c,i,hi,j,hj,n,p⟩ := mem_filter.mp ha
      exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨c,n,p⟩⟩
    · rintro ⟨i,j⟩ _
      by_cases hg : (g (i,j)).Nonempty
      · obtain ⟨A,ha⟩ := hg
        obtain ⟨c,ne,ss⟩ := mem_filter.mp ha
        have hl : ({i,j} : Pt) ⊆ L := ss.trans (mem_powersetCard.mp c).1
        have e := extensions (a := 2) (b := r-1) hl (card_eq_two.mpr ⟨_,_,ne,rfl⟩)
        rw [show 2+(r-1) = r+1 by omega] at e
        have subg : g (i,j) ⊆ (L.powersetCard (r+1)).filter (({i,j} : Pt) ⊆ ·) := by
          intro T ht
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.2⟩
        apply (card_le_card subg).trans
        rw [e]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (card_le_card lu)) _)
      · rw [not_nonempty_iff_eq_empty.mp hg,card_empty]; exact Nat.zero_le _
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (S.global_bound.trans (Nat.mul_le_mul_left _ (H_le S.pos r)))
      (card_biUnion_le.trans ((simple_sum sz).trans (Nat.mul_le_mul_right _ (card_le_card lu))))))
  refine g.trans ?_
  change v*((r+1)*S.n^r) + S.n*(b*b*S.n^(r-1)) ≤ _
  rw [mul_left_comm S.n,← pow_succ',Nat.sub_add_cancel hr]
  unfold F0
  exact le_of_eq (by ring)
end Panurge.Scene
