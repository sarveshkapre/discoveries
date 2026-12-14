import Orbits

namespace OMA.Lozenge
namespace Counting

open Finset

variable {α : Type*} [LinearOrder α]

def pairwiseOn (C : α → α → Prop) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → C a b

instance (C : α → α → Prop) [DecidableRel C] (s : Finset α) : Decidable (pairwiseOn C s) :=
  @Finset.decidableDforallFinset _ s (fun a _ => ∀ b ∈ s, a ≠ b → C a b)
    (fun a _ => @Finset.decidableDforallFinset _ s (fun b _ => a ≠ b → C a b) (fun _ _ => inferInstance))

def goodSubsets (C : α → α → Prop) [DecidableRel C] (s : Finset α) (r : ℕ) : Finset (Finset α) :=
  (s.powersetCard r).filter (pairwiseOn C)

theorem mem_goodSubsets {C : α → α → Prop} [DecidableRel C] {s t : Finset α} {r : ℕ} :
    t ∈ goodSubsets C s r ↔ t ⊆ s ∧ t.card = r ∧ pairwiseOn C t := by
  simp [goodSubsets, and_assoc]

def later (C : α → α → Prop) [DecidableRel C] (s : Finset α) (a : α) : Finset α :=
  s.filter (fun b => a < b ∧ C a b)

theorem split_at_min {C : α → α → Prop} [DecidableRel C] (hC : Symmetric C) (s : Finset α) (r : ℕ) :
    (goodSubsets C s (r+1)).card = ∑ a ∈ s, (goodSubsets C (later C s a) r).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => insert p.1 p.2)
  · intro p hp
    rcases mem_sigma.mp hp with ⟨ha, ht⟩
    rcases mem_goodSubsets.mp ht with ⟨hs, hcard, hvalid⟩
    have hl {b} (hb : b ∈ p.2) := mem_filter.mp (hs hb)
    have hnot : p.1 ∉ p.2 := fun hh => (lt_irrefl _) (hl hh).2.1
    refine mem_goodSubsets.mpr ⟨?_, by rw [card_insert_of_notMem hnot, hcard], ?_⟩
    · exact insert_subset ha (fun _ hb => (hl hb).1)
    · intro a ha' b hb hab
      rcases mem_insert.mp ha' with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact (hl hb).2.2
      · exact hC (hl ha').2.2
      · exact hvalid _ ha' _ hb hab
  · intro p hp q hq hpq
    rcases mem_sigma.mp hp with ⟨_, ht⟩
    rcases mem_sigma.mp hq with ⟨_, hu⟩
    have hlt {b : α} (hb : b ∈ p.2) : p.1 < b := (mem_filter.mp ((mem_goodSubsets.mp ht).1 hb)).2.1
    have hlt' {b : α} (hb : b ∈ q.2) : q.1 < b := (mem_filter.mp ((mem_goodSubsets.mp hu).1 hb)).2.1
    have ha : p.1 = q.1 := le_antisymm (by
      have h : q.1 ∈ insert p.1 p.2 := hpq ▸ ?_
      · rcases mem_insert.mp h with he | he
        · exact he.ge
        · exact (hlt he).le
      · exact mem_insert_self _ _) (by
      have h : p.1 ∈ insert q.1 q.2 := hpq ▸ mem_insert_self _ _
      rcases mem_insert.mp h with he | he
      · exact he.ge
      · exact (hlt' he).le)
    obtain ⟨a, t⟩ := p
    obtain ⟨b, u⟩ := q
    dsimp at ha hpq hlt hlt'
    subst b
    have he : t = u := by
      have h := congrArg (fun A => A.erase a) hpq
      simpa [erase_insert, show a ∉ t from fun hx => (lt_irrefl _) (hlt hx),
        show a ∉ u from fun hx => (lt_irrefl _) (hlt' hx)] using h
    subst u
    rfl
  · intro t ht
    rcases mem_goodSubsets.mp ht with ⟨hs, hc, hgood⟩
    have hn : t.Nonempty := card_pos.mp (by omega)
    let a := t.min' hn
    have ha : a ∈ t := min'_mem _ _
    refine ⟨⟨a, t.erase a⟩, mem_sigma.mpr ⟨hs ha, mem_goodSubsets.mpr ⟨?_, ?_, ?_⟩⟩, insert_erase ha⟩
    · intro b hb
      rcases mem_erase.mp hb with ⟨hba, hbt⟩
      refine mem_filter.mpr ⟨hs hbt, (lt_of_le_of_ne (min'_le _ _ hbt) hba.symm), ?_⟩
      exact hgood a ha b hbt hba.symm
    · rw [card_erase_of_mem ha, hc]
      omega
    · intro b hb c hc hbc
      exact hgood b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) hbc

def conflictPairs (C : α → α → Prop) [DecidableRel C] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter (fun bc => bc.1 < bc.2 ∧ ¬ C bc.1 bc.2)

def conflictPairsAfter (C : α → α → Prop) [DecidableRel C] (edges : Finset (α × α)) (a : α) : Finset (α × α) :=
  edges.filter (fun bc => a < bc.1 ∧ C a bc.1 ∧ a < bc.2 ∧ C a bc.2)

theorem conflictPairs_later (C : α → α → Prop) [DecidableRel C] (s : Finset α) (a : α) :
    conflictPairs C (later C s a) = conflictPairsAfter C (conflictPairs C s) a := by
  ext bc
  simp only [conflictPairs, later, conflictPairsAfter, mem_filter, mem_product]
  tauto

theorem conflict_pair_card {C : α → α → Prop} [DecidableRel C] (hC : Symmetric C) (s : Finset α) :
    (conflictPairs C s).card = ((s.powersetCard 2).filter (fun t => ¬ pairwiseOn C t)).card := by
  apply card_bij (fun p _ => {p.1, p.2})
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hlt, hconf⟩
    rcases mem_product.mp hp with ⟨ha, hb⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),
      card_pair_eq_two_iff.mpr hlt.ne⟩, ?_⟩
    intro hh
    exact hconf (hh p.1 (by simp) p.2 (by simp) hlt.ne)
  · intro p hp q hq he
    have hl := (mem_filter.mp hp).2.1
    have hr := (mem_filter.mp hq).2.1
    have hab : p.1 = q.1 := le_antisymm (by
      have h : q.1 ∈ ({p.1,p.2} : Finset α) := he.symm ▸ (by simp)
      rcases mem_insert.mp h with hc | hc
      · exact hc.ge
      · exact hl.le.trans (mem_singleton.mp hc).ge) (by
      have h : p.1 ∈ ({q.1,q.2} : Finset α) := he ▸ (by simp)
      rcases mem_insert.mp h with hc | hc
      · exact hc.ge
      · exact hr.le.trans (mem_singleton.mp hc).ge)
    have hc : p.2 ∈ ({q.1,q.2} : Finset α) := he ▸ (by simp)
    refine Prod.ext hab ?_
    rcases mem_insert.mp hc with hc | hc
    · exact (hl.ne (hab.trans hc.symm)).elim
    · exact mem_singleton.mp hc
  · intro t ht
    rcases mem_filter.mp ht with ⟨ht, hnot⟩
    rcases mem_powersetCard.mp ht with ⟨hst, hcard⟩
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
    have hif (x y : α) (hxy : C x y) : pairwiseOn C ({x,y} : Finset α) := by
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hxy
      · exact hC hxy
      · exact (huv rfl).elim
    have ha := hst (mem_insert_self a {b})
    have hb := hst (mem_insert_of_mem (mem_singleton_self b))
    rcases hab.lt_or_gt with hlt | hgt
    · exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, hlt, fun hc => hnot (hif _ _ hc)⟩, rfl⟩
    · refine ⟨(b,a), mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩, hgt, fun hc => hnot (hif _ _ (hC hc))⟩, ?_⟩
      exact pair_comm _ _

def count3 (C : α → α → Prop) [DecidableRel C] (s : Finset α) : ℕ :=
  let edges := conflictPairs C s
  ∑ a ∈ s, ((later C s a).card.choose 2 - (conflictPairsAfter C edges a).card)

theorem count3_correct {C : α → α → Prop} [DecidableRel C] (hC : Symmetric C) (s : Finset α) :
    (goodSubsets C s 3).card = count3 C s := by
  rw [split_at_min hC s 2]
  unfold count3
  apply sum_congr rfl
  intro a _
  rw [← conflictPairs_later, conflict_pair_card hC]
  have hc := card_filter_add_card_filter_not (s := (later C s a).powersetCard 2) (p := pairwiseOn C)
  rw [card_powersetCard] at hc
  unfold goodSubsets
  omega

end Counting
end OMA.Lozenge
