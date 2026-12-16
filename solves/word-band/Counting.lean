import PairSets

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

def place (w : ℕ) (r : Bag) (p : ℕ × ℕ) : Bag :=
  w*p.1 ::ₘ w*p.2 ::ₘ (r.erase p.1).erase p.2

lemma pair_mem {p : ℕ × ℕ} (hp : p ∈ r.toFinset.offDiag) :
    ∃ s, r = p.1 ::ₘ p.2 ::ₘ s ∧ p.1 ≠ p.2 := by
  simp only [Finset.mem_offDiag,mem_toFinset] at hp
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hp.1
  obtain ⟨v,rfl⟩ := exists_cons_of_mem ((mem_cons.mp hp.2.1).resolve_left hp.2.2.symm)
  exact ⟨v,rfl,hp.2.2⟩

lemma placement (w : ℕ) {p : ℕ × ℕ} (hp : p ∈ r.toFinset.offDiag) :
    splits w r (place w r p) := by
  obtain ⟨s,rfl,_⟩ := pair_mem hp
  exact ⟨_,_,_,rfl,by simp [place]⟩

lemma exactly_two (hw : 1 < w) (hn : r.Nodup) (hf : Free w r)
    (ht : splits w r t) :
    (r.toFinset.offDiag.filter fun p => place w r p = t).card = 2 := by
  obtain ⟨a,b,s,rfl,rfl⟩ := ht
  have fs := free_tail (free_tail hf)
  have diff : a ≠ b := fun e => (nodup_cons.mp hn).1 (by rw [e];simp)
  suffices e : ((a ::ₘ b ::ₘ s).toFinset.offDiag.filter fun p =>
      place w (a ::ₘ b ::ₘ s) p = w*a ::ₘ w*b ::ₘ s) = {(a,b),(b,a)} by
    rw [e,Finset.card_pair (by simp [diff])]
  ext ⟨i,j⟩
  rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hij,eq⟩
    have hi := see_pair hw fs (c:=i) (by rw [←eq];simp [place])
    have hj := see_pair hw fs (c:=j) (by rw [←eq];simp [place])
    have hn : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  · rintro (h | h)
    · cases h
      simp [Finset.mem_offDiag,place,diff]
    · cases h
      rw [cons_swap a b,cons_swap (w*a)]
      simp [Finset.mem_offDiag,place,diff.symm]

def separated (w : ℕ) (r : Bag) : Finset Bag :=
  (cone (w ::ₘ w ::ₘ r)).filter (splits w r)

lemma separated_iff : t ∈ separated w r ↔ splits w r t := by
  rw [separated,Finset.mem_filter,mem_cone]
  exact and_iff_right_of_imp split_up

theorem pair_count (hw : 1 < w) (hn : r.Nodup) (hf : Free w r) :
    (separated w r).card * 2 = card r * card r - card r := by
  have map : Set.MapsTo (place w r) ↑(r.toFinset.offDiag) ↑(separated w r) :=
    fun p hp => separated_iff.mpr (placement w hp)
  have h := Finset.card_eq_sum_card_fiberwise map
  rw [Finset.offDiag_card,toFinset_card_of_nodup hn] at h
  rw [h]
  symm
  rw [Finset.sum_congr rfl (fun t ht => exactly_two hw hn hf (separated_iff.mp ht)),
    Finset.sum_const,smul_eq_mul]

#print axioms pair_count
end
end FactorPoset.Filter
