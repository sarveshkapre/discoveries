import Sharing.Graph.Delivery

/-! # Forming today's delivery

The one-neighbor case uses only reversals. With two nonadjacent neighbors,
one common ticket serves both. For a triangle use a third version on the
whole earlier edge. None of its vertices can then appear in a later edge.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical

variable {P : Book} {E : Graph} {h k i j : ℕ} {V W : Packet} {t : Ticket}

theorem single_delivery (g : Frame E (h+3) 2 (h+3)) (z : Labels E P k h)
    (hi : i < k) (e : E k i) (one : back E k = 1) (d : Draw E P k h i 0 V) :
    Delivery E P k h (V.image reverse) := by
  have sep (l) (hl : l < k) (el : E i l) (kl : E k l) : False := by
    obtain rfl := unique_neighbor one e hi kl hl
    exact g.loop i el
  have bills : ∀ u ∈ V.image reverse, Backed E P k u ∧ u.2 ≠ 2 := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact ⟨d.backed hi e sep hv,d.binary hv⟩
  have sub (u) (hu : u ∈ V) : reverse u ∈ V.image reverse := mem_image_of_mem _ hu
  refine ⟨?_, simple_binary bills, fun u hu ↦ (bills u hu).1, ?_, ?_, fun _ _ _ _ u hu ↦ (bills u hu).2⟩
  · rw [one, card_image_of_injective _ reverse_injective, d.size]
    simp
  · intro l hl el
    obtain rfl := unique_neighbor one e hi el hl
    simpa [d.size] using card_le_card (d.recover sub)
  · intro l hl el
    obtain rfl := unique_neighbor one e hi el hl
    refine .inr ⟨V, by simpa [one] using d, sub, ?_⟩
    rintro u hu ⟨v,hv,eq⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact .inl (d.own (z.simple i hi) hu hw eq)

private def double (t : Ticket) (V W : Packet) :=
  insert (reverse t) (V.image reverse ∪ W.image reverse)

private theorem double_le (a : Draw E P k h i 1 V)
    (hj : j < k) (ne : i ≠ j) {B : Team}
    (p : Trace P k t {i,j} B) :
    2*h ≤ #(hits (P i) (double t V W)) := by
  have out : t ∉ V := by
    intro ht
    have q := a.opponent ht hj (p.on_left j (by simp)) rfl (reverse_ne p.binary).symm
    exact ne q.1.symm
  have sub : insert t V ⊆ hits (P i) (double t V W) := by
    apply insert_subset
    · exact mem_filter.mpr ⟨p.on_left i (by simp), reverse t, mem_insert_self _ _,
        rfl,(reverse_ne p.binary).symm⟩
    · exact a.recover (fun v hv ↦ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hv)))
  have m := card_le_card sub
  rw [card_insert_of_notMem out, a.size] at m
  omega

private theorem double_spent (z : Labels E P k h)
    (a : Draw E P k h i 1 V) (b : Draw E P k h j 1 W)
    (hi : i < k) (hj : j < k) (ne : i ≠ j) (ej : E k j) {B : Team}
    (p : Trace P k t {i,j} B) :
    (∀ u ∈ V, reverse u ∈ double t V W) ∧
    ∀ u ∈ P i, Touched (double t V W) u → u ∈ V ∨ ∃ l < k, l ≠ i ∧ E k l ∧ ∃ v ∈ P l, v.1 = u.1 := by
  refine ⟨fun v hv ↦ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hv)), ?_⟩
  rintro u hu ⟨v,hv,eq⟩
  rcases mem_insert.mp hv with rfl|hf
  · exact .inr ⟨j,hj,ne.symm,ej,t,p.on_left _ (by simp),eq⟩
  rcases mem_union.mp hf with l|r
  · obtain ⟨v,m,rfl⟩ := mem_image.mp l
    exact .inl (a.own (z.simple i hi) hu m eq)
  · obtain ⟨v,m,rfl⟩ := mem_image.mp r
    exact .inr ⟨j,hj,ne.symm,ej,v,b.held m,eq⟩

theorem double_delivery (g : Frame E (h+3) 2 (h+3)) (z : Labels E P k h)
    (hi : i < k) (hj : j < k) (ne : i ≠ j) (ei : E k i) (ej : E k j)
    (hh : 2 ≤ h) (sep : ¬ E i j) (both : before E k k = {i,j}) (a : Draw E P k h i 1 V)
    (b : Draw E P k h j 1 W) (mate : Partners P k i j) :
    ∃ S, Delivery E P k h S := by
  obtain ⟨u,B,num,p⟩ := mate
  have two : back E k = 2 := by simp [back, rank, both, ne]
  have sides (l) (hl : l < k) (el : E k l) : l = i ∨ l = j := by
    have hit := mem_before.mpr ⟨hl,el⟩
    simpa [both] using hit
  have left (l) (hl : l < k) (il : E i l) (el : E k l) : False := by
    rcases sides l hl el with rfl|rfl
    · exact g.loop _ il
    · exact sep il
  have right (l) (hl : l < k) (jl : E j l) (el : E k l) : False := by
    rcases sides l hl el with rfl|rfl
    · exact sep (g.symm _ _ jl)
    · exact g.loop _ jl
  have not_old (l) (hl : l ∈ B) (p' : l < k) : ¬E k l := by
    intro e
    have ml : l ∈ ({i,j} : Team) := by simpa using sides l p' e
    exact reverse_ne p.binary (congrArg Prod.snd
      (z.simple _ p' (p.on_right _ hl) (p.on_left _ ml) rfl))
  have bills : ∀ v ∈ double u V W, Backed E P k v ∧ v.2 ≠ 2 := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hf
    · exact ⟨backed_of_trace p.flip num not_old ⟨i,by simp,hi⟩ (by simp [ei,ej]),p.flip.binary⟩
    rcases mem_union.mp hf with l|r
    · obtain ⟨_,m,rfl⟩ := mem_image.mp l
      exact ⟨a.backed hi ei left m,a.binary m⟩
    · obtain ⟨_,m,rfl⟩ := mem_image.mp r
      exact ⟨b.backed hj ej right m,b.binary m⟩
  refine ⟨double u V W, ?_, simple_binary bills, fun v hv ↦ (bills v hv).1, ?_, ?_, fun _ _ _ _ v hv ↦ (bills v hv).2⟩
  · rw [two]
    unfold double
    apply (card_insert_le _ _).trans
    have bound := card_union_le (V.image reverse) (W.image reverse)
    rw [card_image_of_injective _ reverse_injective, card_image_of_injective _ reverse_injective,
      a.size, b.size] at bound
    omega
  · intro l hl el
    rcases sides l hl el with rfl|rfl
    · exact double_le a hj ne p
    · rw [double, union_comm]
      rw [pair_comm] at p
      exact double_le b hi ne.symm p
  · intro l hl el
    rw [two]
    rcases sides l hl el with rfl|rfl
    · exact .inr ⟨V,a,double_spent z a b hi hj ne ej p⟩
    · rw [double, union_comm]
      rw [pair_comm] at p
      exact .inr ⟨W,b,double_spent z b a hj hi ne.symm ei p⟩

end
end Frontier
