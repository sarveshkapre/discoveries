import Sharing.Graph.MakeDelivery

/-! # Saving room for the next step

Give each eligible nonneighbor an unchanged copy and issue the remaining
slots as private tickets. The old neighbor of an endpoint being extended
is ineligible. It shares a label by the extension itself.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j : ℕ} {S V : Packet} {t u : Ticket}

def invite (E : Graph) (k h : ℕ) : Team :=
  (range k).filter fun i ↦ k+1 < h+3 ∧ back E k < 2 ∧ rank E i k < 2 ∧
    ¬E k i ∧ ¬∃ j < k, E k j ∧ E i j

@[simp] theorem invited : i ∈ invite E k h ↔ i < k ∧ k+1 < h+3 ∧ back E k < 2 ∧
    rank E i k < 2 ∧ ¬E k i ∧ ¬∃ j < k, E k j ∧ E i j := by
  simp [invite]

def spare (E : Graph) (k h : ℕ) :=
  width h - (2*h*back E k + #(invite E k h))

theorem invited_le (E : Graph) (k h : ℕ) : #(invite E k h) ≤ k :=
  (card_le_card (filter_subset _ (range k))).trans_eq (card_range _)

theorem spare_alone (b : back E k = 0) :
    4*h-(k+1) ≤ spare E k h := by
  have cap := invited_le E k h
  simp only [spare, width,b,mul_zero]
  omega

theorem spare_endpoint (hi : i < k) (e : E k i) (b : back E k = 1) :
    2*h+1-(k+1) ≤ spare E k h := by
  have out : i ∉ invite E k h := fun a ↦ (invited.mp a).2.2.2.2.1 e
  have cap : #(insert i (invite E k h)) ≤ k :=
    (card_le_card (insert_subset (mem_range.mpr hi) (filter_subset _ _))).trans_eq (card_range _)
  rw [card_insert_of_notMem out] at cap
  simp only [spare, width,b,mul_one]
  omega

theorem spare_extension (hi : i < k) (e : E k i) (b : back E k = 1)
    (hj : j < k) (ne : j ≠ i) (ij : E j i) : 2*h+2-(k+1) ≤ spare E k h := by
  have out : i ∉ invite E k h := fun a ↦ (invited.mp a).2.2.2.2.1 e
  have other : j ∉ invite E k h := fun a ↦ (invited.mp a).2.2.2.2.2 ⟨i,hi,e,ij⟩
  have cap : #(insert j (insert i (invite E k h))) ≤ k :=
    (card_le_card (insert_subset (mem_range.mpr hj)
      (insert_subset (mem_range.mpr hi) (filter_subset _ _)))).trans_eq (card_range _)
  rw [card_insert_of_notMem (by simp [ne,other]), card_insert_of_notMem out] at cap
  simp only [spare, width,b,mul_one]
  omega

def unused (k h r : ℕ) : Packet := (range r).image fun p ↦ (k * width h + p, 0)

theorem unused_size (k h r : ℕ) : #(unused k h r) = r := by
  unfold unused
  rw [card_image_of_injective, card_range]
  intro u v e
  exact Nat.add_left_cancel (congrArg Prod.fst e)

theorem unused_label {r : ℕ} (a : t ∈ unused k h r) :
    k*width h ≤ t.1 ∧ t.1 < k*width h + r ∧ t.2 = 0 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp a
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hp) _,rfl⟩

def top (E : Graph) (k h : ℕ) (V : Packet) (c : ℕ → Ticket) :=
  V ∪ (invite E k h).image c ∪ unused k h (spare E k h)

structure Filled (E : Graph) (P : Book) (k h : ℕ) (V S : Packet) (c : ℕ → Ticket) : Prop where
  main : Delivery E P k h V
  pick : ∀ i ∈ invite E k h, Trace P k (c i) {i} ∅
  full : S = top E k h V c

variable {c : ℕ → Ticket}

theorem fill (g : Frame E (h+3) 2 (h+3)) (z : Ready E P k h)
    (hh : 2 ≤ h) (hk : k < h+3) : ∃ V S c, Filled E P k h V S c := by
  obtain ⟨U,d⟩ := make_delivery g z hh hk
  have available : ∀ i ∈ invite E k h, ∃ t, Trace P k t {i} ∅ := by
    intro i m
    obtain ⟨hi,lt,_,il,_⟩ := invited.mp m
    have stock := z.2 hk
    by_cases zero : rank E i k = 0
    · exact (stock.alone i hi zero).take_one (by omega)
    have one : rank E i k = 1 := by omega
    obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(before E i k) by rw [show #(before E i k)=1 from one]; decide)
    obtain ⟨hj,ij⟩ := mem_before.mp mj
    have jp := live_neighbor (g.symm _ _ ij) hi
    by_cases edge : rank E j k = 1
    · exact (stock.short _ hi _ hj ij one edge).1.take_one (by omega)
    · exact (stock.long _ hi _ hj ij one (by omega)).1.take_one (by omega)
  choose! f spec using available
  exact ⟨U, top E k h U f, f, d, spec, rfl⟩

namespace Filled

theorem belongs (a : Filled E P k h V S c) : V ⊆ S := by
  rw [a.full]
  exact subset_union_left.trans subset_union_left

theorem copy (a : Filled E P k h V S c) (m : i ∈ invite E k h) : c i ∈ S := by
  rw [a.full]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem c m))

theorem part (a : Filled E P k h V S c) (ht : t ∈ S) :
    t ∈ V ∨ (∃ i ∈ invite E k h, c i = t) ∨ t ∈ unused k h (spare E k h) := by
  simpa only [a.full,top,mem_union,mem_image,or_assoc] using ht

theorem size (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (hh : 2 ≤ h) (hk : k < h+3) : #S ≤ width h := by
  rw [a.full, top]
  have step := card_union_le (V ∪ (invite E k h).image c) (unused k h (spare E k h))
  rw [unused_size] at step
  have rest := card_union_le V ((invite E k h).image c)
  have cnt := card_image_le (f:=c) (s:=invite E k h)
  have bill := a.main.small
  have le := g.back_le hk
  have inv := invited_le E k h
  apply step.trans
  unfold spare width
  interval_cases b : back E k
  · omega
  · obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(before E k k) by
      rw [show #(before E k k) = 1 from b]; decide)
    obtain ⟨hi,e⟩ := mem_before.mp m
    have out : i ∉ invite E k h := fun w ↦ (invited.mp w).2.2.2.2.1 e
    have z : #(insert i (invite E k h)) ≤ k :=
      (card_le_card (insert_subset (mem_range.mpr hi) (filter_subset _ _))).trans_eq (card_range _)
    rw [card_insert_of_notMem out] at z
    omega
  · have empty : invite E k h = ∅ := by ext; simp [b]
    simp only [empty, image_empty, union_empty, card_empty]
    omega

end Filled
end
end Frontier
