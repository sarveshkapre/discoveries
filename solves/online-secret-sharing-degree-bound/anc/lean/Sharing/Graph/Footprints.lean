import Sharing.Graph.LabelBook

/-! # Updating resources without relying on an ordering of labels

An untouched footprint persists. A ticket copied without change adds a
holder on the left. Flipping first handles an opposite-version copy.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical

variable {P : Book} {k i j m n : ℕ} {A B : Team} {t u : Ticket} {S V : Packet}

def Touched (S : Packet) (t : Ticket) := ∃ u ∈ S, u.1 = t.1

theorem Trace.keep (a : Trace P k t A B) (left : k ∉ A) (right : k ∉ B)
    (free : ¬Touched S t) : Trace (append P k S) (k+1) t A B where
  binary := a.binary
  on_left i hi := by
    rw [append, Function.update_of_ne (show i ≠ k by rintro rfl; contradiction)]
    exact a.on_left i hi
  on_right i hi := by
    rw [append, Function.update_of_ne (show i ≠ k by rintro rfl; contradiction)]
    exact a.on_right i hi
  exact_at i hi v hv eq := by
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
    · rw [new_packet] at hv
      exact (free ⟨v,hv,eq⟩).elim
    rw [previous lt] at hv
    exact a.exact_at i lt v hv eq

theorem Trace.add (a : Trace P k t A B) (right : k ∉ B) (simple : Simple S) (ht : t ∈ S) :
    Trace (append P k S) (k+1) t (insert k A) B where
  binary := a.binary
  on_left i hi := by
    rcases mem_insert.mp hi with rfl|h
    · rwa [new_packet]
    by_cases e : i = k
    · rwa [e,new_packet]
    rw [append, Function.update_of_ne e]
    exact a.on_left i h
  on_right i hi := by
    rw [append, Function.update_of_ne (show i ≠ k by rintro rfl; contradiction)]
    exact a.on_right i hi
  exact_at i hi v hv eq := by
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
    · rw [new_packet] at hv
      exact .inl ⟨mem_insert_self _ _, simple hv ht eq⟩
    rw [previous lt] at hv
    rcases a.exact_at i lt v hv eq with ⟨h,e⟩|h
    · exact .inl ⟨mem_insert_of_mem h, e⟩
    · exact .inr h

/-- Delete at most one resource for every ticket in the exception list. -/
theorem Supply.keep (s : Supply P k A B m) (left : k ∉ A) (right : k ∉ B)
    (loss : ∀ t, Trace P k t A B → Touched S t → t ∈ V)
    (cost : n + #V ≤ m) : Supply (append P k S) (k+1) A B n := by
  obtain ⟨U, size, spec⟩ := s
  have large : n ≤ #(U \ V) := by
    have step := le_card_sdiff V U
    omega
  obtain ⟨W, sub, card⟩ := exists_subset_card_eq large
  refine ⟨W, card, fun t ht ↦ ?_⟩
  obtain ⟨ut, vt⟩ := mem_sdiff.mp (sub ht)
  exact (spec t ut).keep left right (fun touch ↦ vt (loss t (spec t ut) touch))

theorem Supply.preserve (s : Supply P k A B m) (left : k ∉ A) (right : k ∉ B)
    (safe : ∀ t, Trace P k t A B → ¬Touched S t) (le : n ≤ m) :
    Supply (append P k S) (k+1) A B n :=
  s.keep (V:=∅) left right (fun t h a ↦ (safe t h a).elim) (by simpa using le)

theorem Trace.sole (p : Trace P k t {i} ∅) (hj : j < k)
    (hu : u ∈ P j) (eq : u.1 = t.1) : j = i ∧ u = t := by
  simpa only [mem_singleton, notMem_empty, false_and, or_false] using p.exact_at j hj u hu eq

theorem Trace.different (p : Trace P k t {i} {j}) (hj : j < k)
    (ij : i ≠ j) (z : Trace P k u {i} ∅) : t.1 ≠ u.1 := by
  intro e
  exact ij (z.sole hj (p.on_right j (by simp)) e).1.symm

theorem different_edge (p : Trace P k t {i} {j}) (hj : j < k) (ij : i ≠ j)
    (hu : u ∈ P j) (eq : u.1 = t.1) : u = reverse t := by
  simpa [Ne.symm ij] using p.exact_at j hj u hu eq

theorem same_side (p : Trace P k t A B) (hi : i < k) (ht : t ∈ P i) : i ∈ A := by
  rcases p.exact_at i hi t ht rfl with z|z
  · exact z.1
  · exact (reverse_ne p.binary (congrArg Prod.snd z.2.symm)).elim

/-- An old raw ticket used in reverse creates an available edge ticket. -/
theorem new_edge (i_lt : i < k) (simple : Simple S)
    (p : ∀ t ∈ V, Trace P k t {i} ∅ ∧ reverse t ∈ S) :
    Supply (append P k S) (k+1) {i} {k} #V := by
  refine Supply.flip ?_
  refine ⟨V.image reverse, card_image_of_injective _ reverse_injective, ?_⟩
  intro t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  exact (p u hu).1.flip.add (by simp [i_lt.ne']) simple (p u hu).2

end
end Frontier
