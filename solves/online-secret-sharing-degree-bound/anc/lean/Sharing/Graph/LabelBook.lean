import Sharing.Model.Network

/-! # A language for online label assignments

A ticket (p,v) will mean an independent mask at p plus version v times
the secret evaluated at p. The combinatorics uses only the fact that
different versions allow recovery of one evaluation. New tickets are
numbered in disjoint intervals, one interval of width B per arrival.

A footprint records every holder of a binary ticket and its reverse.
Version two is reserved for closing an isolated edge to a triangle.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical

abbrev Ticket := ℕ × Fin 3
abbrev Packet := Finset Ticket
abbrev Book := ℕ → Packet

/-- Each label occurs in at most one version in a packet. -/
def Simple (S : Packet) := Set.InjOn Prod.fst (S : Set Ticket)

/-- The tickets on the left which reveal an evaluation with the right. -/
def hits (P Q : Packet) : Packet := P.filter fun t ↦
  ∃ u ∈ Q, t.1 = u.1 ∧ t.2 ≠ u.2

def reverse (t : Ticket) : Ticket := (t.1, Equiv.swap 0 1 t.2)
@[simp] theorem reverse_label (t : Ticket) : (reverse t).1 = t.1 := rfl
@[simp] theorem twice (t : Ticket) : reverse (reverse t) = t := by simp [reverse]
theorem reverse_injective : Function.Injective reverse := Function.Involutive.injective twice

theorem reverse_ne {t : Ticket} (binary : t.2 ≠ 2) : (reverse t).2 ≠ t.2 := by
  rcases t with ⟨p,v⟩
  change v ≠ 2 at binary
  fin_cases v <;> first | contradiction | (simp only [reverse]; decide)

/-- All old occurrences of a label, seen from one orientation. -/
structure Trace (P : Book) (k : ℕ) (t : Ticket) (A B : Team) : Prop where
  binary : t.2 ≠ 2
  on_left : ∀ i ∈ A, t ∈ P i
  on_right : ∀ i ∈ B, reverse t ∈ P i
  exact_at : ∀ i < k, ∀ u ∈ P i, u.1 = t.1 →
    i ∈ A ∧ u = t ∨ i ∈ B ∧ u = reverse t

variable {P : Book} {k h i j : ℕ} {A B C L : Team} {t u : Ticket} {S : Packet}

theorem Trace.flip (a : Trace P k t A B) : Trace P k (reverse t) B A := by
  refine ⟨?_, a.on_right, by simpa using a.on_left, ?_⟩
  · have z := a.binary
    rcases t with ⟨p,v⟩
    change v ≠ 2 at z
    fin_cases v <;> first | contradiction | (simp only [reverse]; decide)
  intro i hi u hu e
  rw [twice]
  exact (a.exact_at i hi u hu e).symm

/-- A lower bound on supply. Use a finite witness, so no global universe of
potential labels has to be enumerated during the induction. -/
def Supply (P : Book) (k : ℕ) (A B : Team) (m : ℕ) : Prop :=
  ∃ U : Packet, #U = m ∧ ∀ t ∈ U, Trace P k t A B

variable {m r : ℕ}

theorem Supply.trim (a : Supply P k A B m) (h : r ≤ m) : Supply P k A B r := by
  obtain ⟨U, size, spec⟩ := a
  obtain ⟨V, sub, num⟩ := exists_subset_card_eq (h.trans_eq size.symm)
  exact ⟨V, num, fun t ht ↦ spec t (sub ht)⟩

theorem Supply.flip (a : Supply P k A B m) : Supply P k B A m := by
  obtain ⟨U, size, spec⟩ := a
  refine ⟨U.image reverse, (card_image_of_injective _ reverse_injective).trans size, ?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact (spec _ hu).flip

theorem Supply.take_one (a : Supply P k A B m) (hm : 0 < m) :
    ∃ t, Trace P k t A B := by
  obtain ⟨U, size, spec⟩ := a
  obtain ⟨t, ht⟩ := card_pos.mp (hm.trans_eq size.symm)
  exact ⟨t, spec t ht⟩

/-- The two live holders have an equal version and everyone else with
that label has the opposite version. -/
def Partners (P : Book) (k i j : ℕ) := ∃ t B, #B ≤ 1 ∧ Trace P k t {i,j} B

theorem Partners.symm (a : Partners P k i j) : Partners P k j i := by
  obtain ⟨t,B,n,z⟩ := a
  exact ⟨t, B, n, by rwa [pair_comm]⟩

def width (h : ℕ) := 4*h - 1

/-- What recovery and privacy use. No hypotheses about the future. -/
structure Labels (E : Graph) (P : Book) (k h : ℕ) : Prop where
  budget : ∀ i < k, #(P i) ≤ width h
  bound : ∀ i < k, ∀ t ∈ P i, t.1 < k * width h
  simple : ∀ i < k, Simple (P i)
  safe : ∀ i < k, ∀ j < k, ∀ t ∈ P i, ∀ u ∈ P j, t.1 = u.1 → t.2 ≠ u.2 → E i j
  enough : ∀ i j, i < j → j < k → E i j → 2*h ≤ #(hits (P i) (P j))

/-- The resources to keep for possible future neighbors.

For an older edge whose two endpoints are still live we reserve 2h opposite
labels. When it grows into a longer path we release half of them. The far
endpoint can skip one new private copy, gaining the one extra slot below.
-/
structure Reserves (E : Graph) (P : Book) (k h : ℕ) : Prop where
  alone : ∀ i < k, rank E i k = 0 → Supply P k {i} ∅ (4*h-k)
  short : ∀ i < k, ∀ j < k, E i j → rank E i k = 1 → rank E j k = 1 →
    Supply P k {i} ∅ (2*h+1-k) ∧ Supply P k {i} {j} (2*h)
  long : ∀ i < k, ∀ j < k, E i j → rank E i k = 1 → 2 ≤ rank E j k →
    Supply P k {i} ∅ (2*h+2-k) ∧ Supply P k {i} {j} h
  pair : ∀ i < k, ∀ j < k, i ≠ j → rank E i k < 2 → rank E j k < 2 →
    ¬E i j → Partners P k i j

/-- No reserve obligation survives the final step. -/
def Ready (E : Graph) (P : Book) (k h : ℕ) : Prop :=
  Labels E P k h ∧ (k < h+3 → Reserves E P k h)

def append (P : Book) (k : ℕ) (S : Packet) : Book := Function.update P k S

@[simp] theorem new_packet : append P k S k = S := Function.update_self _ _ _
theorem previous (hi : i < k) : append P k S i = P i := Function.update_of_ne hi.ne _ _

end
end Frontier
