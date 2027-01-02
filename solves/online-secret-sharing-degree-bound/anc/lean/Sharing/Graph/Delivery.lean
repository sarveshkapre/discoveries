import Sharing.Graph.Withdraw

/-! # The part of the new packet that pays for today's edges

Each ticket has an opponent and at most one ally among the old vertices.
All opponents are requested neighbors, whereas an ally is never requested.
These simple facts protect labels reserved for pairs of untouched endpoints.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j q : ℕ} {S V : Packet} {t u : Ticket}

/-- The older vertices that see a different version are neighbors.
At most one older vertex sees the exact same ticket. -/
structure Backed (E : Graph) (P : Book) (k : ℕ) (t : Ticket) : Prop where
  witness : ∃ i < k, ∃ u ∈ P i, u.1 = t.1 ∧ u.2 ≠ t.2 ∧ u.2 ≠ 2
  exact_at : ∀ i < k, ∀ u ∈ P i, u.1 = t.1 → (E k i ↔ u.2 ≠ t.2)
  thin : ∀ i < k, t ∈ P i → ∀ j < k, t ∈ P j → i = j

theorem Backed.old (w : Backed E P k t) : ∃ i < k, E k i ∧ ∃ u ∈ P i, u.1 = t.1 := by
  obtain ⟨v,hv,z,hz,e,ne,_⟩ := w.witness
  exact ⟨v,hv,(w.exact_at v hv z hz e).mpr ne,z,hz,e⟩

theorem simple_binary (w : ∀ t ∈ S, Backed E P k t ∧ t.2 ≠ 2) : Simple S := by
  intro t ht u hu eq
  obtain ⟨i,hi,v,hv,e,d,c⟩ := (w t ht).1.witness
  have f := ((w u hu).1.exact_at i hi v hv (e.trans eq)).mp
    (((w t ht).1.exact_at i hi v hv e).mpr d)
  have a := (w t ht).2
  have b := (w u hu).2
  apply Prod.ext eq
  omega

theorem Draw.binary (d : Draw E P k h i q V) (ht : t ∈ V) : (reverse t).2 ≠ 2 := by
  obtain ⟨_,_,_,tr⟩ := d.trace ht
  exact tr.flip.binary

/-- The cost, recovery and old resource contract of the main delivery. -/
structure Delivery (E : Graph) (P : Book) (k h : ℕ) (S : Packet) : Prop where
  small : #S ≤ 2*h*back E k - (back E k - 1)
  simple : Simple S
  backed : ∀ t ∈ S, Backed E P k t
  pays : ∀ i < k, E k i → 2*h ≤ #(hits (P i) S)
  spent : ∀ i < k, E k i → (∃ j < k, E i j ∧ E k j) ∨
    ∃ V, Draw E P k h i (back E k - 1) V ∧ (∀ t ∈ V, reverse t ∈ S) ∧
      ∀ t ∈ P i, Touched S t → t ∈ V ∨ ∃ j < k, j ≠ i ∧ E k j ∧ ∃ u ∈ P j, u.1 = t.1

  binary : ∀ i < k, E k i → rank E i k = 0 → ∀ t ∈ S, t.2 ≠ 2

/-- A binary delivery has a particularly simple footprint. -/
theorem backed_of_trace {A B : Team} (tr : Trace P k t A B)
    (small : #A ≤ 1) (all : ∀ l ∈ A, l < k → ¬E k l)
    (some : ∃ i ∈ B, i < k) (neighbors : ∀ l ∈ B, E k l) : Backed E P k t := by
  obtain ⟨v,hv,lt⟩ := some
  refine ⟨⟨v,lt,reverse t,tr.on_right _ hv,rfl,reverse_ne tr.binary,tr.flip.binary⟩, ?_, ?_⟩
  · intro i hi u hu eq
    rcases tr.exact_at i hi u hu eq with ⟨m,rfl⟩|⟨m,rfl⟩
    · simp [all _ m hi]
    · exact iff_of_true (neighbors _ m) (reverse_ne tr.binary)
  · intro i hi a j hj b
    exact card_le_one.mp small i (same_side tr hi a) j (same_side tr hj b)

/-- The ticket used in a reversal has only one old opponent. -/
theorem Draw.opponent (d : Draw E P k h i q S) (ht : t ∈ S)
    (hj : j < k) (hu : u ∈ P j) (eq : u.1 = t.1) (diff : u.2 ≠ (reverse t).2) :
    j = i ∧ u = t := by
  obtain ⟨_,_,_,tr⟩ := d.trace ht
  rcases tr.exact_at j hj u hu eq with a|⟨_,rfl⟩
  · exact ⟨mem_singleton.mp a.1,a.2⟩
  · contradiction

theorem Draw.backed (d : Draw E P k h i q V) (hi : i < k) (e : E k i)
    (sep : ∀ l < k, E i l → ¬E k l) (ht : t ∈ V) : Backed E P k (reverse t) := by
  obtain ⟨A,num,old,tr⟩ := d.trace ht
  exact backed_of_trace tr.flip num (fun l ml _ ↦ sep _ (old l ml).1 (old l ml).2)
    ⟨i,by simp,hi⟩ (by simpa using e)

theorem Draw.recover (d : Draw E P k h i q V) (sub : ∀ t ∈ V, reverse t ∈ S) :
    V ⊆ hits (P i) S := by
  intro t ht
  have tr := d.trace ht
  obtain ⟨_,_,_,a⟩ := tr
  exact mem_filter.mpr ⟨d.held ht, reverse t, sub _ ht, rfl, (reverse_ne a.binary).symm⟩

theorem Draw.own (d : Draw E P k h i q V) (simple : Simple (P i))
    (ht : t ∈ P i) (hu : u ∈ V) (eq : (reverse u).1 = t.1) : t ∈ V :=
  (simple (d.held hu) ht eq) ▸ hu

end
end Frontier
