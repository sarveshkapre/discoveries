module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RainbowTen

abbrev Vertex := Fin 10
abbrev Color := Fin 8
abbrev Edge := Vertex × Vertex
abbrev Coloring := Edge → Option Color

def validEdges : Finset Edge := Finset.univ.filter fun e => e.1 < e.2

theorem mem_validEdges {e : Edge} : e ∈ validEdges ↔ e.1 < e.2 := by simp [validEdges]

theorem validEdges_card : validEdges.card = 45 := by decide

def incident (e : Edge) (v : Vertex) : Prop := v = e.1 ∨ v = e.2

def ends (e : Edge) : Finset Vertex := {e.1, e.2}

theorem mem_ends {e : Edge} {v : Vertex} : v ∈ ends e ↔ incident e v := by
  simp [ends, incident]

theorem ends_card {e : Edge} (he : e ∈ validEdges) : (ends e).card = 2 := by
  have h := ne_of_lt (mem_validEdges.mp he)
  simp [ends, h]

def colorClass (c : Coloring) (i : Color) : Finset Edge :=
  validEdges.filter (fun e => c e = some i)

def Spanning (c : Coloring) : Prop :=
  ∀ v i, ∃ e ∈ colorClass c i, incident e v

def Covers (s : Finset Edge) : Prop := ∀ v, ∃ e ∈ s, incident e v

def Perfect (s : Finset Edge) : Prop :=
  s ⊆ validEdges ∧ ∀ v, ∃! e, e ∈ s ∧ incident e v

def HasRainbowPerfect (c : Coloring) : Prop :=
  ∃ s : Finset Edge, Perfect s ∧
    (∀ ⦃e⦄, e ∈ s → (c e).isSome = true) ∧ Set.InjOn c ↑s

def endpoint {s : Finset Edge} (p : s × Bool) : Vertex :=
  if p.2 then p.1.val.2 else p.1.val.1

theorem endpoint_at (s : Finset Edge) :
    ∀ (v : Vertex) (e : s), incident e.val v → ∃ b : Bool, endpoint (e,b) = v := by
  intro v e hv
  rcases hv with hv | hv
  · exact ⟨false, hv.symm⟩
  · exact ⟨true, hv.symm⟩

theorem endpoint_surjective {s : Finset Edge} (hs : Covers s) :
    Function.Surjective (endpoint (s := s)) := by
  intro v
  obtain ⟨e, he, hv⟩ := hs v
  obtain ⟨b, hb⟩ := endpoint_at s v ⟨e,he⟩ hv
  exact ⟨(⟨e,he⟩, b), hb⟩

theorem endpoint_card_le {s : Finset Edge} (hs : Covers s) : 10 ≤ s.card * 2 := by
  simpa using Fintype.card_le_of_surjective _ (endpoint_surjective hs)

theorem colorClass_card_ge (c : Coloring) (hc : Spanning c) (i : Color) :
    5 ≤ (colorClass c i).card := by
  have h := endpoint_card_le (hc · i)
  omega

theorem perfect_of_card_five {s : Finset Edge} (hvalid : s ⊆ validEdges)
    (hs : Covers s) (five : s.card = 5) : Perfect s := by
  refine ⟨hvalid, ?_⟩
  have surj := endpoint_surjective hs
  have cardEq : Fintype.card (s × Bool) = Fintype.card Vertex := by
    simp [five]
  have inj := (Fintype.bijective_iff_surjective_and_card _).2 ⟨surj, cardEq⟩ |>.1
  intro v
  obtain ⟨e, he, hv⟩ := hs v
  refine ⟨e, ⟨he,hv⟩, ?_⟩
  intro d hd
  obtain ⟨eb, heb⟩ := endpoint_at s v ⟨e,he⟩ hv
  obtain ⟨db, hdb⟩ := endpoint_at s v ⟨d,hd.1⟩ hd.2
  exact congrArg (fun p : s × Bool => p.1.val) (inj (hdb.trans heb.symm))

theorem colorClass_disjoint (c : Coloring) {a b : Color} (h : a ≠ b) :
    Disjoint (colorClass c a) (colorClass c b) := by
  rw [Finset.disjoint_left]
  intro e he hf
  have ea := (Finset.mem_filter.mp he).2
  have eb := (Finset.mem_filter.mp hf).2
  exact h (Option.some.inj (ea.symm.trans eb))

theorem colorClass_sum_le (c : Coloring) :
    ∑ i : Color, (colorClass c i).card ≤ 45 := by
  have d : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint (colorClass c) := by
    intro a _ b _ h
    exact colorClass_disjoint c h
  rw [← Finset.card_biUnion d, ← validEdges_card]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hi).1

def fiveColors (c : Coloring) : Finset Color :=
  Finset.univ.filter (fun i => (colorClass c i).card = 5)

theorem at_least_three_five (c : Coloring) (hc : Spanning c) : 3 ≤ (fiveColors c).card := by
  have positive := colorClass_card_ge c hc
  let nonfive := (Finset.univ : Finset Color) \ fiveColors c
  have hsum : (∑ i ∈ fiveColors c, (colorClass c i).card) +
      (∑ i ∈ nonfive, (colorClass c i).card) =
      ∑ i : Color, (colorClass c i).card := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have small : 5 * (fiveColors c).card ≤ ∑ i ∈ fiveColors c, (colorClass c i).card := by
    calc
      _ = ∑ _i ∈ fiveColors c, 5 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => positive i
  have large : 6 * nonfive.card ≤ ∑ i ∈ nonfive, (colorClass c i).card := by
    calc
      _ = ∑ _i ∈ nonfive, 6 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hn : (colorClass c i).card ≠ 5 := by
          simpa [fiveColors] using (Finset.mem_sdiff.mp hi).2
        have hp := positive i
        omega
  have card_add : nonfive.card + (fiveColors c).card = 8 := by
    simp [nonfive, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  have total := colorClass_sum_le c
  omega

theorem three_perfect_colors (c : Coloring) (hc : Spanning c) :
    ∃ a b d : Color, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      Perfect (colorClass c a) ∧ Perfect (colorClass c b) ∧ Perfect (colorClass c d) := by
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    Finset.two_lt_card_iff.mp (at_least_three_five c hc)
  have hp : ∀ i ∈ fiveColors c, Perfect (colorClass c i) := by
    intro i hi
    exact perfect_of_card_five (Finset.filter_subset _ _) (hc · i)
      (Finset.mem_filter.mp hi).2
  exact ⟨a, b, d, hab, had, hbd, hp a ha, hp b hb, hp d hd⟩

#print axioms three_perfect_colors

end RainbowTen
