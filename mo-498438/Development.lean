module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

/-!
# A connected regular bipartite orientation obstruction

MathOverflow 498438 asks, in particular, whether the cardinality of a
hypercube suffices for the edge-count bound. The exact answer to that
cardinality question is negative, even with connectedness required.
-/

namespace MO498438

open Finset OMA.S_mo_498438

abbrev Block := Fin 16
abbrev Slot := Fin 8
abbrev Vertex := Block × (Slot ⊕ Slot)
abbrev Edge := Block × Slot × Slot

def left (e : Edge) : Vertex := (e.1, .inl e.2.1)

def right (e : Edge) : Vertex :=
  (if e.2.1 = 0 ∧ e.2.2 = 0 then e.1 + 1 else e.1, .inr e.2.2)

def incident (v : Vertex) (e : Edge) : Prop := left e = v ∨ right e = v

instance (v : Vertex) (e : Edge) : Decidable (incident v e) := by
  unfold incident
  infer_instance

theorem endpoints_injective : Function.Injective (fun e : Edge => (left e, right e)) := by
  rintro ⟨b, i, j⟩ ⟨b', i', j'⟩ h
  have hLeft := congrArg Prod.fst h
  have hRight := congrArg (fun p : Vertex × Vertex => p.2.2) h
  simp [left] at hLeft
  simp [right] at hRight
  rcases hLeft with ⟨rfl, rfl⟩
  subst j'
  rfl

theorem vertex_degree (v : Vertex) : (univ.filter (incident v)).card = 8 := by
  rcases v with ⟨b, i | j⟩
  · have hs :
        (univ.filter (incident (b, .inl i)) : Finset Edge).card = (univ : Finset Slot).card := by
      apply Finset.card_bij (fun e _ => e.2.2)
      · simp
      · rintro ⟨a, x, y⟩ h ⟨a', x', y'⟩ h' he
        have hm := (Finset.mem_filter.mp h).2
        have hm' := (Finset.mem_filter.mp h').2
        simp [incident, left, right] at hm hm'
        rcases hm with ⟨rfl, rfl⟩
        rcases hm' with ⟨rfl, rfl⟩
        cases he
        rfl
      · intro y hy
        refine ⟨(b, i, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
    simpa using hs
  · have hs :
        (univ.filter (incident (b, .inr j)) : Finset Edge).card = (univ : Finset Slot).card := by
      apply Finset.card_bij (fun e _ => e.2.1)
      · simp
      · rintro ⟨a, x, y⟩ h ⟨a', x', y'⟩ h' he
        change x = x' at he
        subst x'
        have hm := (Finset.mem_filter.mp h).2
        have hm' := (Finset.mem_filter.mp h').2
        simp [incident, left, right] at hm hm'
        rcases hm with ⟨hp, rfl⟩
        rcases hm' with ⟨hp', rfl⟩
        by_cases hx : x = 0 ∧ y' = 0
        · simp [hx] at hp hp'
          have ha : a = a' := add_right_cancel (hp.trans hp'.symm)
          subst a'
          rfl
        · simp [hx] at hp hp'
          subst a
          subst a'
          rfl
      · intro x hx
        let a := if x = 0 ∧ j = 0 then b - 1 else b
        have hadj : right (a, x, j) = (b, .inr j) := by
          by_cases h : x = 0 ∧ j = 0 <;> simp [right, a, h]
        exact ⟨(a, x, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hadj⟩, rfl⟩
    simpa using hs

theorem edge_count : Fintype.card Edge = 1024 := by
  simp [Fintype.card_prod]

theorem part_sizes : Fintype.card (Block × Slot) = 128 := by
  simp [Fintype.card_prod]

def graph : SimpleGraph Vertex where
  Adj u v := ∃ e : Edge, (left e = u ∧ right e = v) ∨ (right e = u ∧ left e = v)
  symm := by
    constructor
    rintro u v ⟨e, h | h⟩
    · exact ⟨e, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    rintro v ⟨e, h | h⟩
    · have he := congrArg Prod.snd (h.1.trans h.2.symm)
      cases he
    · have he := congrArg Prod.snd (h.1.trans h.2.symm)
      cases he

private theorem edge_adj (e : Edge) : graph.Adj (left e) (right e) :=
  ⟨e, Or.inl ⟨rfl, rfl⟩⟩

instance : DecidableRel graph.Adj := by
  intro u v
  change Decidable (∃ e : Edge, (left e = u ∧ right e = v) ∨ (right e = u ∧ left e = v))
  infer_instance

def side (v : Vertex) : Bool := v.2.elim (fun _ => false) (fun _ => true)

theorem graph_part_sizes (which : Bool) :
    (univ.filter (fun v : Vertex => side v = which)).card = 128 := by
  suffices he : (univ.filter (fun v : Vertex => side v = which)).card =
      (univ : Finset (Block × Slot)).card by
    exact he.trans part_sizes
  apply Finset.card_bij (fun v _ => (v.1, v.2.elim id id))
  · simp
  · rintro ⟨b, i | i⟩ hv ⟨b', j | j⟩ hv' he <;>
      have hs := (Finset.mem_filter.mp hv).2 <;>
      have hs' := (Finset.mem_filter.mp hv').2 <;>
      simp [side] at hs hs' he <;> simp_all
  · rintro ⟨b, i⟩ _
    cases which
    · exact ⟨(b, .inl i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · exact ⟨(b, .inr i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

theorem graph_bipartite {u v : Vertex} (h : graph.Adj u v) : side u ≠ side v := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [side, left, right]

private theorem reversed_endpoints_impossible (e e' : Edge) : left e ≠ right e' := by
  intro he
  have hb := congrArg side he
  simp [side, left, right] at hb

theorem graph_edge_count : graph.edgeFinset.card = 1024 := by
  classical
  rw [← edge_count, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun e _ => s(left e, right e))
  · intro e _
    exact SimpleGraph.mem_edgeFinset.mpr (edge_adj e)
  · intro e _ e' _ he
    rcases (Sym2.mk_eq_mk_iff (p := (left e, right e)) (q := (left e', right e'))).mp he with h | h
    · exact endpoints_injective h
    · exact False.elim (reversed_endpoints_impossible e e' (congrArg Prod.fst h))
  · intro x hx
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective x
    have hadj : graph.Adj u v := SimpleGraph.mem_edgeFinset.mp hx
    rcases hadj with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, Finset.mem_univ e, rfl⟩
    · exact ⟨e, Finset.mem_univ e, Sym2.eq_swap⟩

def other (v : Vertex) (e : Edge) : Vertex :=
  if left e = v then right e else left e

private theorem other_adj {v : Vertex} {e : Edge} (h : incident v e) :
    graph.Adj v (other v e) := by
  rcases h with h | h
  · subst v
    simpa [other] using edge_adj e
  · subst v
    simpa [other, reversed_endpoints_impossible] using (edge_adj e).symm

private theorem other_injective {v : Vertex} {e f : Edge} (he : incident v e) (hf : incident v f)
    (hef : other v e = other v f) : e = f := by
  rcases he with he | he <;> rcases hf with hf | hf
  · have hh : right e = right f := by simpa [other, he, hf] using hef
    exact endpoints_injective (Prod.ext (he.trans hf.symm) hh)
  · exact False.elim (reversed_endpoints_impossible e f (he.trans hf.symm))
  · exact False.elim (reversed_endpoints_impossible f e (hf.trans he.symm))
  · have hl := reversed_endpoints_impossible e e
    have hl' := reversed_endpoints_impossible f f
    rw [he] at hl
    rw [hf] at hl'
    have hh : left e = left f := by simpa [other, hl, hl'] using hef
    exact endpoints_injective (Prod.ext hh (he.trans hf.symm))

theorem graph_degree (v : Vertex) : graph.degree v = 8 := by
  suffices he : graph.degree v = (univ.filter (incident v)).card by
    exact he.trans (vertex_degree v)
  symm
  apply Finset.card_bij (fun e _ => other v e)
  · intro e he
    simpa using other_adj (Finset.mem_filter.mp he).2
  · intro e he f hf
    exact other_injective (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
  · intro u hu
    obtain ⟨e, h | h⟩ := (SimpleGraph.mem_neighborFinset (G := graph) v u).mp hu
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.1⟩,
        by simp [other, h.1, h.2]⟩
    · have hn : left e ≠ v := h.1 ▸ reversed_endpoints_impossible e e
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.1⟩,
        by rw [other, if_neg hn]; exact h.2⟩

private theorem in_block_adj (b : Block) (i j : Slot) (h : ¬(i = 0 ∧ j = 0)) :
    graph.Adj (b, .inl i) (b, .inr j) := by
  simpa [left, right, h] using edge_adj (b, i, j)

private theorem in_block_reachable (v : Vertex) :
    graph.Reachable (v.1, .inl 1) v := by
  rcases v with ⟨b, i | j⟩
  · exact ⟨.cons (in_block_adj b 1 1 (by decide))
      (.cons (in_block_adj b i 1 (fun h => (by decide : (1 : Slot) ≠ 0) h.2)).symm .nil)⟩
  · exact ⟨.cons (in_block_adj b 1 j (fun h => (by decide : (1 : Slot) ≠ 0) h.1)) .nil⟩

private theorem next_block_reachable (b : Block) :
    graph.Reachable (b, .inl 1) (b + 1, .inl 1) := by
  have bridge : graph.Adj (b, .inl 0) (b + 1, .inr 0) := by
    simpa [left, right] using edge_adj (b, 0, 0)
  exact (in_block_reachable (b, .inl 0)).trans
    ((SimpleGraph.Adj.reachable bridge).trans (in_block_reachable (b + 1, .inr 0)).symm)

private theorem block_reachable (b : Block) : graph.Reachable (0, .inl 1) (b, .inl 1) := by
  rcases b with ⟨n, hn⟩
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    let p : Block := ⟨n, by omega⟩
    have hnxt : p + 1 = (⟨n + 1, hn⟩ : Block) := by
      apply Fin.ext
      simp [Fin.val_add, p, Nat.mod_eq_of_lt hn]
    simpa [hnxt] using (ih (by omega)).trans (next_block_reachable p)

theorem graph_connected : graph.Connected := by
  constructor
  intro u v
  have pathU := (block_reachable u.1).trans (in_block_reachable u)
  have pathV := (block_reachable v.1).trans (in_block_reachable v)
  exact pathU.symm.trans pathV

def destination (orient : Edge → Bool) (e : Edge) : Vertex :=
  if orient e then right e else left e

def indegree (orient : Edge → Bool) (v : Vertex) : ℕ :=
  (univ.filter (fun e => destination orient e = v)).card

def heavy (orient : Edge → Bool) : Finset Vertex :=
  univ.filter fun v => 7 ≤ indegree orient v

def touching (b : Block) (e : Edge) : Prop := (left e).1 = b ∨ (right e).1 = b

instance (b : Block) (e : Edge) : Decidable (touching b e) := by
  unfold touching
  infer_instance

theorem block_edge_count (b : Block) : (univ.filter (touching b)).card = 65 := by
  let bridge : Edge := (b - 1, 0, 0)
  let own := univ.filter (fun e : Edge => e.1 = b)
  have hown : own.card = 64 := by
    have hs : own.card = (univ : Finset (Slot × Slot)).card := by
      apply Finset.card_bij (fun e _ => e.2)
      · simp
      · rintro ⟨a, i, j⟩ h ⟨a', i', j'⟩ h' he
        have hm := (Finset.mem_filter.mp h).2
        have hm' := (Finset.mem_filter.mp h').2
        change a = b at hm
        change a' = b at hm'
        subst a
        subst a'
        cases he
        rfl
      · intro w hw
        exact ⟨(b, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa [Fintype.card_prod] using hs
  have hbridge : bridge ∉ own := by
    intro hb
    have he : b - 1 = b := (Finset.mem_filter.mp hb).2
    have hz : (1 : Block) = 0 := by
      have h' := congrArg (fun x : Block => x + 1) he
      simp only [sub_add_cancel] at h'
      have heq : b + 0 = b + 1 := (add_zero b).trans h'
      exact (add_left_cancel heq).symm
    exact (by decide : (1 : Block) ≠ 0) hz
  have hEq : univ.filter (touching b) = insert bridge own := by
    ext e
    rcases e with ⟨a, i, j⟩
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [touching, left, right, own, bridge, eq_sub_iff_add_eq, or_comm]
    · simp [touching, left, right, own, bridge, h]
  rw [hEq, Finset.card_insert_of_notMem hbridge, hown]

theorem heavy_in_block (orient : Edge → Bool) (b : Block) :
    ((heavy orient).filter (fun v => v.1 = b)).card ≤ 9 := by
  let localHeavy := (heavy orient).filter (fun v => v.1 = b)
  have hlo : localHeavy.card * 7 ≤ ∑ v ∈ localHeavy, indegree orient v := by
    calc
      localHeavy.card * 7 = ∑ _v ∈ localHeavy, (7 : ℕ) := by
        exact (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        exact Finset.mem_filter.mp (Finset.mem_filter.mp hv).1 |>.2
  have hhi : ∑ v ∈ localHeavy, indegree orient v ≤ 65 := by
    unfold indegree
    rw [Finset.sum_card_fiberwise_eq_card_filter, ← block_edge_count b]
    apply Finset.card_le_card
    intro e he
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases h : orient e <;> simp_all [destination, touching]
  change localHeavy.card ≤ 9
  omega

theorem strong_upper_bound (orient : Edge → Bool) : (heavy orient).card ≤ 144 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _b : Block, 9 := Finset.sum_le_sum (fun b _ => heavy_in_block orient b)
    _ = 144 := by simp

theorem counterexample (orient : Edge → Bool) :
    (heavy orient).card < min ((Fintype.card Edge) / 7) (Fintype.card Vertex) := by
  have h := strong_upper_bound orient
  rw [edge_count]
  have : Fintype.card Vertex = 256 := by simp [Fintype.card_prod, Fintype.card_sum]
  rw [this]
  omega

abbrev IsOrientation := IsOrientationFor graph

private theorem destination_incident {orient : Edge → Bool} {e : Edge} {v : Vertex}
    (hd : destination orient e = v) : incident v e := by
  unfold destination at hd
  split at hd
  · exact Or.inr hd
  · exact Or.inl hd

private theorem indegree_eq (arc : Vertex → Vertex → Bool) (hArc : IsOrientation arc)
    (v : Vertex) :
    indegree (fun e => arc (left e) (right e)) v = orientationInDegree arc v := by
  unfold indegree orientationInDegree
  apply Finset.card_bij (fun e _ => other v e)
  · intro e he
    have hd := (Finset.mem_filter.mp he).2
    have alt := hArc.alternate (edge_adj e).symm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases ha : arc (left e) (right e)
    · have hv : left e = v := by simpa [destination, ha] using hd
      rw [← hv]
      simpa [other, ha] using alt
    · have hv : right e = v := by simpa [destination, ha] using hd
      rw [← hv, other, if_neg (reversed_endpoints_impossible e e)]
      exact ha
  · intro e he f hf hef
    exact other_injective (destination_incident (Finset.mem_filter.mp he).2)
      (destination_incident (Finset.mem_filter.mp hf).2) hef
  · intro u hu
    have hau := (Finset.mem_filter.mp hu).2
    rcases hArc.support hau with ⟨e, h | h⟩
    · have hv : arc (left e) (right e) = true := by simpa only [h.1, h.2] using hau
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [destination, if_pos hv]
        exact h.2
      · rw [← h.2, other, if_neg (reversed_endpoints_impossible e e)]
        exact h.1
    · have alt := hArc.alternate (edge_adj e)
      have hvu : arc (left e) (right e) = false := by simpa [h.1, h.2, hau] using alt
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [destination, hvu, Bool.false_eq_true, if_false]
        exact h.2
      · rw [other, if_pos h.2]
        exact h.1

theorem exact_cardinality_question (arc : Vertex → Vertex → Bool) (hArc : IsOrientation arc) :
    (univ.filter (fun v => 7 ≤ orientationInDegree arc v)).card <
      min (graph.edgeFinset.card / 7) (Fintype.card Vertex) := by
  rw [graph_edge_count, ← edge_count]
  simpa only [heavy, indegree_eq _ hArc] using counterexample (fun e => arc (left e) (right e))

theorem connected_counterexample :
    graph.Connected ∧ (∀ v, graph.degree v = 8) ∧
    (∀ {u v}, graph.Adj u v → side u ≠ side v) ∧
    (∀ which : Bool, (univ.filter (fun v : Vertex => side v = which)).card = 2 ^ 7) ∧
    (∀ arc, IsOrientation arc →
      (univ.filter (fun v => 7 ≤ orientationInDegree arc v)).card <
        min (graph.edgeFinset.card / 7) (Fintype.card Vertex)) := by
  exact ⟨graph_connected, graph_degree, graph_bipartite, graph_part_sizes, exact_cardinality_question⟩

end MO498438

theorem OMA.disproof : ¬ (OMA.S_mo_498438.RegistryClaim) := by
  intro h
  obtain ⟨arc, ha, hb⟩ := h MO498438.Vertex MO498438.graph 8 7 (by decide) (by decide)
    MO498438.graph_degree MO498438.side @MO498438.graph_bipartite MO498438.graph_part_sizes
  exact (ne_of_lt (MO498438.exact_cardinality_question arc ha)) hb
