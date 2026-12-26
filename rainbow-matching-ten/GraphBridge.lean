module

public import Permute

@[expose] public section

namespace RainbowTen

def sym (e : Edge) : Sym2 Vertex := s(e.1,e.2)

theorem sym_injective : Set.InjOn sym (↑validEdges : Set Edge) := by
  intro e he f hf heq
  rcases Sym2.mk_eq_mk_iff.mp heq with eq | eq
  · exact eq
  · have h₁ := mem_validEdges.mp he
    have h₂ := mem_validEdges.mp hf
    rw [eq] at h₁
    exact False.elim (asymm h₁ h₂)

theorem sym_ordered (a b : Vertex) : sym (orderedEdge a b) = s(a,b) := by
  by_cases h : a < b <;> simp [sym, orderedEdge, h, Sym2.eq_swap]

theorem valid_ordered {a b : Vertex} (h : a ≠ b) : orderedEdge a b ∈ validEdges := by
  rw [mem_validEdges]
  rcases lt_or_gt_of_ne h with hab | hab
  · simp [orderedEdge, hab]
  · simp [orderedEdge, asymm hab, hab]

def SpanningColors {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → Color) : Prop :=
  ∀ v k, ∃ e : G.edgeSet, v ∈ e.val ∧ c e = k

def RainbowPerfect {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → Color) : Prop :=
  ∃ m : Finset G.edgeSet, m.card = 5 ∧
    (∀ v : V, ∃! e : G.edgeSet, e ∈ m ∧ v ∈ e.val) ∧ Set.InjOn c ↑m

noncomputable def toColoring (G : SimpleGraph Vertex) (c : G.edgeSet → Color) : Coloring := by
  classical
  exact fun e => if h : sym e ∈ G.edgeSet then some (c ⟨sym e,h⟩) else none

theorem toColoring_class (G : SimpleGraph Vertex) (c : G.edgeSet → Color)
    (e : G.edgeSet) (p : Edge) (h : sym p = e.val) :
    toColoring G c p = some (c e) := by
  have hp : sym p ∈ G.edgeSet := h ▸ e.property
  unfold toColoring
  rw [dif_pos hp]
  exact congrArg (some ∘ c) (Subtype.ext h)

theorem toColoring_spanning {G : SimpleGraph Vertex} {c : G.edgeSet → Color}
    (h : SpanningColors G c) : Spanning (toColoring G c) := by
  intro v k
  obtain ⟨e, he, hcol⟩ := h v k
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he
  have hAdj : G.Adj v w := G.mem_edgeSet.mp (hw ▸ e.property)
  let p := orderedEdge v w
  have hp : p ∈ validEdges := valid_ordered hAdj.ne
  have heq : sym p = e.val := (sym_ordered v w).trans hw.symm
  refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, (orderedEdge_incident v w v).mpr (Or.inl rfl)⟩
  rw [toColoring_class G c e p heq, hcol]

theorem from_model {G : SimpleGraph Vertex} {c : G.edgeSet → Color}
    (h : HasRainbowPerfect (toColoring G c)) : RainbowPerfect G c := by
  classical
  obtain ⟨m, hm, hassigned, hcol⟩ := h
  have supported (e : m) : sym e.val ∈ G.edgeSet := by
    by_contra hn
    have h := hassigned e.property
    simp only [toColoring, dif_neg hn, Option.isSome_none, Bool.false_eq_true] at h
  let lift : m → G.edgeSet := fun e => ⟨sym e.val, supported e⟩
  have lift_inj : Function.Injective lift := by
    intro e f hef
    apply Subtype.ext
    exact sym_injective (hm.1 e.property) (hm.1 f.property) (congrArg Subtype.val hef)
  let selected : Finset G.edgeSet := m.attach.image lift
  have cardM : selected.card = 5 := by
    rw [show selected = m.attach.image lift from rfl,
      Finset.card_image_of_injective _ lift_inj, Finset.card_attach, perfect_card hm]
  refine ⟨selected, cardM, ?_, ?_⟩
  · intro v
    obtain ⟨e, he, uniq⟩ := hm.2 v
    let e' : m := ⟨e,he.1⟩
    refine ⟨lift e', ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩, ?_⟩
    · exact Sym2.mem_iff.mpr he.2
    · intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf.1
      have hg : incident g.val v := Sym2.mem_iff.mp hf.2
      exact congrArg lift (Subtype.ext (uniq g.val ⟨g.property,hg⟩))
  · intro e he f hf hef
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hf
    apply congrArg lift
    apply Subtype.ext
    apply hcol e'.property f'.property
    rw [toColoring_class G c (lift e') e'.val rfl, toColoring_class G c (lift f') f'.val rfl, hef]

theorem ten_vertex_graphs_of_model
    (check : ∀ c : Coloring, Spanning c → HasRainbowPerfect c)
    (G : SimpleGraph Vertex) (c : G.edgeSet → Color) (h : SpanningColors G c) :
    RainbowPerfect G c :=
  from_model (check (toColoring G c) (toColoring_spanning h))

theorem transport_rainbow {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (p : H ≃g G) (c : G.edgeSet → Color) :
    RainbowPerfect H (c ∘ p.toHom.mapEdgeSet) → RainbowPerfect G c := by
  classical
  let f := p.toHom.mapEdgeSet
  have fi : Function.Injective f := SimpleGraph.Hom.mapEdgeSet.injective p.toHom p.injective
  intro h
  obtain ⟨s,hs,hv,hc⟩ := h
  refine ⟨s.image f, (Finset.card_image_of_injective _ fi).trans hs, ?_, ?_⟩
  · intro v
    obtain ⟨e,he,uniq⟩ := hv (p.symm v)
    refine ⟨f e, ⟨Finset.mem_image_of_mem _ he.1, ?_⟩, ?_⟩
    · exact Sym2.mem_map.mpr ⟨p.symm v,he.2,p.apply_symm_apply v⟩
    · intro g hg
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hg.1
      obtain ⟨v', hv', hp⟩ := Sym2.mem_map.mp hg.2
      have heq : v' = p.symm v := p.injective (hp.trans (p.apply_symm_apply v).symm)
      exact congrArg f (uniq d ⟨hd,heq ▸ hv'⟩)
  · intro e he f' hf eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg f (hc ha hb eq)

theorem transport_spanning {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (p : H ≃g G) (c : G.edgeSet → Color)
    (h : SpanningColors G c) : SpanningColors H (c ∘ p.toHom.mapEdgeSet) := by
  intro v k
  obtain ⟨e,he,hc⟩ := h (p v) k
  let e' := p.symm.toHom.mapEdgeSet e
  refine ⟨e', Sym2.mem_map.mpr ⟨p v, he, p.symm_apply_apply v⟩, ?_⟩
  have eq : p.toHom.mapEdgeSet e' = e := by
    apply Subtype.ext
    change (e.val.map p.symm).map p = e.val
    rw [Sym2.map_map]
    have eq' : p ∘ p.symm = id := funext p.apply_symm_apply
    rw [eq', Sym2.map_id]
    rfl
  simpa only [Function.comp_apply, eq] using hc

theorem arbitrary_ten_vertex_graphs_of_model
    (check : ∀ c : Coloring, Spanning c → HasRainbowPerfect c)
    {V : Type*} [Fintype V] (size : Fintype.card V = 10)
    (G : SimpleGraph V) (c : G.edgeSet → Color) (h : SpanningColors G c) :
    RainbowPerfect G c := by
  let f : Vertex ≃ V := (Fintype.equivFinOfCardEq size).symm
  let p := SimpleGraph.Iso.comap f G
  exact transport_rainbow p c
    (ten_vertex_graphs_of_model check (G.comap f) (c ∘ p.toHom.mapEdgeSet)
      (transport_spanning p c h))

#print axioms arbitrary_ten_vertex_graphs_of_model

end RainbowTen
