module

public import Literal

@[expose] public section

namespace RainbowTen

def orderedEdge (a b : Vertex) : Edge :=
  if a < b then (a, b) else (b, a)

theorem orderedEdge_swap (a b : Vertex) : orderedEdge a b = orderedEdge b a := by
  rcases lt_trichotomy a b with h | h | h
  · simp [orderedEdge, h, asymm h]
  · subst b
    rfl
  · simp [orderedEdge, h, asymm h]

def mapEdge (p : Equiv.Perm Vertex) (e : Edge) : Edge :=
  orderedEdge (p e.1) (p e.2)

theorem orderedEdge_incident (a b v : Vertex) :
    incident (orderedEdge a b) v ↔ v = a ∨ v = b := by
  by_cases h : a < b <;> simp [orderedEdge, incident, h, or_comm]

theorem mapEdge_valid (p : Equiv.Perm Vertex) {e : Edge} (he : e ∈ validEdges) :
    mapEdge p e ∈ validEdges := by
  have hne := p.injective.ne (ne_of_lt (mem_validEdges.mp he))
  rw [mem_validEdges]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [mapEdge, orderedEdge, h]
  · simp [mapEdge, orderedEdge, h, asymm h]

theorem mapEdge_incident (p : Equiv.Perm Vertex) (e : Edge) (v : Vertex) :
    incident (mapEdge p e) (p v) ↔ incident e v := by
  rw [mapEdge, orderedEdge_incident]
  simp [incident]

theorem mapEdge_inv (p : Equiv.Perm Vertex) {e : Edge} (he : e ∈ validEdges) :
    mapEdge p.symm (mapEdge p e) = e := by
  have hold := mem_validEdges.mp he
  by_cases h : p e.1 < p e.2
  · simp [mapEdge, orderedEdge, h, hold]
  · simp [mapEdge, orderedEdge, h, asymm hold]

def relabel (p : Equiv.Perm Vertex) (c : Coloring) : Coloring :=
  fun e => c (mapEdge p.symm e)

theorem relabel_mapEdge (p : Equiv.Perm Vertex) (c : Coloring)
    {e : Edge} (he : e ∈ validEdges) : relabel p c (mapEdge p e) = c e := by
  simp [relabel, mapEdge_inv p he]

theorem relabel_class (p : Equiv.Perm Vertex) (c : Coloring) (i : Color) :
    colorClass (relabel p c) i = (colorClass c i).image (mapEdge p) := by
  ext e
  constructor
  · intro h
    obtain ⟨he, hc⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image.mpr ⟨mapEdge p.symm e,
      Finset.mem_filter.mpr ⟨mapEdge_valid p.symm he, hc⟩,
      mapEdge_inv p.symm he⟩
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he, hc⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨mapEdge_valid p he, (relabel_mapEdge p c he).trans hc⟩

theorem spanning_relabel (p : Equiv.Perm Vertex) {c : Coloring} (h : Spanning c) :
    Spanning (relabel p c) := by
  intro v i
  obtain ⟨e, he, hi⟩ := h (p.symm v) i
  refine ⟨mapEdge p e, ?_, ?_⟩
  · rw [relabel_class]
    exact Finset.mem_image_of_mem _ he
  · simpa using (mapEdge_incident p e (p.symm v)).mpr hi

theorem perfect_image (p : Equiv.Perm Vertex) {s : Finset Edge} (hs : Perfect s) :
    Perfect (s.image (mapEdge p)) := by
  constructor
  · intro e h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    exact mapEdge_valid p (hs.1 hd)
  · intro v
    obtain ⟨d, hd, unique⟩ := hs.2 (p.symm v)
    have hdv := (mapEdge_incident p d (p.symm v)).mpr hd.2
    refine ⟨mapEdge p d, ⟨Finset.mem_image_of_mem _ hd.1, by simpa using hdv⟩, ?_⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he.1
    have hfv : incident f (p.symm v) :=
      (mapEdge_incident p f (p.symm v)).mp (by simpa using he.2)
    rw [unique f ⟨hf,hfv⟩]

theorem rainbow_relabel (p : Equiv.Perm Vertex) {c : Coloring} :
    HasRainbowPerfect (relabel p c) ↔ HasRainbowPerfect c := by
  have lift (q : Equiv.Perm Vertex) (d : Coloring) :
      HasRainbowPerfect d → HasRainbowPerfect (relabel q d) := by
    rintro ⟨s, hs, hn, hi⟩
    refine ⟨s.image (mapEdge q), perfect_image q hs, ?_, ?_⟩
    · intro e hm
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hm
      simpa only [relabel_mapEdge q d (hs.1 hf)] using hn hf
    · intro e he f hf h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      simp only [relabel_mapEdge q d (hs.1 ha), relabel_mapEdge q d (hs.1 hb)] at h
      exact congrArg (mapEdge q) (hi ha hb h)
  refine ⟨?_, lift p c⟩
  rintro ⟨s, hs, hn, hi⟩
  obtain ⟨t, ht, htn, hti⟩ := lift p.symm (relabel p c) ⟨s, hs, hn, hi⟩
  refine ⟨t, ht, ?_, ?_⟩
  · intro e he
    simpa only [relabel, Equiv.symm_symm, mapEdge_inv p (ht.1 he)] using htn he
  · intro e he f hf h
    apply hti he hf
    simpa only [relabel, Equiv.symm_symm, mapEdge_inv p (ht.1 he),
      mapEdge_inv p (ht.1 hf)] using h

theorem endpoint_injective {s : Finset Edge} (h : Perfect s) :
    Function.Injective (endpoint (s := s)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ hval
  have inc : ∀ (e : s) (b : Bool), incident e.val (endpoint (e,b)) := by
    intro e b
    cases b <;> simp [endpoint, incident]
  obtain ⟨d, _, hd⟩ := h.2 (endpoint (e,b))
  have eq : e = f := Subtype.ext
    ( (hd e ⟨e.property, inc e b⟩).trans
      (hd f ⟨f.property, hval ▸ inc f c⟩).symm )
  subst f
  have hne := ne_of_lt (mem_validEdges.mp (h.1 e.property))
  have : b = c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (hne hval)
    · exact False.elim (hne hval.symm)
    · rfl
  subst c
  rfl

noncomputable def endpointEquiv {s : Finset Edge} (h : Perfect s) : (s × Bool) ≃ Vertex :=
  Equiv.ofBijective endpoint ⟨endpoint_injective h, endpoint_surjective fun v => (h.2 v).exists⟩

theorem perfect_card {s : Finset Edge} (h : Perfect s) : s.card = 5 := by
  have hcard : s.card * 2 = 10 := by
    simpa using Fintype.card_congr (endpointEquiv h)
  omega

def pairIndex (p : Fin 5 × Bool) : Vertex :=
  ⟨p.1.val * 2 + p.2.toNat, by have := p.1.isLt; cases p.2 <;> simp_all <;> omega⟩

theorem pairIndex_injective : Function.Injective pairIndex := by decide

theorem pairIndex_surjective : Function.Surjective pairIndex := by decide

noncomputable def pairEquiv : (Fin 5 × Bool) ≃ Vertex :=
  Equiv.ofBijective pairIndex ⟨pairIndex_injective, pairIndex_surjective⟩

def firstFactor : Finset Edge :=
  Finset.univ.image fun i : Fin 5 => (pairIndex (i, false), pairIndex (i, true))

theorem firstFactor_normalization {s : Finset Edge} (h : Perfect s) :
    ∃ p : Equiv.Perm Vertex, s.image (mapEdge p) = firstFactor := by
  let f₀ : s ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using perfect_card h)
  let f : s × Bool ≃ Fin 5 × Bool := Equiv.prodCongr f₀ (Equiv.refl Bool)
  let p := (endpointEquiv h).symm.trans (f.trans pairEquiv)
  have pEndpoint (a : s) (b : Bool) :
      p (endpoint (a,b)) = pairIndex (f₀ a, b) := by
    change p ((endpointEquiv h) (a,b)) = _
    simp [p, f, pairEquiv]
    rfl
  have himage (a : s) : mapEdge p a.val =
      (pairIndex (f₀ a, false), pairIndex (f₀ a, true)) := by
    have hf := pEndpoint a false
    have ht := pEndpoint a true
    change p a.val.1 = _ at hf
    change p a.val.2 = _ at ht
    have hh (i : Fin 5) : pairIndex (i,false) < pairIndex (i,true) := by
      change i.val * 2 + 0 < i.val * 2 + 1
      omega
    simp [mapEdge, orderedEdge, hf, ht, hh]
  refine ⟨p, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr
      ⟨f₀ ⟨a, ha⟩, Finset.mem_univ _, (himage ⟨a,ha⟩).symm⟩
  · intro he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    let a := f₀.symm j
    exact Finset.mem_image.mpr ⟨a.val, a.property, by simpa [a] using himage a⟩

#print axioms firstFactor_normalization
#print axioms rainbow_relabel

end RainbowTen
