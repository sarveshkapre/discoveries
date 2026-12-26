module

public import Enumerate
public import ListCNF

@[expose] public section

namespace RainbowTen


abbrev Value := Fin 6

structure Triple where
  first : Finset Edge
  second : Finset Edge
  third : Finset Edge

def Triple.union (t : Triple) : Finset Edge :=
  t.first ∪ t.second ∪ t.third

def Triple.admits (t : Triple) (s : Finset Edge) : Prop :=
  (s ∩ t.first).card ≤ 1 ∧ (s ∩ t.second).card ≤ 1 ∧ (s ∩ t.third).card ≤ 1

instance (t : Triple) (s : Finset Edge) : Decidable (t.admits s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Triple.tail (t : Triple) (s : Finset Edge) : Finset Edge :=
  s \ t.union

def ResidualCounterexample (t : Triple) (x : Edge → Value) : Prop :=
  (∀ (v : Vertex) (k : Value), k ≠ 0 →
    ∃ e ∈ t.tail validEdges, incident e v ∧ x e = k) ∧
  ∀ s : Finset Edge, Perfect s → t.admits s →
    (∃ e ∈ t.tail s, x e = 0) ∨
      ∃ e ∈ t.tail s, ∃ f ∈ t.tail s, e ≠ f ∧ x e = x f

def edgeCode (e : Edge) : ℕ := 10 * e.1.val + e.2.val

theorem edgeCode_lt (e : Edge) : edgeCode e < 100 := by
  unfold edgeCode
  have h₁ := e.1.isLt
  have h₂ := e.2.isLt
  omega

theorem edgeCode_injective : Function.Injective edgeCode := by
  intro e f h
  have he₁ := e.1.isLt
  have he₂ := e.2.isLt
  have hf₁ := f.1.isLt
  have hf₂ := f.2.isLt
  unfold edgeCode at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

inductive Var
  | color (e : Edge) (k : Value)
  | equality (e f : Edge)
  deriving DecidableEq

def Var.id : Var → ℕ
  | .color e k => 6 * edgeCode e + k.val
  | .equality e f => 600 + 100 * edgeCode e + edgeCode f

theorem Var.id_injective : Function.Injective Var.id := by
  intro x y h
  cases x with
  | color e k =>
    have he := edgeCode_lt e
    have hk := k.isLt
    cases y with
    | color f l =>
      have hl := l.isLt
      simp only [Var.id] at h
      have r₁ : e = f := edgeCode_injective (by omega)
      have r₂ : k = l := Fin.ext (by omega)
      simp [r₁, r₂]
    | equality f g => simp only [Var.id] at h; omega
  | equality e f =>
    cases y with
    | color g k =>
      have hg := edgeCode_lt g
      have hk := k.isLt
      simp only [Var.id] at h
      omega
    | equality g h' =>
      have hf := edgeCode_lt f
      have hh := edgeCode_lt h'
      simp only [Var.id] at h
      have r₁ : e = g := edgeCode_injective (by omega)
      have r₂ : f = h' := edgeCode_injective (by omega)
      simp [r₁, r₂]

def valuation (x : Edge → Value) : Var → Bool
  | .color e k => decide (x e = k)
  | .equality e f => decide (x e = x f)

def verticesList : List Vertex := List.finRange 10

def valuesList : List Value := List.finRange 6

def edgesList : List Edge :=
  verticesList.flatMap fun a =>
    verticesList.filterMap fun b => if a < b then some (a,b) else none

theorem mem_edgesList {e : Edge} : e ∈ edgesList ↔ e ∈ validEdges := by
  rcases e with ⟨a,b⟩
  simp only [edgesList, List.mem_flatMap, List.mem_filterMap, verticesList, List.mem_finRange,
    true_and, mem_validEdges]
  constructor
  · rintro ⟨x,y,h⟩
    split at h
    · simp_all
    · simp_all
  · intro h
    exact ⟨a,b, by simp [h]⟩

def Triple.edges (t : Triple) : List Edge :=
  edgesList.filter fun e => decide (e ∉ t.union)

theorem mem_tripleEdges {t : Triple} {e : Edge} : e ∈ t.edges ↔ e ∈ t.tail validEdges := by
  simp [Triple.edges, Triple.tail, List.mem_filter, mem_edgesList, Finset.mem_sdiff]

def Triple.residualEdges (t : Triple) (s : Finset Edge) : List Edge :=
  t.edges.filter fun e => decide (e ∈ s)

theorem mem_residualEdges {t : Triple} {s : Finset Edge} {e : Edge}
    (h : s ⊆ validEdges) : e ∈ t.residualEdges s ↔ e ∈ t.tail s := by
  simp only [Triple.residualEdges, List.mem_filter, decide_eq_true_eq, mem_tripleEdges,
    Triple.tail, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨_,hn⟩,he⟩ => ⟨he,hn⟩, fun ⟨he,hn⟩ => ⟨⟨h he,hn⟩,he⟩⟩

def edgePairs (es : List Edge) : List (Edge × Edge) :=
  es.flatMap fun e =>
    es.filterMap fun f => if edgeCode e < edgeCode f then some (e,f) else none

theorem mem_edgePairs {es : List Edge} {e f : Edge} :
    (e,f) ∈ edgePairs es ↔ e ∈ es ∧ f ∈ es ∧ edgeCode e < edgeCode f := by
  simp only [edgePairs, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    split at hab
    · simp_all
    · simp_all
  · rintro ⟨he,hf,hlt⟩
    exact ⟨e,he,f,hf,by simp [hlt]⟩

abbrev Clause := CNF.Clause Var

def chooseClauses (t : Triple) : List Clause :=
  t.edges.flatMap fun e =>
    [valuesList.map fun k => (.color e k,true)] ++
      (valuesList.flatMap fun k =>
        (valuesList.filter fun l => k < l).map fun l =>
          [(.color e k,false),(.color e l,false)])

def supportClauses (t : Triple) : List Clause :=
  verticesList.flatMap fun v =>
    (valuesList.filter fun k => k != 0).map fun k =>
      (t.edges.filter fun e => incident e v).map fun e => (.color e k,true)

def longCandidates (t : Triple) : List (Finset Edge) :=
  allMatchings.filter fun s => decide (t.admits s) && (t.residualEdges s).length > 2

def equalityPairs (t : Triple) : List (Edge × Edge) :=
  ((longCandidates t).flatMap fun s => edgePairs (t.residualEdges s)).eraseDups

def equalityClauses (t : Triple) : List Clause :=
  (equalityPairs t).flatMap fun (e,f) =>
    valuesList.map fun k =>
      [(.equality e f,false),(.color e k,false),(.color f k,true)]

def blockingClause (t : Triple) (s : Finset Edge) : Clause :=
  let es := t.residualEdges s
  (es.map fun e => (.color e 0,true)) ++
    ((edgePairs es).map fun (e,f) => (.equality e f,true))

def blockingClauses (t : Triple) : List Clause :=
  (longCandidates t).map (blockingClause t)

def nonzeroValues : List Value := valuesList.filter fun k => k != 0

def twoTailClauses (t : Triple) : List Clause :=
  (allMatchings.filter fun s => decide (t.admits s)).flatMap fun s =>
    match t.residualEdges s with
    | [e,f] =>
      nonzeroValues.flatMap fun k =>
        (nonzeroValues.filter (· != k)).map fun l => [(.color e k,false),(.color f l,false)]
    | _ => []

def formula (t : Triple) : CNF Var :=
  ⟨(chooseClauses t ++ supportClauses t ++ twoTailClauses t ++ equalityClauses t ++
    blockingClauses t).toArray⟩

def numbered (t : Triple) : CNF ℕ := (formula t).relabel Var.id

theorem clause_of_mem {assignment : Var → Bool} {cl : Clause} {l : Var × Bool}
    (hm : l ∈ cl) (hv : assignment l.1 = l.2) : cl.eval assignment = true := by
  rw [CNF.Clause.eval, List.any_eq_true]
  exact ⟨l, hm, beq_iff_eq.mpr hv⟩

theorem satisfies_choose (t : Triple) (x : Edge → Value) :
    ∀ cl ∈ chooseClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [chooseClauses, List.mem_flatMap, List.mem_append, List.mem_singleton,
    List.mem_map, List.mem_filter] at hcl
  obtain ⟨e, _, h | ⟨k, _, l, ⟨_, hkl⟩, h⟩⟩ := hcl
  · subst cl
    exact clause_of_mem (List.mem_map.mpr ⟨x e, List.mem_finRange _, rfl⟩) (by simp [valuation])
  · subst cl
    have hkl' : k < l := by simpa using hkl
    by_cases hx : x e = k
    · have hl : x e ≠ l := fun h => (ne_of_lt hkl') (hx.symm.trans h)
      exact clause_of_mem (l := (.color e l, false)) (by simp) (show valuation x (.color e l) = false by simp [valuation,hl])
    · exact clause_of_mem (l := (.color e k, false)) (by simp) (show valuation x (.color e k) = false by simp [valuation,hx])

theorem satisfies_support (t : Triple) (x : Edge → Value) (h : ResidualCounterexample t x) :
    ∀ cl ∈ supportClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [supportClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
  obtain ⟨v, _, k, ⟨_, hk⟩, rfl⟩ := hcl
  have hk' : k ≠ 0 := by simpa using hk
  obtain ⟨e, he, hv, hx⟩ := h.1 v k hk'
  exact clause_of_mem
    (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem_tripleEdges.mpr he, by simpa using hv⟩,rfl⟩)
    (show valuation x (.color e k) = true by simp [valuation,hx])

theorem satisfies_equalities (t : Triple) (x : Edge → Value) :
    ∀ cl ∈ equalityClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [equalityClauses, List.mem_flatMap, List.mem_map] at hcl
  obtain ⟨⟨e,f⟩, _, k, _, rfl⟩ := hcl
  by_cases hef : x e = x f
  · by_cases hek : x e = k
    · have hf : x f = k := hef.symm.trans hek
      exact clause_of_mem (l := (.color f k, true)) (by simp) (show valuation x (.color f k) = true by simp [valuation,hf])
    · exact clause_of_mem (l := (.color e k, false)) (by simp) (show valuation x (.color e k) = false by simp [valuation,hek])
  · exact clause_of_mem (l := (.equality e f, false)) (by simp) (show valuation x (.equality e f) = false by simp [valuation,hef])

theorem satisfies_blocking (t : Triple) (x : Edge → Value) (h : ResidualCounterexample t x) :
    ∀ cl ∈ blockingClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [blockingClauses, longCandidates, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, mem_allMatchings] at hcl
  obtain ⟨s, ⟨hs, ha, _⟩, rfl⟩ := hcl
  have impossible := h.2 s hs ha
  rcases impossible with ⟨e,he,hx⟩ | ⟨e,he,f,hf,hn,hx⟩
  · exact clause_of_mem
      (List.mem_append_left _ (List.mem_map.mpr ⟨e,(mem_residualEdges hs.1).mpr he,rfl⟩))
      (show valuation x (.color e 0) = true by simp [valuation,hx])
  · have witness (a b : Edge) (ha : a ∈ t.tail s) (hb : b ∈ t.tail s)
        (hlt : edgeCode a < edgeCode b) (hval : x a = x b) :
        (blockingClause t s).eval (valuation x) = true := by
      apply clause_of_mem
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨(a,b), mem_edgePairs.mpr
          ⟨(mem_residualEdges hs.1).mpr ha,(mem_residualEdges hs.1).mpr hb,hlt⟩, rfl⟩
      · exact show valuation x (.equality a b) = true by simp [valuation,hval]
    rcases lt_or_gt_of_ne (edgeCode_injective.ne hn) with hlt | hlt
    · exact witness e f he hf hlt hx
    · exact witness f e hf he hlt hx.symm

theorem satisfies_twoTail (t : Triple) (x : Edge → Value) (h : ResidualCounterexample t x) :
    ∀ cl ∈ twoTailClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [twoTailClauses, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    mem_allMatchings] at hcl
  obtain ⟨s, ⟨hs,ha⟩, hr⟩ := hcl
  split at hr
  next e f hpair =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hr
    obtain ⟨k,hk,l,⟨hl,hn⟩,rfl⟩ := hr
    have nzOf (v : Value) (hv : v ∈ nonzeroValues) : v ≠ 0 := by
      simpa [nonzeroValues] using (List.mem_filter.mp hv).2
    by_cases he : x e = k
    · by_cases hf : x f = l
      · exfalso
        have neq : l ≠ k := by simpa using hn
        have mem (g : Edge) (hg : g ∈ t.tail s) : g = e ∨ g = f := by
          have hmem := (mem_residualEdges hs.1).mpr hg
          simpa [hpair] using hmem
        rcases h.2 s hs ha with ⟨g,hg,hzero⟩ | ⟨g,hg,j,hj,hgj,heq⟩
        · rcases mem g hg with rfl | rfl
          · exact nzOf k hk (he.symm.trans hzero)
          · exact nzOf l hl (hf.symm.trans hzero)
        · rcases mem g hg with rfl | rfl <;> rcases mem j hj with rfl | rfl
          · exact hgj rfl
          · exact neq (hf.symm.trans (heq.symm.trans he))
          · exact neq (hf.symm.trans (heq.trans he))
          · exact hgj rfl
      · exact clause_of_mem (l := (.color f l,false)) (by simp)
          (show valuation x (.color f l) = false by simp [valuation,hf])
    · exact clause_of_mem (l := (.color e k,false)) (by simp)
        (show valuation x (.color e k) = false by simp [valuation,he])
  next => simp at hr

theorem formula_satisfiable (t : Triple) (x : Edge → Value)
    (h : ResidualCounterexample t x) : CNF.Sat (valuation x) (formula t) := by
  change (formula t).eval (valuation x) = true
  simp only [CNF.eval, formula, List.all_toArray, List.all_eq_true, List.mem_append]
  intro cl hcl
  rcases hcl with (((hc | hc) | hc) | hc) | hc
  · exact satisfies_choose t x cl hc
  · exact satisfies_support t x h cl hc
  · exact satisfies_twoTail t x h cl hc
  · exact satisfies_equalities t x cl hc
  · exact satisfies_blocking t x h cl hc

theorem noCounterexample_of_unsat (t : Triple) (h : (numbered t).Unsat)
    (x : Edge → Value) : ¬ ResidualCounterexample t x := by
  intro hx
  have hs := formula_satisfiable t x hx
  have hu : (formula t).Unsat :=
    (CNF.unsat_relabel_iff (fun _ _ he => Var.id_injective he)).mp h
  exact Bool.noConfusion ((hu (valuation x)).symm.trans hs)

#print axioms noCounterexample_of_unsat

end RainbowTen
