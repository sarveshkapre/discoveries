module

public import Encoding
public import Normalize

@[expose] public section

namespace RainbowTen

theorem mem_colorClass {c : Coloring} {i : Color} {e : Edge} :
    e ∈ colorClass c i ↔ e ∈ validEdges ∧ c e = some i := by
  simp [colorClass]

def restColors (a b d : Color) : Finset Color := Finset.univ \ {a,b,d}

theorem restColors_card {a b d : Color} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (restColors a b d).card = 5 := by
  have hcard : ({a,b,d} : Finset Color).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,had]),
      Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
  unfold restColors
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  decide

theorem mem_restColors {a b d i : Color} :
    i ∈ restColors a b d ↔ i ≠ a ∧ i ≠ b ∧ i ≠ d := by
  simp [restColors, not_or]

noncomputable def residual (c : Coloring) (a b d : Color)
    (p : (restColors a b d : Finset Color) ≃ Fin 5) (e : Edge) : Value :=
  match c e with
  | none => 0
  | some i => if hi : i ∈ restColors a b d then (p ⟨i,hi⟩).succ else 0

private theorem residual_value_of_class {c : Coloring} {a b d i : Color}
    {p : (restColors a b d : Finset Color) ≃ Fin 5} {e : Edge}
    (hi : i ∈ restColors a b d) (he : c e = some i) :
    residual c a b d p e = (p ⟨i,hi⟩).succ := by
  simp [residual, he, hi]

theorem residualCounterexample_of_coloring (c : Coloring)
    (hc : Spanning c) (hfail : ¬ HasRainbowPerfect c)
    (a b d : Color) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ x : Edge → Value, ResidualCounterexample ⟨colorClass c a, colorClass c b,
      colorClass c d⟩ x := by
  let p : (restColors a b d : Finset Color) ≃ Fin 5 :=
    Fintype.equivFinOfCardEq (by simpa using restColors_card hab had hbd)
  let t : Triple := ⟨colorClass c a, colorClass c b, colorClass c d⟩
  let x := residual c a b d p
  have tail_iff (s : Finset Edge) (e : Edge) :
      e ∈ t.tail s ↔ e ∈ s ∧
        (e ∉ colorClass c a ∧ e ∉ colorClass c b ∧ e ∉ colorClass c d) := by
    simp [t, Triple.tail, Triple.union, not_or]
  refine ⟨x, ?_, ?_⟩
  · intro v k hk
    let i := p.symm (k.pred hk)
    obtain ⟨e, he, hv⟩ := hc v i.val
    obtain ⟨hevalid, hec⟩ := mem_colorClass.mp he
    have hi := mem_restColors.mp i.property
    have not_mem (j : Color) (hn : i.val ≠ j) : e ∉ colorClass c j := by
      intro h
      exact hn (Option.some.inj (hec.symm.trans (mem_colorClass.mp h).2))
    refine ⟨e, (tail_iff _ _).mpr ⟨hevalid, not_mem _ hi.1,
      not_mem _ hi.2.1, not_mem _ hi.2.2⟩, hv, ?_⟩
    change residual c a b d p e = k
    rw [residual_value_of_class i.property hec]
    simp [i]
  · intro s hs ht
    by_contra hbad
    have nozero (e : Edge) (he : e ∈ t.tail s) : x e ≠ 0 :=
      fun hv => hbad (Or.inl ⟨e,he,hv⟩)
    have noeq (e f : Edge) (he : e ∈ t.tail s) (hf : f ∈ t.tail s)
        (hv : x e = x f) : e = f := by
      by_contra hn
      exact hbad (Or.inr ⟨e,he,f,hf,hn,hv⟩)
    have assigned (e : Edge) (he : e ∈ s) : ∃ k, c e = some k := by
      cases eq : c e with
      | some k => exact ⟨k, rfl⟩
      | none =>
        have hn (k : Color) : e ∉ colorClass c k := by simp [mem_colorClass,eq]
        have htail := (tail_iff s e).mpr ⟨he, hn _, hn _, hn _⟩
        exact False.elim (nozero e htail (by simp [x,residual,eq]))
    refine hfail ⟨s, hs, ?_, ?_⟩
    · intro e he
      obtain ⟨k,hk⟩ := assigned e he
      simp [hk]
    · intro e he f hf hef
      obtain ⟨i,hi⟩ := assigned e he
      have hfi : c f = some i := hef.symm.trans hi
      have unique (k : Color) (hk : i = k) (hcard : (s ∩ colorClass c k).card ≤ 1) :
          e = f := by
        subst k
        exact Finset.card_le_one_iff.mp hcard
          (Finset.mem_inter.mpr ⟨he,mem_colorClass.mpr ⟨hs.1 he,hi⟩⟩)
          (Finset.mem_inter.mpr ⟨hf,mem_colorClass.mpr ⟨hs.1 hf,hfi⟩⟩)
      by_cases hia : i = a
      · exact unique a hia ht.1
      by_cases hib : i = b
      · exact unique b hib ht.2.1
      by_cases hid : i = d
      · exact unique d hid ht.2.2
      have hor : i ∈ restColors a b d := mem_restColors.mpr ⟨hia,hib,hid⟩
      have nt (g : Edge) (hg : g ∈ s) (hgi : c g = some i) : g ∈ t.tail s := by
        have ng (k : Color) (hn : i ≠ k) : g ∉ colorClass c k := by
          intro h
          exact hn (Option.some.inj (hgi.symm.trans (mem_colorClass.mp h).2))
        exact (tail_iff s g).mpr ⟨hg, ng _ hia, ng _ hib, ng _ hid⟩
      apply noeq e f (nt e he hi) (nt f hf hfi)
      exact (residual_value_of_class hor hi).trans (residual_value_of_class hor hfi).symm

def Triple.normalized (case : Bool) (spec : List ℕ) : Triple :=
  ⟨firstFactor, secondFactor case, decodeEdges spec⟩

theorem normalized_counterexample (c : Coloring)
    (hc : Spanning c) (hfail : ¬ HasRainbowPerfect c) :
    ∃ case : Bool, ∃ spec ∈ thirdRepresentatives case, ∃ x : Edge → Value,
      ResidualCounterexample (Triple.normalized case spec) x := by
  obtain ⟨a,b,d,hab,had,hbd,ha,hb,hd⟩ := three_perfect_colors c hc
  obtain ⟨p,hp⟩ := firstFactor_normalization ha
  let c₁ := relabel p c
  have ha₁ : colorClass c₁ a = firstFactor := (relabel_class p c a).trans hp
  have hb₁ : Perfect (colorClass c₁ b) := by
    rw [relabel_class p c b]
    exact perfect_image _ hb
  have hd₁ : Perfect (colorClass c₁ d) := by
    rw [relabel_class p c d]
    exact perfect_image _ hd
  have hab₁ : Disjoint firstFactor (colorClass c₁ b) := by
    rw [←ha₁]
    exact colorClass_disjoint c₁ hab
  obtain ⟨case,q,hq₁,hq₂⟩ := secondNormalization hb₁ hab₁
  let c₂ := relabel q c₁
  have ha₂ : colorClass c₂ a = firstFactor := by
    rw [relabel_class q c₁ a, ha₁, hq₁]
  have hb₂ : colorClass c₂ b = secondFactor case :=
    (relabel_class q c₁ b).trans hq₂
  have hd₂ : Perfect (colorClass c₂ d) := by
    rw [relabel_class q c₁ d]
    exact perfect_image _ hd₁
  have hdis : Disjoint (firstFactor ∪ secondFactor case) (colorClass c₂ d) := by
    rw [←ha₂, ←hb₂]
    exact (Finset.disjoint_union_left).mpr
      ⟨colorClass_disjoint c₂ had, colorClass_disjoint c₂ hbd⟩
  obtain ⟨spec, hmem, r, hswap, hr₃⟩ := thirdNormalization case hd₂ hdis
  let c₃ := relabel r c₂
  have hc₃ : Spanning c₃ :=
    spanning_relabel r (spanning_relabel q (spanning_relabel p hc))
  have hf₃ : ¬ HasRainbowPerfect c₃ :=
    fun h => hfail ((rainbow_relabel p).mp ((rainbow_relabel q).mp ((rainbow_relabel r).mp h)))
  have hd₃ : colorClass c₃ d = decodeEdges spec :=
    (relabel_class r c₂ d).trans hr₃
  refine ⟨case, spec, hmem, ?_⟩
  rcases hswap with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have ha₃ : colorClass c₃ a = firstFactor := by
      rw [relabel_class r c₂ a, ha₂, h₁]
    have hb₃ : colorClass c₃ b = secondFactor case := by
      rw [relabel_class r c₂ b, hb₂, h₂]
    obtain ⟨x,hx⟩ := residualCounterexample_of_coloring c₃ hc₃ hf₃ a b d hab had hbd
    exact ⟨x, by simpa only [Triple.normalized, ha₃, hb₃, hd₃] using hx⟩
  · have ha₃ : colorClass c₃ a = secondFactor case := by
      rw [relabel_class r c₂ a, ha₂, h₁]
    have hb₃ : colorClass c₃ b = firstFactor := by
      rw [relabel_class r c₂ b, hb₂, h₂]
    obtain ⟨x,hx⟩ := residualCounterexample_of_coloring c₃ hc₃ hf₃ b a d hab.symm hbd had
    exact ⟨x, by simpa only [Triple.normalized, ha₃, hb₃, hd₃] using hx⟩

#print axioms normalized_counterexample

end RainbowTen
