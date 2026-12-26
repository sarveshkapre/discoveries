module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

open OMA.S_oeis_a136564

namespace StableDigraph

theorem component_positive (p : Component) : 0 < numArcs p := by
  induction p using Quotient.ind
  exact ‹RawComponent›.positive

private theorem raw_vertex_bound (p : RawComponent) : p.v ≤ p.m + 1 := by
  classical
  let pairs : Finset (Sym2 (Fin p.v)) := Finset.univ.image
    (fun k : Fin p.m => s((p.arc k).1,(p.arc k).2))
  have hsub : (skeleton p.arc).edgeFinset ⊆ pairs := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ha : (skeleton p.arc).Adj i j := by simpa using he
      obtain ⟨_,k,hk⟩ := ha
      refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
      rcases hk with h|h
      · rw [h]
      · rw [h,Sym2.eq_swap]
  have hc := p.connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hc
  have hs := Finset.card_le_card hsub
  have hb : pairs.card ≤ p.m := by
    simpa [pairs] using Finset.card_image_le (s := (Finset.univ : Finset (Fin p.m)))
      (f := fun k => s((p.arc k).1,(p.arc k).2))
  omega

theorem component_vertex_bound (p : Component) :
    numVertices p ≤ numArcs p + 1 := by
  induction p using Quotient.ind
  exact raw_vertex_bound _

def unitRaw : RawComponent where
  v := 2
  m := 1
  arc := fun _ => (0,1)
  connected := by
    refine ⟨?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (⟨by decide,0,Or.inl rfl⟩ : (skeleton (fun _ : Fin 1 => (0,1))).Adj 0 1)
    · exact SimpleGraph.Adj.reachable (⟨by decide,0,Or.inr rfl⟩ : (skeleton (fun _ : Fin 1 => (0,1))).Adj 1 0)
    · exact SimpleGraph.Reachable.refl _
  positive := by decide

/-- The single nonloop arc is the sole component of deficit zero. -/
def unitComponent : Component := Quotient.mk componentSetoid unitRaw

@[simp] theorem unit_arcs : numArcs unitComponent = 1 := rfl
@[simp] theorem unit_vertices : numVertices unitComponent = 2 := rfl

def deficit (p : Component) : ℕ := 2 * numArcs p - numVertices p

theorem deficit_add_vertices (p : Component) : deficit p + numVertices p = 2 * numArcs p := by
  have := component_positive p
  have := component_vertex_bound p
  unfold deficit
  omega

private theorem raw_unit (p : RawComponent) (hm : p.m = 1) (hv : p.v = 2) :
    Quotient.mk componentSetoid p = unitComponent := by
  rcases p with ⟨v,m,a,hc,hp⟩
  change m = 1 at hm
  change v = 2 at hv
  subst m; subst v
  change (skeleton a).Connected at hc
  have hne : (a 0).1 ≠ (a 0).2 := by
    intro he
    have hb : skeleton a = ⊥ := by
      ext i j
      simp only [SimpleGraph.bot_adj, iff_false]
      rintro ⟨hd,k,hk⟩
      have h0 : k = 0 := Subsingleton.elim _ _
      subst k
      rcases hk with h|h <;> rw [h] at he
      · exact hd he
      · exact hd he.symm
    have hh := hc.preconnected (0 : Fin 2) 1
    rw [hb] at hh
    simp at hh
  apply Quotient.sound
  change ∃ e : Equiv.Perm (Fin 2), ∃ f : Equiv.Perm (Fin 1),
    ∀ i, Prod.map e e (a i) = (0,1)
  let e := Equiv.swap (a 0).1 0
  have hf : e (a 0).1 = 0 := Equiv.swap_apply_left ..
  have ht : e (a 0).2 = 1 := by
    have hp : e (a 0).2 ≠ 0 := by
      rw [←hf]
      exact e.injective.ne hne.symm
    exact Fin.eq_of_val_eq (by have := (e (a 0).2).isLt; omega)
  refine ⟨e, Equiv.refl _, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact Prod.ext hf ht

@[simp] theorem unit_deficit : deficit unitComponent = 0 := rfl

theorem deficit_zero_iff (p : Component) : deficit p = 0 ↔ p = unitComponent := by
  refine ⟨?_,fun h => h ▸ unit_deficit⟩
  intro hz
  have ha := deficit_add_vertices p
  have hb := component_vertex_bound p
  have hc := component_positive p
  have hm : numArcs p = 1 := by omega
  have hv : numVertices p = 2 := by omega
  induction p using Quotient.ind
  exact raw_unit _ hm hv

theorem core_arcs (p : Component) (h : p ≠ unitComponent) :
    numArcs p ≤ 2 * deficit p := by
  have h1 : 0 < deficit p := Nat.pos_of_ne_zero ((deficit_zero_iff p).not.mpr h)
  have h2 := component_vertex_bound p
  have h3 := deficit_add_vertices p
  omega


def totalDeficit (g : Digraph) : ℕ := (g.map deficit).sum

theorem totalDeficit_add_vertices (g : Digraph) :
    totalDeficit g + vertices g = 2 * arcs g := by
  induction g using Multiset.induction_on with
  | empty => simp [totalDeficit,vertices,arcs]
  | @cons p g ih =>
    have hp := deficit_add_vertices p
    simp [totalDeficit,vertices,arcs] at ih ⊢
    omega

theorem core_arcs_bound (g : Digraph) (h : unitComponent ∉ g) :
    arcs g ≤ 2 * totalDeficit g := by
  induction g using Multiset.induction_on with
  | empty => simp [arcs]
  | @cons p g ih =>
    rw [Multiset.mem_cons, not_or] at h
    have hp := core_arcs p (Ne.symm h.1)
    have hg := ih h.2
    simp [arcs,totalDeficit] at hg ⊢
    omega

noncomputable def trim (g : Digraph) : Digraph := by
  classical
  exact g.filter (· ≠ unitComponent)

def addUnits (count : ℕ) (g : Digraph) : Digraph :=
  Multiset.replicate count unitComponent + g

theorem unit_not_mem_trim (g : Digraph) : unitComponent ∉ trim g := by
  classical
  simp [trim]

theorem trim_full {g : Digraph} (h : unitComponent ∉ g) : trim g = g := by
  classical
  exact Multiset.filter_eq_self.mpr (fun a ha he => h (he ▸ ha))

theorem trim_addUnits (g : Digraph) (n : ℕ) : trim (addUnits n g) = trim g := by
  classical
  unfold addUnits trim
  rw [Multiset.filter_add, show
    (Multiset.replicate n unitComponent).filter (· ≠ unitComponent) = 0 from
      Multiset.filter_eq_nil.mpr (fun a ha hne => hne (Multiset.eq_of_mem_replicate ha))]
  simp

theorem arcs_addUnits (g : Digraph) (n : ℕ) : arcs (addUnits n g) = n + arcs g := by
  simp [addUnits,arcs]

theorem deficit_addUnits (g : Digraph) (n : ℕ) :
    totalDeficit (addUnits n g) = totalDeficit g := by
  simp [addUnits,totalDeficit]

theorem untrim (g : Digraph) :
    g = addUnits (arcs g - arcs (trim g)) (trim g) := by
  classical
  let gone := g.filter (· = unitComponent)
  have hf : trim g + gone = g := by
    have h := Multiset.filter_add_not (· ≠ unitComponent) g
    simpa [gone,trim] using h
  have hp : gone = Multiset.replicate gone.card unitComponent :=
    Multiset.eq_replicate_card.mpr (fun a ha => by
      change a ∈ g.filter (fun x => x = unitComponent) at ha
      exact (Multiset.mem_filter.mp ha).2)
  have he : g = addUnits gone.card (trim g) := calc
    g = trim g + gone := hf.symm
    _ = addUnits gone.card (trim g) := by simp only [addUnits,← hp, add_comm]
  have ha := congrArg arcs he
  rw [arcs_addUnits] at ha
  rw [show arcs g - arcs (trim g) = gone.card by omega]
  exact he

theorem trim_deficit (g : Digraph) : totalDeficit (trim g) = totalDeficit g := by
  have he := congrArg totalDeficit (untrim g)
  rwa [deficit_addUnits,eq_comm] at he

abbrev WithDeficit (n k : ℕ) :=
  {g : Digraph // arcs g = n ∧ totalDeficit g = k}

abbrev Reduced (k : ℕ) :=
  {g : Digraph // unitComponent ∉ g ∧ totalDeficit g = k}

noncomputable def reduceEquiv {n k : ℕ} (h : 2*k ≤ n) :
    WithDeficit n k ≃ Reduced k where
  toFun := fun g => ⟨trim g.1,unit_not_mem_trim _, (trim_deficit _).trans g.2.2⟩
  invFun := fun g => ⟨addUnits (n-arcs g.1) g.1,by
    rw [arcs_addUnits,deficit_addUnits]
    have hb := core_arcs_bound _ g.2.1
    rw [g.2.2] at hb
    exact ⟨by omega,g.2.2⟩⟩
  left_inv := by
    intro g
    apply Subtype.ext
    change addUnits (n-arcs (trim g.1)) (trim g.1) = g.1
    simpa only [g.2.1] using (untrim g.1).symm
  right_inv := by
    intro g
    apply Subtype.ext
    change trim (addUnits (n-arcs g.1) g.1) = g.1
    rw [trim_addUnits, trim_full g.2.1]

noncomputable def withDeficitEquiv {n k : ℕ} (hk : k ≤ 2*n) :
    {g : Digraph // arcs g = n ∧ vertices g = 2*n-k} ≃ WithDeficit n k :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro g
    change (arcs g = n ∧ vertices g = 2*n-k) ↔ (arcs g = n ∧ totalDeficit g = k)
    have hg := totalDeficit_add_vertices g
    omega)

theorem stabilization (n k : ℕ) (h : 2*k ≤ n) :
    graphCount n (2*n-k) = graphCount (2*k) (3*k) := by
  have hk : k ≤ 2*n := by omega
  have hk' : k ≤ 2*(2*k) := by omega
  have he : 2*(2*k)-k = 3*k := by omega
  unfold graphCount
  rw [← he]
  exact Nat.card_congr ((withDeficitEquiv hk).trans ((reduceEquiv h).trans
    ((reduceEquiv (n := 2*k) (k := k) (le_refl _)).symm.trans (withDeficitEquiv hk').symm)))

private theorem arcs_zero (g : Digraph) (h : arcs g = 0) : g = 0 := by
  induction g using Multiset.induction_on with
  | empty => rfl
  | @cons p g ih =>
    have hp := component_positive p
    simp [arcs] at h
    omega

private theorem empty_count : graphCount 0 0 = 1 := by
  let : Unique {g : Digraph // arcs g = 0 ∧ vertices g = 0} :=
    ⟨⟨0, by simp [arcs,vertices]⟩,fun g => Subtype.ext (arcs_zero g.1 g.2.1)⟩
  exact Nat.card_unique

end StableDigraph

theorem OMA.solution : OMA.S_oeis_a136564.RegistryClaim := by
  intro n k hn h
  rw [StableDigraph.stabilization n k h]
  by_cases hk : k = 0
  · simp [hk,a144047,StableDigraph.empty_count]
  · simp [hk,a144047]
