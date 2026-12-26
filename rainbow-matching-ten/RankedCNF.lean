module

public import Anchor
public import Normalize

@[expose] public section

namespace RainbowTen


def preceding (k : Value) : Value :=
  ⟨k.val - 1, by have := k.isLt; omega⟩

def rankClauses (t : Triple) : List Clause :=
  (anchorEdges t).flatMap fun e =>
    (valuesList.filter fun k => 2 ≤ k.val).map fun k =>
      (.color e k,false) :: ((anchorEdges t).filter fun f => edgeCode f < edgeCode e).map
        (fun f => (.color f (preceding k),true))

theorem satisfies_rank (t : Triple) (x : Edge → Value) (h : RankedAtZero t x) :
    ∀ cl ∈ rankClauses t, cl.eval (valuation x) = true := by
  intro cl hcl
  simp only [rankClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
  obtain ⟨e,he,k,⟨_,hk⟩,rfl⟩ := hcl
  by_cases hx : x e = k
  · obtain ⟨f,hf,hlt,hx'⟩ := h e he k (of_decide_eq_true hk) hx
    have hf' : x f = preceding k := Fin.ext (by unfold preceding; simp; omega)
    apply clause_of_mem (l := (.color f (preceding k),true))
    · apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨f,List.mem_filter.mpr
        ⟨hf,decide_eq_true hlt⟩,rfl⟩
    · show valuation x (.color f (preceding k)) = true
      simp [valuation,hf']
  · exact clause_of_mem (l := (.color e k,false)) (by simp)
      (show valuation x (.color e k) = false by simp [valuation,hx])

def rankedFormula (t : Triple) : CNF Var :=
  ⟨(chooseClauses t ++ supportClauses t ++ rankClauses t ++ twoTailClauses t ++
    equalityClauses t ++ blockingClauses t).toArray⟩

def numberedRanked (t : Triple) : CNF ℕ := (rankedFormula t).relabel Var.id

theorem rankedSatisfiable (t : Triple) (x : Edge → Value)
    (h : ResidualCounterexample t x) (hr : RankedAtZero t x) :
    CNF.Sat (valuation x) (rankedFormula t) := by
  change (rankedFormula t).eval (valuation x) = true
  simp only [CNF.eval, rankedFormula, List.all_toArray, List.all_eq_true, List.mem_append]
  intro cl hcl
  rcases hcl with ((((hc | hc) | hc) | hc) | hc) | hc
  · exact satisfies_choose t x cl hc
  · exact satisfies_support t x h cl hc
  · exact satisfies_rank t x hr cl hc
  · exact satisfies_twoTail t x h cl hc
  · exact satisfies_equalities t x cl hc
  · exact satisfies_blocking t x h cl hc

theorem noCounterexample_of_rankedUnsat (t : Triple) (h : (numberedRanked t).Unsat)
    (x : Edge → Value) : ¬ ResidualCounterexample t x := by
  intro hx
  obtain ⟨y,hy,hr⟩ := counterexample_ranked hx
  have hs := rankedSatisfiable t y hy hr
  have hu : (rankedFormula t).Unsat :=
    (CNF.unsat_relabel_iff (fun _ _ he => Var.id_injective he)).mp h
  exact Bool.noConfusion ((hu (valuation y)).symm.trans hs)

#print axioms noCounterexample_of_rankedUnsat

end RainbowTen
