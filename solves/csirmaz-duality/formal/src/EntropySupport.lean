import SchemeEntropy

/-! Finite Shannon entropy is invariant under injective relabeling and is
bounded by the logarithm of the number of attained values. -/
namespace CsirmazAudit
open Real

theorem entropy_margin_embedding {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : T → A) (e : A ↪ B) (mass : T → ℝ) :
    entropy (margin (e ∘ f) mass) = entropy (margin f mass) := by
  classical
  unfold entropy
  have atom (a : A) : margin (e ∘ f) mass (e a) = margin f mass a := by
    simp only [margin, Function.comp_apply, e.injective.eq_iff]
  have outside (b : B) (hb : b ∉ (Finset.univ : Finset A).map e) :
      margin (e ∘ f) mass b = 0 := by
    unfold margin
    refine Finset.sum_eq_zero fun x _ ↦ if_neg ?_
    intro eq
    exact hb (Finset.mem_map.mpr ⟨f x, Finset.mem_univ _, eq⟩)
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset A).map e))
    (fun b _ hb ↦ by simp [outside b hb])]
  simp only [Finset.sum_map, Function.comp_apply, atom]

theorem entropy_margin_le_log_range {T B : Type} [Fintype T] [Fintype B]
    [DecidableEq B] (f : T → B) (law : FiniteLaw T) :
    letI : Fintype (Set.range f) := Fintype.ofFinite _
    entropy (margin f law.prob) ≤ log (Fintype.card (Set.range f)) := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let lift (x : T) : Set.range f := ⟨f x, Set.mem_range_self x⟩
  have relabel := entropy_margin_embedding lift ⟨Subtype.val, Subtype.val_injective⟩ law.prob
  have bound := entropy_le_log_card (pushLaw lift law)
  exact relabel.trans_le bound

#print axioms entropy_margin_embedding
#print axioms entropy_margin_le_log_range
end CsirmazAudit
