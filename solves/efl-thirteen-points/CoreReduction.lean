import PairCompletion

namespace Thirteen

theorem spare {H : Family} (lh : Linear H) (c : Block → Point) (u : Point) :
    ∃ d, ∀ e ∈ core H, u ∈ e → d ≠ c e := by
  classical
  let A : Finset Block := Finset.univ.filter fun e => e ∈ core H ∧ u ∈ e
  have info {e} (he : e ∈ A) : e ∈ core H ∧ u ∈ e := (Finset.mem_filter.mp he).2
  have other (e) (he : e ∈ A) : ∃ v ∈ e, v ≠ u :=
    Finset.exists_mem_ne (info he).1.2 u
  let g (e : Block) := if he : e ∈ A then (other e he).choose else u
  have prop {e} (he : e ∈ A) : g e ∈ e ∧ g e ≠ u := by
    unfold g
    rw [dite_eq_left he]
    exact (other e he).choose_spec
  have ht : A.card ≤ (Finset.univ.erase u).card := by
    apply Finset.card_le_card_of_injOn g
    · intro e he
      exact Finset.mem_erase.mpr ⟨(prop he).2,Finset.mem_univ _⟩
    · intro e he f hf heq
      have hv : g e ∈ f := heq.symm ▸ (prop hf).1
      exact lh e (info he).1.1 f (info hf).1.1 (g e) (prop he).1 hv
        u (info he).2 (info hf).2 (prop he).2
  have hh : (A.image c).card < (Finset.univ : Block).card := by
    refine lt_of_le_of_lt (Finset.card_image_le.trans ht) ?_
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ _)
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  exact ⟨d,fun e he hu eq => hd (Finset.mem_image.mpr
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hu⟩,eq.symm⟩)⟩

theorem singleton_at {u : Point} {e : Block} (hu : u ∈ e)
    (h : ¬ 2 ≤ e.card) : e = {u} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu)
    (by rw [Finset.card_singleton]; omega)

theorem extend_core {H : Family} (lh : Linear H) (hc : Colorable (core H)) : Colorable H := by
  obtain ⟨c,hc⟩ := hc
  choose d hd using spare lh c
  let g (e : Block) := if 2 ≤ e.card then c e else ∑ u ∈ e, d u
  refine ⟨g,?_⟩
  intro e he f hf u hu hv eq
  by_cases a : 2 ≤ e.card
  · by_cases b : 2 ≤ f.card
    · exact hc e ⟨he,a⟩ f ⟨hf,b⟩ u hu hv (by simpa [g,a,b] using eq)
    · have ht : g f = d u := by rw [singleton_at hv b]; simp [g]
      have hs : g e = c e := ite_eq_left a
      exact False.elim (hd u e ⟨he,a⟩ hu (ht.symm.trans (eq.symm.trans hs)))
  · by_cases b : 2 ≤ f.card
    · have ht : g e = d u := by rw [singleton_at hu a]; simp [g]
      have hs : g f = c f := ite_eq_left b
      exact False.elim (hd u f ⟨hf,b⟩ hv (ht.symm.trans (eq.trans hs)))
    · exact (singleton_at hu a).trans (singleton_at hv b).symm

theorem reduction (h : ∀ P, admissible P → Colorable (completed P)) :
    ∀ H, Linear H → Colorable H := by
  intro H lh
  obtain ⟨c,hc⟩ := h (large H) (admissible_large lh)
  exact extend_core lh ⟨c,hc.restrict (core_subset lh)⟩

end Thirteen
#print axioms Thirteen.spare
#print axioms Thirteen.extend_core
#print axioms Thirteen.reduction
