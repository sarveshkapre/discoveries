import PairCompletion

namespace Thirteen

def pairColor (p : Point ≃ Point) (e : Block) : Point := ∑ i ∈ e, p i

def Available (P : Family) (p : Point ≃ Point) (e : Block) (z : Point) : Prop :=
  ∀ i ∈ e, ∀ j, p i + p j = z → i = j ∨ ∃ b ∈ P, i ∈ b ∧ j ∈ b

theorem pair_at {u : Point} {e : Block} (p : Point ≃ Point)
    (hu : u ∈ e) (hc : e.card = 2) :
    ∃ v, u ≠ v ∧ e = {u,v} ∧ pairColor p e = p u + p v := by
  obtain ⟨v,hv,hne⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) u
  have he := as_pair hc hu hv hne.symm
  refine ⟨v,hne.symm,he,?_⟩
  rw [he,pairColor,Finset.sum_pair hne.symm]

theorem pair_injective {e f : Block} {u : Point} {p : Point ≃ Point}
    (he : e.card=2) (hf : f.card=2) (hu : u ∈ e) (hv : u ∈ f)
    (h : pairColor p e = pairColor p f) : e=f := by
  obtain ⟨v,_,hv',c⟩ := pair_at p hu he
  obtain ⟨w,_,hw',d⟩ := pair_at p hv hf
  rw [c,d] at h
  have hw := p.injective (add_left_cancel h)
  rw [hv',hw',hw]

theorem available_iff {P : Family} {e : Block} {p : Point ≃ Point} {z : Point} :
    Available P p e z ↔
      ∀ f, uncovered P f → ∀ i ∈ e, i ∈ f → pairColor p f ≠ z := by
  constructor
  · intro h f hf i hi hj hz
    obtain ⟨j,hne,he,hcol⟩ := pair_at p hj hf.1
    obtain hij|⟨b,hb,hbi,hbj⟩ := h i hi j (hcol.symm.trans hz)
    · exact hne hij
    apply hf.2 b hb
    rw [he]
    exact Finset.insert_subset hbi (Finset.singleton_subset_iff.mpr hbj)
  · intro h i hi j hc
    by_cases he : i = j
    · exact Or.inl he
    right
    by_contra hn
    have hu : uncovered P {i,j} := by
      refine ⟨by simp [he],?_⟩
      exact fun b hb hs => hn ⟨b,hb,hs (by simp),hs (by simp)⟩
    exact h _ hu i hi (by simp) ((Finset.sum_pair he).trans hc)

theorem complete_coloring {P : Family} {c : Block → Point} {p : Point ≃ Point}
    (pr : Proper P c) (h : ∀ e ∈ P, Available P p e (c e)) :
    Colorable (completed P) := by
  classical
  let g (e : Block) := if e ∈ P then c e else pairColor p e
  have hg {e} (he : uncovered P e) : g e = pairColor p e :=
    ite_eq_right fun he' => he.2 e he' Finset.Subset.rfl
  have hp {e} (he : e ∈ P) : g e = c e := ite_eq_left he
  refine ⟨g,?_⟩
  intro e he f hf u hu hv eq
  rcases he with he|he <;> rcases hf with hf|hf
  · rw [hp he,hp hf] at eq
    exact pr e he f hf u hu hv eq
  · rw [hp he,hg hf] at eq
    exact False.elim (available_iff.mp (h e he) f hf u hu hv eq.symm)
  · rw [hg he,hp hf] at eq
    exact False.elim (available_iff.mp (h f hf) e he u hv hu eq)
  · rw [hg he,hg hf] at eq
    exact pair_injective he.1 hf.1 hu hv eq

end Thirteen
#print axioms Thirteen.pair_injective
#print axioms Thirteen.available_iff
#print axioms Thirteen.complete_coloring
