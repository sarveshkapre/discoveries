import Mathlib

/-! Pair completion for linear families. An edge is a set, so repeated
singleton edges are excluded by the model. -/
namespace Thirteen

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Set Block

def Linear (H : Family) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ u ∈ e, u ∈ f → ∀ v ∈ e, v ∈ f → u ≠ v → e = f

def Proper (H : Family) (c : Block → Point) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ u ∈ e, u ∈ f → c e = c f → e = f

def Colorable (H : Family) : Prop := ∃ c, Proper H c

def core (H : Family) : Family := {e | e ∈ H ∧ 2 ≤ e.card}

def large (H : Family) : Family := {e | e ∈ H ∧ 3 ≤ e.card}

def admissible (P : Family) : Prop := Linear P ∧ ∀ e ∈ P, 3 ≤ e.card

def uncovered (P : Family) (e : Block) : Prop :=
  e.card = 2 ∧ ∀ b ∈ P, ¬ e ⊆ b

def completed (P : Family) : Family := {e | e ∈ P ∨ uncovered P e}

theorem Linear.restrict {H K : Family} (lh : Linear H) (hs : K ⊆ H) : Linear K :=
  fun e he f hf => lh e (hs he) f (hs hf)

theorem Proper.restrict {H K : Family} {c : Block → Point}
    (pr : Proper H c) (hs : K ⊆ H) : Proper K c :=
  fun e he f hf => pr e (hs he) f (hs hf)

theorem admissible_large {H : Family} (lh : Linear H) : admissible (large H) :=
  ⟨lh.restrict (fun _ he => he.1),fun _ he => he.2⟩

theorem as_pair {e : Block} {u v : Point} (he : e.card = 2)
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : e = {u,v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  simp [hne,he]

theorem core_subset {H : Family} (lh : Linear H) : core H ⊆ completed (large H) := by
  intro e h
  rcases h with ⟨he,hc⟩
  obtain h₂|h₃ := hc.eq_or_lt
  · right
    refine ⟨h₂.symm,?_⟩
    intro b hb sub
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h₂.symm
    have hi : i ∈ ({i,j} : Block) := by simp
    have hj : j ∈ ({i,j} : Block) := by simp
    have eq := lh _ he _ hb.1 i hi (sub hi) j hj (sub hj) hij
    have := hb.2
    rw [← eq] at this
    omega
  · exact Or.inl ⟨he,h₃⟩

theorem Linear.complete {P : Family} (lp : Linear P) : Linear (completed P) := by
  intro e he f hf u hue huf v hve hvf ne
  rcases he with he|he <;> rcases hf with hf|hf
  · exact lp e he f hf u hue huf v hve hvf ne
  · exfalso
    apply hf.2 e he
    rw [as_pair hf.1 huf hvf ne]
    exact Finset.insert_subset hue (Finset.singleton_subset_iff.mpr hve)
  · exfalso
    apply he.2 f hf
    rw [as_pair he.1 hue hve ne]
    exact Finset.insert_subset huf (Finset.singleton_subset_iff.mpr hvf)
  · exact (as_pair he.1 hue hve ne).trans (as_pair hf.1 huf hvf ne).symm

theorem pair_coverage {P : Family} (lp : Linear P) {u v : Point} (ne : u ≠ v) :
    ∃! e, e ∈ completed P ∧ u ∈ e ∧ v ∈ e := by
  have h : ∃ e, e ∈ completed P ∧ u ∈ e ∧ v ∈ e := by
    by_cases cov : ∃ e ∈ P, u ∈ e ∧ v ∈ e
    · obtain ⟨e,he,hu,hv⟩ := cov
      exact ⟨e,Or.inl he,hu,hv⟩
    refine ⟨{u,v},Or.inr ⟨by simp [ne],?_⟩,by simp,by simp⟩
    exact fun e he hs => cov ⟨e,he,hs (by simp),hs (by simp)⟩
  obtain ⟨e,he,hu,hv⟩ := h
  refine ⟨e,⟨he,hu,hv⟩,?_⟩
  rintro f ⟨hf,hu',hv'⟩
  exact lp.complete f hf e he u hu' hu v hv' hv ne

end Thirteen
#print axioms Thirteen.core_subset
#print axioms Thirteen.pair_coverage
