import SlotBound

namespace CoverPowers

variable {ι : Type} [DecidableEq ι]

/-- Give the new job a fraction of the eligible slots.
Earlier marginal probabilities are left exactly unchanged. -/
theorem extend_mix {w L : ι → ℝ} {i : ι} {R : ℝ} {T : Finset ι}
    {E : (Finset ι → ℝ) → ℝ} (e : Mix (Ready w R T) E) (hi : i ∉ T)
    (hx : 0 < w i) (hl : 0 ≤ L i) (hm : ∀ j ∈ T, w i ≤ w j)
    (he : ∀ j ∈ T, E (ind j) = L j)
    (h : (∑ j ∈ T, w j * L j) ≤ max (w i) (R-w i)*(1-L i)) :
    ∃ F, Mix (Ready w R (insert i T)) F ∧ ∀ j ∈ insert i T, F (ind j) = L j := by
  let g := nextSlot w i R
  have hstay (s) (hs : Ready w R T s) : Ready w R (insert i T) s :=
    ⟨hs.1.trans (Finset.subset_insert ..),hs.2⟩
  have hg (s) (hs : Ready w R T s) : Ready w R (insert i T) (g s) :=
    step_ready hi hx.le hm hs
  have A := e.move g hg
  have B := e.move id hstay
  obtain ⟨u,hu,hu',heq⟩ := trim hl (step_success e hi hx hm he h)
  refine ⟨_,Mix.join A B hu hu',?_⟩
  intro j hj
  change u*E (fun s => ind j (g s)) + (1-u)*E (ind j) = L j
  rcases Finset.mem_insert.mp hj with rfl | hj
  · have hz : E (ind j) = 0 := by
      rw [← e.const 0]
      apply e.congr
      intro s hs
      have hn : j ∉ s := fun h => hi (hs.1 h)
      simp [ind,hn]
    rw [hz,mul_zero,add_zero]
    exact heq
  · have hne : j ≠ i := by rintro rfl; contradiction
    have hs : E (fun s => ind j (g s)) = E (ind j) := by
      apply e.congr
      intro s _
      unfold g nextSlot
      split
      · simp [ind,hne]
      · rfl
    rw [hs,he j hj]
    ring

theorem large_mix {w L : ι → ℝ} {R : ℝ} {B : Finset ι} (hr : 0 < R)
    (hw : ∀ i ∈ B, 0 < w i) (hl : ∀ i ∈ B, 0 ≤ L i)
    (hb : ∀ i ∈ B, ∀ T : Finset ι, T ⊆ B → i ∉ T → (∀ j ∈ T, w i ≤ w j) →
      (∑ j ∈ T, w j * L j) ≤ max (w i) (R-w i)*(1-L i)) :
    ∃ E, Mix (Ready w R B) E ∧ ∀ j ∈ B, E (ind j) = L j := by
  have build (S : Finset ι) (hs : S ⊆ B) :
      ∃ E, Mix (Ready w R S) E ∧ ∀ j ∈ S, E (ind j) = L j := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hn
      · exact ⟨_,Mix.pure ∅ ⟨Finset.Subset.rfl, Or.inl (by simpa [load] using hr)⟩,by simp⟩
      obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S w hn
      have he := Finset.erase_subset i S
      obtain ⟨E,e,hmarg⟩ := ih (S.erase i) (Finset.erase_ssubset hi) (he.trans hs)
      have hg (j) (hj : j ∈ S.erase i) := hm j (he hj)
      have hb' := hb i (hs hi) _ (he.trans hs) (Finset.notMem_erase i S) hg
      have hh := extend_mix e (Finset.notMem_erase i S) (hw i (hs hi))
        (hl i (hs hi)) hg hmarg hb'
      rwa [Finset.insert_erase hi] at hh
  exact build B Finset.Subset.rfl

end CoverPowers
#print axioms CoverPowers.extend_mix
#print axioms CoverPowers.large_mix
