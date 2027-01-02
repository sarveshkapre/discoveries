import Sharing.Model.Arrival

/-! # Entropy inequalities on induced prefixes

All entropies use the finite law in ShannonBase. Neither entropy symmetry nor
the existence of an optimal scheme is assumed.
-/
namespace Arrival
open Finset CsirmazAudit
noncomputable section
open scoped Classical

variable {n k : ℕ} {t : ℝ} {G L : Graph} {D : Policy}

theorem emp (D : Policy) (L : Graph) : H D L ∅ = 0 := by
  simp [H, ObservationLaw.profile_empty]

theorem submod (D : Policy) (L : Graph) (A B : Team) :
    H D L (A ∪ B) + H D L (A ∩ B) ≤ H D L A + H D L B := by
  simp only [H, image_union, image_inter _ _ (Option.some_injective ℕ)]
  exact (run D L).observations.profile_submod _ _

/-- Cap, strict submodularity and strict growth needed at a fixed prefix. -/
structure Laws (D : Policy) (L : Graph) (k : ℕ) (t : ℝ) : Prop where
  cap : ∀ i, i < k → H D L {i} ≤ t * D.secretEntropy
  strict : ∀ A B : Team, A ⊆ range k → B ⊆ range k →
    wins L A → wins L B → ¬ wins L (A ∩ B) →
    H D L (A ∪ B) + H D L (A ∩ B) + D.secretEntropy ≤ H D L A + H D L B
  growth : ∀ A B : Team, B ⊆ range k → A ⊆ B → ¬ wins L A → wins L B →
    H D L A + D.secretEntropy ≤ H D L B

/-- The entropy inequalities for one fixed order. This step alone requires no
online hypothesis and also applies to an offline policy restricted to a prefix. -/
theorem laws_of_correct (ok : correct (run D L) L n)
    (cap : ∀ i, i < n → (run D L).shareEntropy i ≤ t * D.secretEntropy) :
    Laws D L n t := by
  let F := run D L
  have joint (A : Team) (h : A ⊆ range n) :
      F.observations.profile (insert none (A.image some)) =
        H D L A + if wins L A then 0 else D.secretEntropy :=
    F.access_at (auth := wins L) A (ok A h).1 (ok A h).2
  constructor
  · intro i hi
    simpa only [H, image_singleton, FiniteScheme.observation_share] using cap i hi
  · intro A B a b wa wb no
    have w : wins L (A ∪ B) := by
      obtain ⟨i,hi,j,hj,e⟩ := wa
      exact ⟨i,mem_union_left _ hi,j,mem_union_left _ hj,e⟩
    have v := F.observations.profile_submod (insert none (A.image some))
      (insert none (B.image some))
    rw [show insert none (A.image some) ∪ insert none (B.image some) =
          insert none ((A ∪ B).image some) by
          rw [image_union]; ext; simp only [mem_insert, mem_union]; tauto,
        show insert none (A.image some) ∩ insert none (B.image some) =
          insert none ((A ∩ B).image some) by
          rw [image_inter _ _ (Option.some_injective ℕ)]; ext; simp,
        joint A a, joint B b, joint _ (union_subset a b),
        joint _ (inter_subset_left.trans a), if_pos w, if_pos wa, if_pos wb, if_neg no] at v
    linarith only [v]
  · intro A B b ab na wb
    have v := F.observations.profile_mono
      (insert_subset_insert (none : Option ℕ) (image_mono (f := some) ab))
    rw [joint A (ab.trans b), joint B b, if_neg na, if_pos wb, add_zero] at v
    exact v

theorem agrees.win {L K : Graph} (a : agrees L K k) (A : Team) (h : A ⊆ range k) :
    wins L A ↔ wins K A := by
  have eq (i) (hi : i ∈ A) (j) (hj : j ∈ A) :=
    a i j (mem_range.mp (h hi)) (mem_range.mp (h hj))
  exact ⟨fun ⟨i,hi,j,hj,e⟩ ↦ ⟨i,hi,j,hj,(eq i hi j hj).mp e⟩,
    fun ⟨i,hi,j,hj,e⟩ ↦ ⟨i,hi,j,hj,(eq i hi j hj).mpr e⟩⟩

/-- Full-order secrecy and recovery imply the information inequalities on every
induced copy. In particular the dealer never sees the embedding into G. -/
theorem achieves.laws (h : achieves D G n t) (a : Fits G n L k) : Laws D L k t := by
  obtain ⟨kn,f,hf,inj,e⟩ := a.extend
  obtain ⟨ok,cap⟩ := h.2 f hf inj
  have r := laws_of_correct ok cap
  have le := range_mono kn
  constructor
  · intro i hi
    rw [← e.entropy D (singleton_subset_iff.mpr (mem_range.mpr hi))]
    exact r.cap i (lt_of_lt_of_le hi kn)
  · intro A B ha hb wa wb no
    have m := r.strict A B (ha.trans le) (hb.trans le) ((e.win A ha).mpr wa)
      ((e.win B hb).mpr wb) (mt (e.win _ (inter_subset_left.trans ha)).mp no)
    rwa [e.entropy D ha, e.entropy D hb, e.entropy D (union_subset ha hb),
      e.entropy D (inter_subset_left.trans ha)] at m
  · intro A B hb ab na wb
    have m := r.growth A B (hb.trans le) ab (mt (e.win A (ab.trans hb)).mp na)
      ((e.win B hb).mpr wb)
    rwa [e.entropy D (ab.trans hb), e.entropy D hb] at m

end
end Arrival
