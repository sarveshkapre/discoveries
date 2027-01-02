import Sharing.Star.Quiet

/-! # The price of hiding a neighborhood in a quiet prefix
-/
namespace StarPrefix
open Finset Hyper CsirmazAudit OnlineSharing
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {B U L Q A : Edge n} {x : Fin n}
variable [NeZero n] {D : Policy n} {t : ℝ}

def Trials (D : Policy n) (B U : Edge n) (d : ℕ) (t : ℝ) :=
  ∀ L ⊆ U, #L = d → ∃ T x, Arms T B U L x ∧ (run D T).perfect (wins T) ∧
    ∀ v, (run D T).shareEntropy v ≤ t * D.secretEntropy

theorem trials_demand (h : Trials D B U d t) (e : Early B U) (hd : 2 ≤ d) (size : d ≤ #U) :
    Demand (run D ∅) B U d t := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨L,_,s,k⟩ := exists_subsuperset_card_eq (empty_subset U) (by simp : #(∅ : Edge n) ≤ d) size
    obtain ⟨T,x,p,_,cap⟩ := h L s k
    rw [← FiniteScheme.single_joint,← p.quiet e D
      (singleton_subset_iff.mpr (mem_union_left B ha)),FiniteScheme.single_joint]
    exact cap a
  · intro Q s more a m
    have enough : d ≤ #(U \ Q) := by rw [card_sdiff_of_subset s]; omega
    obtain ⟨L,ma,sub,k⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m)
      (by simp; omega : #({a} : Edge n) ≤ d) enough
    obtain ⟨T,x,p,ok,_⟩ := h L (sub.trans sdiff_subset) k
    exact p.floor e ok s sub (singleton_subset_iff.mp ma)
  intro Q s L sub k
  obtain ⟨T,x,p,ok,cap⟩ := h L (sub.trans sdiff_subset) k
  have z := p.total e ok (cap x) s sub (card_pos.mp (by omega))
  rw [k] at z
  exact z

/-- One fixed family, all arrival orders, arbitrary finite distributions.
The number m is the number of safely chargeable steps. -/
theorem Arms.lower (p : Arms T B U L x) (hd : 2 ≤ d) (degree : #L = d)
    {m : ℕ} (more : m+2*d ≤ #U+2) (ok : OnFamily T t) :
    (m:ℝ)*((d:ℝ)-t) ≤ pairs d * (t-1) := by
  obtain ⟨D,pos,rule⟩ := ok
  obtain ⟨g,early⟩ := p.order
  have trials : Trials D (B.map g.toEmbedding) (U.map g.toEmbedding) d t := by
    intro A s c
    obtain ⟨f,q⟩ := p.choose g s (c.trans degree.symm)
    exact ⟨_,_,q,rule f⟩
  have demand := trials_demand trials early hd (by rw [card_map]; omega)
  exact demand.bound pos hd (by rwa [card_map])

end
end StarPrefix
