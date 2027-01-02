import Sharing.Star.Arms
import Sharing.Star.Cost

/-! # Read every old entropy from the same law
-/
namespace StarPrefix
open Finset Hyper CsirmazAudit OnlineSharing
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {B U L Q A : Edge n} {x : Fin n}
variable [NeZero n] {D : Policy n} {t : ℝ}

omit [NeZero n] in
theorem monotone {V W : Edge n} (sub : V ⊆ W) (yes : wins T V) : wins T W := by
  obtain ⟨g,h,s⟩ := yes
  exact ⟨g,h,s.trans sub⟩

theorem Arms.quiet (p : Arms T B U L x) (h : Early B U) (D : Policy n)
    (s : Q ⊆ U ∪ B) : (run D T).jointH Q = (run D ∅).jointH Q := by
  have read (V : Family n) :
      (run D V).jointH Q = D.observations.profile (Q.image (fun i ↦ some (report V i))) := by
    unfold FiniteScheme.jointH
    rw [FiniteScheme.observation_view]
    exact D.observations.profile_reindex (fun i ↦ some (report V i)) Q
  rw [read,read]
  apply congrArg D.observations.profile
  apply image_congr
  intro i hi
  apply congrArg some
  refine Prod.ext ?_ rfl
  change past T i = past ∅ i
  ext g
  simp only [in_past,notMem_empty,false_and,iff_false]
  exact fun z ↦ p.old ⟨g,z.1,fun a ha ↦ h i (s hi) a ((le_last ha).trans z.2)⟩

theorem Arms.old_gain (p : Arms T B U L x) (h : Early B U) (D : Policy n)
    (s : Q ⊆ U) : gain (run D T) L (Q ∪ B) = gain (run D ∅) L (Q ∪ B) := by
  unfold StarPrefix.gain
  rw [p.quiet h D (union_subset (p.sides.trans subset_union_left)
    (union_subset_union s (Subset.refl B))),p.quiet h D (union_subset_union s (Subset.refl B))]

theorem Arms.old_inc (p : Arms T B U L x) (h : Early B U) (D : Policy n)
    (s : Q ⊆ U) {i : Fin n} (m : i ∈ U) :
    inc (run D T) i (Q ∪ B) = inc (run D ∅) i (Q ∪ B) := by
  unfold StarPrefix.inc
  have sub := union_subset_union s (Subset.refl B)
  rw [p.quiet h D (insert_subset (mem_union_left B m) sub),p.quiet h D sub]

omit [NeZero n] in
theorem Arms.fresh (p : Arms T B U L x) (s : Q ⊆ U) (f : L ⊆ U \ Q) :
    ¬wins T (insert x (Q ∪ B)) := by
  have sub : Q ⊆ U \ L := fun a ha ↦ mem_sdiff.mpr ⟨s ha,fun z ↦ (mem_sdiff.mp (f z)).2 ha⟩
  exact fun yes ↦ p.no (monotone (insert_subset_insert x (union_subset_union sub (Subset.refl B))) yes)

omit [NeZero n] in
theorem Arms.ready (p : Arms T B U L x) {i : Fin n} (m : i ∈ L) (Q : Edge n) :
    wins T (insert i (insert x (Q ∪ B))) :=
  monotone (insert_subset_insert i (insert_subset_insert x subset_union_right)) (p.yes i m)

theorem Arms.floor (p : Arms T B U L x) (h : Early B U) (ok : (run D T).perfect (wins T))
    (s : Q ⊆ U) (f : L ⊆ U \ Q) {i : Fin n} (m : i ∈ L) :
    D.secretEntropy ≤ inc (run D ∅) i (Q ∪ B) := by
  rw [← p.old_inc h D s (p.sides m)]
  have z := FiniteScheme.need ok (subset_insert _ _) (p.fresh s f) (p.ready m Q)
  exact (le_sub_iff_add_le'.mpr z).trans ((run D T).increment_le i (subset_insert x _))

theorem Arms.total (p : Arms T B U L x) (h : Early B U) (ok : (run D T).perfect (wins T))
    (cap : (run D T).shareEntropy x ≤ t*D.secretEntropy)
    (s : Q ⊆ U) (f : L ⊆ U \ Q) (ne : L.Nonempty) :
    gain (run D ∅) L (Q ∪ B) + #L * D.secretEntropy ≤
      (∑ a ∈ L, inc (run D ∅) a (Q ∪ B)) + t * D.secretEntropy := by
  have old : ¬wins T (L ∪ (Q ∪ B)) :=
    fun yes ↦ p.old (monotone (union_subset (p.sides.trans subset_union_left)
      (union_subset_union s (Subset.refl B))) yes)
  have full : wins T (insert x (L ∪ (Q ∪ B))) := by
    obtain ⟨a,ha⟩ := ne
    have r := p.ready ha Q
    rw [insert_comm] at r
    exact monotone (insert_subset_insert x (insert_subset (mem_union_left _ ha) subset_union_right)) r
  have z := charge ok old (p.fresh s f) (fun _ m ↦ p.ready m Q) full
  rw [p.old_gain h D s,sum_congr (s₂:=L) rfl (fun a m ↦ p.old_inc h D s (p.sides m))] at z
  exact z.trans (add_le_add le_rfl cap)

end
end StarPrefix
