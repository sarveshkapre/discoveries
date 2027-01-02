import Sharing.Middle.Orders

/-! # Three indistinguishable orders of one four-person family
-/
namespace Four
open Finset Hyper CsirmazAudit Middle
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {a b c x : Fin n} {D : Policy n} {t : ℝ}

/-- The common rule is only required for relabellings of a single family. -/
def Fits (D : Policy n) (t : ℝ) := ∀ T, Pattern T →
  (run D T).perfect (wins T) ∧ ∀ v, (run D T).shareEntropy v ≤ t * D.secretEntropy

structure Layout (a b c x : Fin n) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ax : a < x
  bx : b < x
  cx : c < x

omit [NeZero n] in
theorem Layout.pattern (h : Layout a b c x) : Pattern (wedge a x b c) :=
  ⟨a,x,b,c,h.ax.ne,h.ab,h.ac,h.bx.ne',h.cx.ne',h.bc,rfl⟩

omit [NeZero n] in
theorem Layout.swap (h : Layout a b c x) : Layout a c b x :=
  ⟨h.ac,h.ab,h.bc.symm,h.ax,h.cx,h.bx⟩

omit [NeZero n] in
theorem Layout.turn (h : Layout a b c x) : Layout b a c x :=
  ⟨h.ab.symm,h.bc,h.ac,h.bx,h.ax,h.cx⟩

theorem pair_info (g : Fits D t) (h : Layout a b c x) :
    (2-t) * D.secretEntropy ≤ (run D {{a,b,c}}).info a b ∅ := by
  obtain ⟨ok,cap⟩ := g _ h.pattern
  have q := FiniteScheme.common_neighbor (Q:=∅) (a:=a) (b:=b) (x:=x) ok
    (by simp [h.ac.symm,h.bc.symm,h.ax.ne',h.bx.ne']) (by simp [h.ax.ne,h.bx.ne])
    (by simp) (by simp) (by simp)
  have old : ∀ i ∈ ({a,b} : Edge n), i < x := by simp [h.ax,h.bx]
  have eq (U : Edge n) (u : U ⊆ {a,b}) : (run D (wedge a x b c)).jointH U =
      (run D {{a,b,c}}).jointH U :=
    ThreeGroups.unchanged D U (fun i hi ↦ old _ (u hi)) (fun i hi ↦ old _ (u hi))
  have same : (run D (wedge a x b c)).info a b ∅ = (run D {{a,b,c}}).info a b ∅ := by
    simp only [FiniteScheme.info,insert_empty_eq]
    rw [eq _ (by simp),eq _ (by simp),eq _ (by simp),eq _ (by simp)]
  rw [same] at q
  change 2 * D.secretEntropy - _ ≤ _ at q
  linarith only [q,cap x]

theorem pair_given (g : Fits D t) (h : Layout a b c x) :
    (run D {{a,b,c}}).info a b {c} ≤ (2*t-3) * D.secretEntropy := by
  have ac := pair_info g h.swap
  have e : ({a,c,b} : Edge n) = {a,b,c} := by rw [Finset.pair_comm c b]
  rw [e] at ac
  obtain ⟨ok,cap⟩ := g _ h.pattern
  have k := FiniteScheme.need ok (subset_insert a {b,c})
    (by simp [h.ab,h.ac,h.bx.ne',h.cx.ne']) (by simp)
  have old : ∀ i ∈ ({a,b,c} : Edge n), i < x := by simp [h.ax,h.bx,h.cx]
  have eq (U : Edge n) (u : U ⊆ {a,b,c}) : (run D (wedge a x b c)).jointH U =
      (run D {{a,b,c}}).jointH U :=
    ThreeGroups.unchanged D U (fun i hi ↦ old _ (u hi)) (fun i hi ↦ old _ (u hi))
  rw [eq _ (by simp),eq _ (by simp)] at k
  have ha := cap a
  rw [←FiniteScheme.single_joint,eq _ (by simp)] at ha
  change _ + D.secretEntropy ≤ _ at k
  simp only [FiniteScheme.info,insert_empty_eq,FiniteScheme.empty_joint] at ac ⊢
  linarith only [k,ha,ac]

end
end Four
