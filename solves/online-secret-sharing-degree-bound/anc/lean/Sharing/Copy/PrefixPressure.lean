import Sharing.Copy.ThreeGroups

/-! # Charging an arbitrary old set, one participant at a time

An extension is used only to prove an inequality involving the prefix.
Every occurrence of 'unchanged' below removes that extension again.
-/

namespace ThreeGroups
open CsirmazAudit Hyper Finset
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {E W : Edge n} {D : Policy n} {a b x y : Fin n} {δ : ℝ}

/-- Every order in the three-group class uses the same finite policy. -/
def FitsCap (D : Policy n) (δ : ℝ) : Prop :=
  ∀ T : Family n, Shape T → (run D T).perfect (wins T) ∧
    ∀ v, (run D T).shareEntropy v ≤ (2 - δ) * D.secretEntropy

/-- One auxiliary arrival can be a common neighbor of a and any other old b.
This forces a charge even after conditioning on W. -/
theorem charge (h : FitsCap D δ) (size : #E = 3) (nx : x ∉ E)
    (ax : a < x) (bx : b < x) (ab : a ≠ b)
    (earlier : ∀ i ∈ W, i < x) (na : a ∉ W) (nb : b ∉ W)
    (loses : ¬E ⊆ insert a (insert b W)) :
    δ * D.secretEntropy ≤ (run D {E}).info a b W := by
  have branch_ok := shape size nx nx ab ax.ne ax.ne bx.ne bx.ne
  obtain ⟨ok, cap⟩ := h _ branch_ok
  have out : x ∉ W := fun hx ↦ lt_irrefl x (earlier _ hx)
  have weak : ¬E ⊆ W := fun sub ↦
    loses (sub.trans ((subset_insert b W).trans (subset_insert a _)))
  have miss : ¬E ⊆ insert x W := fun sub ↦ weak fun i hi ↦
    (mem_insert.mp (sub hi)).resolve_left (by rintro rfl; contradiction)
  have saving := FiniteScheme.common_neighbor (a:=a) (b:=b) (x:=x) (Q:=W) ok
    (by simp [loses, ax.ne', bx.ne', out])
    (by simp [miss, ax.ne, bx.ne, na, nb])
    (by simp) (by simp) (by simp)
  have wa : ∀ i ∈ insert a W, i < x := by simpa using And.intro ax earlier
  have wb : ∀ i ∈ insert b W, i < x := by simpa using And.intro bx earlier
  have wab : ∀ i ∈ insert a (insert b W), i < x := by simpa using And.intro ax wb
  unfold FiniteScheme.info at *
  rw [unchanged _ _ wa wa, unchanged _ _ wb wb, unchanged _ _ wab wab,
      unchanged _ _ earlier earlier] at saving
  change 2 * D.secretEntropy - _ ≤ _ at saving
  linarith only [saving, cap x]

/-- Sum charges without assuming the old shares are independent. -/
theorem remaining (h : FitsCap D δ) (size : #E = 3) (nx : x ∉ E)
    (ax : a < x) (earlier : ∀ i ∈ W, i < x) (na : a ∉ W)
    (loses : ¬E ⊆ insert a W) (cap : (run D {E}).jointH {a} ≤ (2 - δ) * D.secretEntropy) :
    (run D {E}).jointH (insert a W) - (run D {E}).jointH W ≤
      (2 - (W.card + 1 : ℝ) * δ) * D.secretEntropy := by
  induction W using Finset.induction_on with
  | empty => simpa only [insert_empty_eq, FiniteScheme.empty_joint, sub_zero, card_empty,
      Nat.cast_zero, zero_add, one_mul] using cap
  | @insert b W nb ih =>
    simp only [mem_insert, not_or] at na
    rw [forall_mem_insert] at earlier
    have step := charge h size nx ax earlier.1 na.1 earlier.2 na.2 nb loses
    have old := ih earlier.2 na.2 (fun sub ↦
      loses (sub.trans (insert_subset_insert a (subset_insert b W))))
    rw [card_insert_of_notMem nb, Nat.cast_succ]
    unfold FiniteScheme.info at step
    linarith only [step, old]

/-- With the other members in W, a and b together need three units of entropy.
Here the two last arrivals extend the old group in different directions. -/
theorem path (h : FitsCap D δ) (size : #E = 3) (nx : x ∉ E) (ny : y ∉ E)
    (ax : a < x) (bx : b < x) (ab : a ≠ b) (xy : x < y)
    (earlier : ∀ i ∈ W, i < x) (na : a ∉ W) (nb : b ∉ W)
    (ea : a ∈ E) (eb : b ∈ E) (sub : E ⊆ insert a (insert b W)) :
    3 * D.secretEntropy ≤ (run D {E}).jointH (insert a (insert b W)) - (run D {E}).jointH W := by
  have ay := ax.trans xy
  have by' := bx.trans xy
  obtain ⟨ok, _⟩ := h _ (shape size nx ny ab ax.ne ay.ne bx.ne by'.ne)
  have ox : x ∉ W := fun hx ↦ lt_irrefl x (earlier _ hx)
  have oy : y ∉ W := fun hy ↦ xy.not_ge (earlier _ hy).le
  have ba : E ⊆ insert b (insert a W) := by rwa [insert_comm]
  have total : E ⊆ insert a (insert b (insert x W)) :=
    sub.trans (insert_subset_insert a (insert_subset_insert b (subset_insert x _)))
  have final : E ⊆ insert a (insert b (insert x (insert y W))) :=
    total.trans (insert_subset_insert a (insert_subset_insert b
      (insert_subset_insert x (subset_insert y _))))
  have missA : ¬E ⊆ insert a W := fun z ↦ by simpa [ab.symm, nb] using z eb
  have missB : ¬E ⊆ insert b (insert x W) := fun z ↦ by simpa [ab, ax.ne, na] using z ea
  have missXY : ¬E ⊆ insert x (insert y W) := fun z ↦ by simpa [ax.ne, ay.ne, na] using z ea
  have middle := FiniteScheme.middle_pair (a:=a) (b:=b) (x:=x) (y:=y) (Q:=W) ok
    (by simp [missA, ax.ne', ox, ab.symm, nb])
    (by simp [missB, ab, ax.ne, na, by'.ne', xy.ne', oy])
    (by simp [missXY, ax.ne, ay.ne, na, bx.ne, by'.ne, nb])
    (by simp [ba]) (by simp) (by simp [total]) (by simp) (by simp [final])
  have earlier' : ∀ i ∈ insert a (insert b W), i < x := by simp only [forall_mem_insert]; exact ⟨ax, bx, earlier⟩
  rw [unchanged _ _ earlier' (fun i hi ↦ (earlier' i hi).trans xy),
      unchanged _ _ earlier (fun i hi ↦ (earlier i hi).trans xy)] at middle
  exact middle

end
end ThreeGroups
