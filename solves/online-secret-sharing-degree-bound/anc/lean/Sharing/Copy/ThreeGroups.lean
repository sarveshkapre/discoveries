import Sharing.Copy.FourRoles
import Sharing.Model.Policy

/-! # A prefix with three participants in one group

The only complete families needed in this section consist of one triple
and two pairs. The last members of those pairs may coincide. In every
case the earlier members of the two pairs are distinct.
-/

namespace ThreeGroups
open CsirmazAudit Hyper Finset
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {E : Edge n} {D : Policy n} {a b x y : Fin n}

/-- The comparison class. In particular, the dealer may be told both
the number and sizes of the minimal groups before starting. -/
def Shape (T : Family n) : Prop :=
  Valid T 2 ∧ #T = 3 ∧ #{e ∈ T | #e = 3} = 1 ∧ ∀ e ∈ T, #e = 3 ∨ #e = 2

/-- A common policy is required for every labelling of every allowed shape. -/
def Common (n : ℕ) [NeZero n] (t : ℝ) : Prop :=
  ∃ D : Policy n, 0 < D.secretEntropy ∧ ∀ T : Family n, Shape T →
    (run D T).perfect (wins T) ∧ ∀ v, (run D T).shareEntropy v ≤ t * D.secretEntropy

/-- The two extensions of E, in one notation. -/
def branch (E : Edge n) (a b x y : Fin n) : Family n := {E, {a,x}, {b,y}}

omit [NeZero n] in
@[simp] theorem qualifies (S : Edge n) :
    wins (branch E a b x y) S ↔ E ⊆ S ∨ a ∈ S ∧ x ∈ S ∨ b ∈ S ∧ y ∈ S := by
  simp [branch, wins, insert_subset_iff]

omit [NeZero n] in
theorem shape (size : #E = 3) (nx : x ∉ E) (ny : y ∉ E)
    (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    Shape (branch E a b x y) := by
  have ca : #({a,x} : Edge n) = 2 := by simp [ax]
  have cb : #({b,y} : Edge n) = 2 := by simp [by']
  have da : E ≠ {a,x} := fun h ↦ nx (by rw [h]; simp)
  have db : E ≠ {b,y} := fun h ↦ ny (by rw [h]; simp)
  have dab : ({a,x} : Edge n) ≠ {b,y} := by
    intro eq
    have k : a ∈ ({b,y} : Edge n) := by rw [←eq]; simp
    simp [ab, ay] at k
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e he
    simp only [branch,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> rw [← card_pos] <;> omega
  · intro e he f hf sub
    simp only [branch,mem_insert,mem_singleton] at he hf
    rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl
    all_goals first
      | rfl
      | exact eq_of_subset_of_card_le sub (by omega)
      | exact (nx (sub (mem_insert_of_mem (mem_singleton_self x)))).elim
      | exact (ny (sub (mem_insert_of_mem (mem_singleton_self y)))).elim
  · intro i
    have small (p q : Edge n) (sub : incident (branch E a b x y) i ⊆ {p,q}) :
        #(incident (branch E a b x y) i) ≤ 2 :=
      (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    by_cases ie : i ∈ E
    · have ix : i ≠ x := by rintro rfl; contradiction
      by_cases ia : i = a
      · apply small E {a,x}
        intro f hf
        simp only [incident, branch, mem_filter, mem_insert, mem_singleton] at hf ⊢
        rcases hf with ⟨e|e|rfl, hi⟩
        · exact .inl e
        · exact .inr e
        · simp [ia, ab, ay] at hi
      · apply small E {b,y}
        intro f hf
        simp only [incident, branch, mem_filter, mem_insert, mem_singleton] at hf ⊢
        rcases hf with ⟨e|rfl|e, hi⟩
        · exact .inl e
        · simp [ia, ix] at hi
        · exact .inr e
    · apply small {a,x} {b,y}
      intro f hf
      simp only [incident, branch, mem_filter, mem_insert, mem_singleton] at hf ⊢
      rcases hf with ⟨rfl|e, hi⟩
      · contradiction
      · exact e
  · simp [branch,da,db,dab]
  · simp [branch, filter_insert, filter_singleton, size, ca, cb]
  · simp [branch, size, ca, cb]

/-- Until the two new times, every past report is unchanged. -/
theorem same_early (i : Fin n) (ix : i < x) (iy : i < y) :
    report (branch E a b x y) i = report {E} i := by
  refine Prod.ext ?_ rfl
  change past (branch E a b x y) i = past {E} i
  ext e
  simp only [in_past, branch, mem_insert, mem_singleton]
  refine ⟨?_, fun p ↦ ⟨Or.inl p.1, p.2⟩⟩
  rintro ⟨h, hi⟩
  rcases h with h|h|h
  · exact ⟨h,hi⟩
  · subst e
    exact (ix.not_ge ((le_last (by simp : x ∈ ({a,x} : Edge n))).trans hi)).elim
  · subst e
    exact (iy.not_ge ((le_last (by simp : y ∈ ({b,y} : Edge n))).trans hi)).elim

/-- A prefix entropy depends only on reports made within that prefix. -/
theorem unchanged (D : Policy n) (S : Edge n) (hx : ∀ i ∈ S, i < x) (hy : ∀ i ∈ S, i < y) :
    (run D (branch E a b x y)).jointH S = (run D {E}).jointH S := by
  have read (T : Family n) :
      (run D T).jointH S = D.observations.profile (S.image (fun i ↦ some (report T i))) := by
    unfold FiniteScheme.jointH
    rw [FiniteScheme.observation_view]
    exact D.observations.profile_reindex (fun i ↦ some (report T i)) S
  rw [read, read]
  exact congrArg D.observations.profile
    (image_congr (fun i hi ↦ congrArg some (same_early i (hx i hi) (hy i hi))))

end
end ThreeGroups
