import Sharing.Separation.Prefix

/-! # All the branches used for the converse have three small groups
-/
namespace OnlineLinear
open Module
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]
  [AddCommGroup K] [Module F K]
open Hyper Finset
variable {n p b : ℕ} [NeZero n] {P : Fin n → U →ₗ[F] V}
  {a j k x : Fin n}
variable {E L R : Edge n} {c d e : Fin n} {D : Scheme F n U V K}

/-- A common policy even on this restricted class suffices. -/
def Small (T : Family n) : Prop :=
  Valid T 2 ∧ #T = 3 ∧ ∀ e ∈ T, #e = 2 ∨ #e = 3

def branch (E : Edge n) (x : Fin n) (L R : Edge n) : Family n :=
  {E, insert x L, insert x R}

omit [NeZero n] in
@[simp] theorem wins_branch (I : Edge n) :
    wins (branch E x L R) I ↔ E ⊆ I ∨ (x ∈ I ∧ L ⊆ I) ∨ (x ∈ I ∧ R ⊆ I) := by
  simp [branch,wins,insert_subset_iff]

omit [NeZero n] in
theorem size_branch (size : #E = 3) (nx : x ∉ E)
    (sl : #L = 1 ∨ #L = 2) (sr : #R = 1 ∨ #R = 2)
    (xl : x ∉ L) (xr : x ∉ R) (dis : Disjoint L R) :
    Small (branch E x L R) := by
  have left : #(insert x L) = #L+1 := card_insert_of_notMem xl
  have right : #(insert x R) = #R+1 := card_insert_of_notMem xr
  have el : E ≠ insert x L := fun e ↦ nx (e.symm ▸ mem_insert_self x L)
  have er : E ≠ insert x R := fun e ↦ nx (e.symm ▸ mem_insert_self x R)
  have sep (A B : Edge n) (xa : x ∉ A) (ha : A.Nonempty) (ab : Disjoint A B) :
      ¬ insert x A ⊆ insert x B := by
    obtain ⟨i,hi⟩ := ha
    intro sub
    have m := mem_insert.mp (sub (mem_insert_of_mem hi))
    exact disjoint_left.mp ab hi (m.resolve_left (ne_of_mem_of_not_mem hi xa))
  have lr := sep L R xl (card_pos.mp (by omega)) dis
  have rl := sep R L xr (card_pos.mp (by omega)) dis.symm
  have ne : insert x L ≠ insert x R := fun e ↦ lr e.subset
  refine ⟨⟨?_,?_,?_⟩,by simp [branch,el,er,ne],?_⟩
  · intro G h
    simp only [branch,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> rw [← card_pos] <;> omega
  · intro G h H g s
    simp only [branch,mem_insert,mem_singleton] at h g
    rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl
    all_goals first
      | rfl
      | exact eq_of_subset_of_card_le s (by omega)
      | exact (nx (s (mem_insert_self _ _))).elim
      | exact (lr s).elim
      | exact (rl s).elim
  · intro i
    have small (A B : Edge n) (t : incident (branch E x L R) i ⊆ {A,B}) :
        #(incident (branch E x L R) i) ≤ 2 :=
      (card_le_card t).trans ((card_insert_le _ _).trans (by simp))
    by_cases ie : i ∈ E
    · have neq : i ≠ x := ne_of_mem_of_not_mem ie nx
      by_cases il : i ∈ L
      · have ir := disjoint_left.mp dis il
        apply small E (insert x L)
        simp only [incident,subset_iff,branch,mem_filter,mem_insert,mem_singleton]; grind
      · apply small E (insert x R)
        simp only [incident,subset_iff,branch,mem_filter,mem_insert,mem_singleton]; grind
    · apply small (insert x L) (insert x R)
      simp only [incident,subset_iff,branch,mem_filter,mem_insert,mem_singleton]; grind
  · intro G h
    simp only [branch,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> omega

def before (D : Scheme F n U V K) (E : Edge n) (x : Fin n) (i : Fin n) :=
  if i = x then (0 : U →ₗ[F] V) else D.read {E} i

theorem same_prefix (top : ∀ i : Fin n, i ≤ x) {i : Fin n} (hi : i ≠ x) :
    D.read (branch E x L R) i = before D E x i := by
  have ix : i < x := lt_of_le_of_ne (top i) hi
  have l := (ix.trans_le (le_last (mem_insert_self x L))).not_ge
  have r := (ix.trans_le (le_last (mem_insert_self x R))).not_ge
  have eq : past (branch E x L R) i = past {E} i := by
    ext G
    simp only [in_past,branch,mem_insert,mem_singleton]
    grind
  simp [before,hi,Scheme.read,report,eq]

theorem before_zero (D : Scheme F n U V K) (E : Edge n) (x : Fin n) :
    before D E x x = 0 := if_pos rfl

/-- A hidden pair can carry an arbitrary key change, with the last
packet fixed as well whenever both of its groups meet the pair. -/
theorem vary (top : ∀ i : Fin n, i ≤ x) (h : D.Works (branch E x L R) b)
    (ha : a ∈ E) (s : K) :
    ∃ r ∈ onTwo (before D E x) a j, D.key r = s ∧
      (¬ wins (branch E x L R) (univ.filter fun i ↦ i ≠ a ∧ i ≠ j) →
        a ≠ x → j ≠ x → D.read (branch E x L R) x r = 0) := by
  classical
  let Y := branch E x L R
  let J := (univ : Edge n).filter fun i ↦ i ≠ a ∧ i ≠ j
  have no : ¬wins Y (J.erase x) := by
    unfold Y
    rw [wins_branch]
    simp only [mem_erase,ne_eq,not_true_eq_false,false_and,or_false]
    intro sub
    simpa [J] using sub ha
  have choose : ∃ r, D.key r = s ∧ (∀ i ∈ J.erase x, D.read Y i r = 0) ∧
      (¬wins Y J → a ≠ x → j ≠ x → D.read Y x r = 0) := by
    by_cases yes : wins Y J
    · obtain ⟨r,e,t⟩ := h.hide _ no s
      exact ⟨r,e,t,fun bad ↦ (bad yes).elim⟩
    obtain ⟨r,e,t⟩ := h.hide _ yes s
    exact ⟨r,e,fun i hi ↦ t i (mem_erase.mp hi).2,fun _ ax jx ↦ t x (by simp [J,ax.symm,jx.symm])⟩
  obtain ⟨r,e,t,m⟩ := choose
  refine ⟨r,?_,e,m⟩
  intro i ia ij
  by_cases ix : i = x
  · simp [ix,before]
  rw [←same_prefix (L:=L) (R:=R) top ix]
  exact t i (by simp [J,ia,ij,ix])

end
end OnlineLinear
