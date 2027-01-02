import Sharing.Separation.Contact
import Sharing.Copy.ThreeGroups

/-! # Two possible continuations of a single known family
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

/-- The only active people have minimal groups BX, AX and ABC.
The other n−4 people are isolated and may arrive in any positions. -/
def wedge (B X A C : Fin n) : Family n := ThreeGroups.branch {B,A,C} B A X X

def Pattern (T : Family n) := ∃ B X A C : Fin n, B ≠ X ∧ B ≠ A ∧ B ≠ C ∧
    X ≠ A ∧ X ≠ C ∧ A ≠ C ∧ T = wedge B X A C

omit [NeZero n] in
theorem pattern_shape {T : Family n} (k : Pattern T) : ThreeGroups.Shape T := by
  obtain ⟨B,X,A,C,bx,ba,bc,xa,xc,ac,rfl⟩ := k
  exact ThreeGroups.shape (by simp [ba,bc,ac]) (by simp [bx.symm,xa,xc])
    (by simp [bx.symm,xa,xc]) ba bx bx xa.symm xa.symm

omit [NeZero n] in
@[simp] theorem qualified (I : Edge n) :
    wins (wedge i x a c) I ↔ (i ∈ I ∧ a ∈ I ∧ c ∈ I) ∨ i ∈ I ∧ x ∈ I ∨ a ∈ I ∧ x ∈ I := by
  simp [wedge,insert_subset_iff]

structure Layout (i x a : Fin n) : Prop where
  ix : i < x
  xa : x < a
  top : ∀ r : Fin n, r ≤ a
  pen : ∀ r : Fin n, r ≠ a → r ≤ x

def before (D : Scheme F n U V K) (j : Fin n) := D.read ∅ j
def lastPair (D : Scheme F n U V K) (i x : Fin n) := D.read {{i,x}} x
def joint (D : Scheme F n U V K) (i x : Fin n) := (before D i).prod (lastPair D i x)

def Space (D : Scheme F n U V K) (i x : Fin n) (Q : Edge n) :=
  (⨅ j ∈ Q, LinearMap.ker (before D j)).map (joint D i x)

theorem member {y : V × V} :
    y ∈ Space D i x Q ↔ ∃ r, (∀ j ∈ Q, before D j r = 0) ∧ joint D i x r = y := by
  simp only [Space,Submodule.mem_map,Submodule.mem_iInf,LinearMap.mem_ker]

theorem earlier (u : j < x) (v : x < a) :
    D.read (wedge i x a c) j = before D j := by
  have m : past (wedge i x a c) j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨q,r⟩ := in_past.mp he
    simp only [wedge,ThreeGroups.branch,mem_insert,mem_singleton] at q
    rcases q with rfl|rfl|rfl
    · exact (u.trans v).not_ge ((le_last (by simp : a ∈ ({i,a,c} : Edge n))).trans r)
    · exact u.not_ge ((le_last (by simp : x ∈ ({i,x} : Edge n))).trans r)
    exact u.not_ge ((le_last (by simp : x ∈ ({a,x} : Edge n))).trans r)
  simp only [before,Scheme.read,report,m]
  simp [past]

theorem arrived (k : Layout i x a) :
    D.read (wedge i x a c) x = lastPair D i x := by
  have m : past (wedge i x a c) x = past {{i,x}} x := by
    ext e
    simp only [in_past,wedge,ThreeGroups.branch,mem_insert,mem_singleton]
    constructor
    · rintro ⟨u,t⟩
      refine ⟨?_,t⟩
      rcases u with rfl|rfl|rfl
      · exact (k.xa.not_ge ((le_last (by simp : a ∈ ({i,a,c} : Edge n))).trans t)).elim
      · rfl
      exact (k.xa.not_ge ((le_last (by simp : a ∈ ({a,x} : Edge n))).trans t)).elim
    exact fun h ↦ ⟨Or.inr (Or.inl h.1),h.2⟩
  simp only [lastPair,Scheme.read,report,m]

end
end Middle
