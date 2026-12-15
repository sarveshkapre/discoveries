import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Preservation under a collision inference whose child has the support forced
by all critical assignments. The hypotheses on the parent record its exact
permitted signs and positions. See the manuscript for the critical-assignment
argument and the embedding of a four-hole subgrid.
-/
namespace CollisionStep

variable {I H : Type}
abbrev Table (I H : Type) := I → H → Prop

/-- Every row is nonempty. If a pair shares a hole, either named
row has another option. This is the row and immediate-resolvent basis. -/
def Basis (a : Table I H) : Prop :=
  (∀ i, ∃ j, a i j) ∧
  ∀ u v h, u ≠ v → a u h → ∃ g, g ≠ h ∧ a v g

/-- Every other row can use at least two positions outside h and g. -/
def Room (H : Type) : Prop := ∀ h g j : H, ∃ t, t ≠ h ∧ t ≠ g ∧ t ≠ j

def privateSeats (u v : I) (h g : H) (i : I) (j : H) : Prop :=
  (i = u ∧ j = h) ∨ (i = v ∧ j = g) ∨ (i ≠ u ∧ i ≠ v ∧ j ≠ h ∧ j ≠ g)

theorem seatsBasis (room : Room H) {u v : I} {h g : H}
    (_uv : u ≠ v) (gh : g ≠ h) : Basis (privateSeats u v h g) := by
  constructor
  · intro i
    by_cases a : i = u
    · exact ⟨h, Or.inl ⟨a,rfl⟩⟩
    by_cases b : i = v
    · exact ⟨g, Or.inr (Or.inl ⟨b,rfl⟩)⟩
    obtain ⟨j,c,d,_⟩ := room h g h
    exact ⟨j, Or.inr (Or.inr ⟨a,b,c,d⟩)⟩
  · intro r i j ri trueCell
    by_cases a : i = u
    · subst i
      refine ⟨h, ?_, Or.inl ⟨rfl,rfl⟩⟩
      rcases trueCell with ⟨s,_⟩ | ⟨_,t⟩ | ⟨_,_,t,_⟩
      · exact (ri s).elim
      · exact t ▸ gh.symm
      · exact t.symm
    by_cases b : i = v
    · subst i
      refine ⟨g, ?_, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      rcases trueCell with ⟨_,t⟩ | ⟨s,_⟩ | ⟨_,_,_,t⟩
      · exact t ▸ gh
      · exact (ri s).elim
      · exact t.symm
    obtain ⟨t,c,d,e⟩ := room h g j
    exact ⟨t,e,Or.inr (Or.inr ⟨a,b,c,d⟩)⟩

def OffCross (u v : I) (h : H) (i : I) (j : H) : Prop :=
  ((i = u ∨ i = v) ∧ j ≠ h) ∨ (i ≠ u ∧ i ≠ v ∧ j = h)

/-- The positive parent has the pivot (v,h), an optional negative
marker at (u,h) and otherwise only positive cells S in the cross. -/
theorem fullRow (room : Room H) {u v : I} {h : H} (uv : u ≠ v)
    (S : Table I H) (shape : ∀ i j, S i j → OffCross u v h i j)
    (parent : ∀ a : Table I H, Basis a → a u h →
      a v h ∨ ∃ i j, S i j ∧ a i j)
    (g : H) (gh : g ≠ h) : S v g := by
  have p := parent _ (seatsBasis room uv gh) (Or.inl ⟨rfl,rfl⟩)
  rcases p with forced | ⟨i,j,inS,hit⟩
  · rcases forced with ⟨e,_⟩ | ⟨_,e⟩ | ⟨_,e,_⟩
    · exact (uv e.symm).elim
    · exact (gh e.symm).elim
    · exact (e rfl).elim
  have allowed := shape i j inS
  rcases hit with ⟨e,z⟩ | ⟨e,z⟩ | ⟨a,b,c,_⟩
  · rcases allowed with ⟨_,d⟩ | ⟨d,_⟩
    · exact (d z).elim
    · exact (d e).elim
  · exact e ▸ z ▸ inS
  · rcases allowed with ⟨d,_⟩ | ⟨_,_,d⟩
    · exact (d.elim a b).elim
    · exact (c d).elim

theorem preserve (room : Room H) {u v : I} {h : H} (uv : u ≠ v)
    (S : Table I H) (shape : ∀ i j, S i j → OffCross u v h i j)
    (parent : ∀ a : Table I H, Basis a → a u h →
      a v h ∨ ∃ i j, S i j ∧ a i j)
    (a : Table I H) (ok : Basis a) (on : a u h) :
    ∃ i j, S i j ∧ a i j := by
  obtain ⟨g,gh,hg⟩ := ok.2 u v h uv on
  exact ⟨v,g,fullRow room uv S shape parent g gh,hg⟩

theorem four : Room (Fin 4) := by unfold Room; decide

/-- Two times the number of multi-negative children is bounded by
three times the extra uses, accumulated one collision at a time. -/
theorem charge (uses heavy : ℕ) (h : 1 ≤ uses) (le : heavy ≤ uses)
    (capacity : heavy = uses → 3 ≤ uses) :
    2 * heavy + 3 ≤ 3 * uses := by
  by_cases e : heavy = uses
  · have := capacity e
    omega
  · omega

theorem total (a : List (ℕ × ℕ))
    (valid : ∀ p ∈ a, 1 ≤ p.1 ∧ p.2 ≤ p.1 ∧ (p.2 = p.1 → 3 ≤ p.1)) :
    2 * (a.map Prod.snd).sum + 3 * a.length ≤ 3 * (a.map Prod.fst).sum := by
  induction a with
  | nil => simp
  | cons p a ih =>
    obtain ⟨hp,hq,hr⟩ := valid p (by simp)
    have h := charge _ _ hp hq hr
    have h' := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

#print axioms preserve
#print axioms four
#print axioms total

end CollisionStep
