import Mathlib

/-! Boundary arguments for the connected game. A colored set stays joined
    under the rule that each new vertex touches the previous set. -/
namespace CrownAccess
variable {V : Type*} {E : V → V → Prop}

def Joined (E : V → V → Prop) (S : Set V) : Prop :=
  ∀ A : Set V, (∃ x ∈ S, x ∈ A) → (∃ y ∈ S, y ∉ A) →
    ∃ x ∈ S, x ∈ A ∧ ∃ y ∈ S, y ∉ A ∧ E x y

def CanAdd (E : V → V → Prop) (S : Set V) (y : V) :=
  y ∉ S ∧ ∃ x ∈ S, E x y

theorem first (v : V) : Joined E {v} := by
  intro A hx hy
  obtain ⟨x,hxv,hxa⟩ := hx
  obtain ⟨y,hyv,hya⟩ := hy
  have eq : x = y := (show x = v from hxv).trans (show y = v from hyv).symm
  exact (hya (eq ▸ hxa)).elim

theorem preserve (symm : ∀ x y, E x y → E y x) {S : Set V}
    (conn : Joined E S) {v : V} (play : CanAdd E S v) :
    Joined E (insert v S) := by
  obtain ⟨u,hu,he⟩ := play.2
  intro A hx hy
  by_cases a : ∃ x ∈ S, x ∈ A
  · by_cases b : ∃ y ∈ S, y ∉ A
    · obtain ⟨x,hx',hxa,y,hy',hya,e⟩ := conn A a b
      exact ⟨x,Or.inr hx',hxa,y,Or.inr hy',hya,e⟩
    · obtain ⟨y,rfl|h,h'⟩ := hy
      · exact ⟨u,Or.inr hu,Classical.byContradiction fun hn => b ⟨u,hu,hn⟩,y,Or.inl rfl,h',he⟩
      · exact (b ⟨y,h,h'⟩).elim
  · obtain ⟨x,rfl|h,h'⟩ := hx
    · exact ⟨x,Or.inl rfl,h',u,Or.inr hu,fun hn => a ⟨u,hu,hn⟩,symm _ _ he⟩
    · exact (a ⟨x,h,h'⟩).elim

/-- D is a connected part already entered but not exhausted.
    Its next move can always be taken inside D if no color is blocked. -/
theorem frontier {S D : Set V} (conn : Joined E D)
    (entered : ∃ x ∈ D, x ∈ S) (remains : ∃ y ∈ D, y ∉ S) :
    ∃ y ∈ D, CanAdd E S y := by
  obtain ⟨x,_,hx,y,hy,hfree,e⟩ := conn S entered remains
  exact ⟨y,hy,hfree,x,hx,e⟩

/-- No play beyond a cut vertex until that vertex is colored. -/
theorem gate {S T : Set V} {v : V} (conn : Joined E S)
    (cross : ∀ x ∈ T, ∀ y ∉ T, E x y → y = v) (outside : ∃ y ∈ S, y ∉ T)
    (unseen : v ∉ S) : ∀ x ∈ T, x ∉ S := by
  intro x hx seen
  obtain ⟨i,_,hi,j,hj,hjt,e⟩ := conn T ⟨x,seen,hx⟩ outside
  exact unseen ((cross i hi j hjt e) ▸ hj)

/-- After an index is opened from its hub, the other endpoint is
    reachable, independently of all colors. -/
theorem through_hub {S : Set V} {v w b : V}
    (neighbor : E b w) (hub : b ∈ S) (unseen : w ∉ S) (diff : w ≠ v) :
    CanAdd E (insert v S) w := by
  exact ⟨fun h => Or.elim h diff unseen,b,Or.inr hub,neighbor⟩

#print axioms first
#print axioms preserve
#print axioms frontier
#print axioms gate
#print axioms through_hub
end CrownAccess
