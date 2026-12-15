import CyclicPalette
import CoreReduction
import FlagCoverage

namespace Thirteen

def moves (p : Point ≃ Point) (e : Block) := e.map p.toEmbedding
def renames (p : Point ≃ Point) (A B : Family) :=
  ∀ e, e ∈ B ↔ ∃ f ∈ A, moves p f = e

theorem move_complete {p : Point ≃ Point} {A B : Family}
    (h : renames p A B) {e : Block} (he : e ∈ completed A) : moves p e ∈ completed B := by
  rcases he with he|he
  · exact Or.inl ((h _).mpr ⟨e,he,rfl⟩)
  right
  refine ⟨by simpa [moves] using he.1,?_⟩
  intro b hb sub
  obtain ⟨f,hf,rfl⟩ := (h b).mp hb
  apply he.2 _ hf
  intro i hi
  have hj : p.toEmbedding i ∈ moves p f := sub (Finset.mem_map_of_mem p.toEmbedding hi)
  obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hj
  rwa [← p.toEmbedding.injective eq]

theorem move_color {p : Point ≃ Point} {A B : Family}
    (h : renames p A B) (hc : Colorable (completed B)) : Colorable (completed A) := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨fun e => c (moves p e),?_⟩
  intro e he f hf u hu hv eq
  have heq := hc _ (move_complete h he) _ (move_complete h hf) _
    (Finset.mem_map_of_mem p.toEmbedding hu) (Finset.mem_map_of_mem p.toEmbedding hv) eq
  exact Finset.map_injective _ heq

def included (R : Set ListOfBlocks) : Set ListOfBlocks :=
  {A | ∃ B ∈ R, ∃ p, renames p A B}

def colored (R : Set ListOfBlocks) :=
  ∀ B ∈ R, ∃ (p : Point ≃ Point) (c : Block → Point), Proper B c ∧
    ∀ e ∈ B, Available B p e (c e)

/-- This implication separates the two external computational checks
from the finite reduction. The counts concern labeled families. -/
theorem from_census {R : Set ListOfBlocks} (base : ∅ ∈ R)
    (bal : Balance (included R)) (col : colored R) :
    ∀ H, Linear H → Colorable H := by
  classical
  have hb : ∅ ∈ included R := by
    refine ⟨∅,base,Equiv.refl _,?_⟩
    simp [renames]
  apply reduction
  intro P hP
  let a : ListOfBlocks := Finset.univ.filter fun b => b ∈ P
  have ha : (a : Family) = P := by ext b; simp [a]
  have hh : admissible a := by rwa [ha]
  obtain ⟨b,hb',p,hp⟩ := exhaustive hb bal hh
  obtain ⟨q,c,hc,hs⟩ := col b hb'
  rw [← ha]
  exact move_color hp (complete_coloring hc hs)

end Thirteen
#print axioms Thirteen.move_color
#print axioms Thirteen.from_census
