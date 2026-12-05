import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace SourceOverhead

variable {G AB AC BC : Type*}

/-- Transcript support on a given input triple. -/
abbrev Occurs (G AB AC BC : Type*) :=
  G → G → G → AB → AC → BC → Prop

def OnAB (occurs : Occurs G AB AC BC) (x y z : G) (u : AB) : Prop :=
  ∃ v w, occurs x y z u v w

def AtC (occurs : Occurs G AB AC BC) (x y z : G) (v : AC) (w : BC) : Prop :=
  ∃ u, occurs x y z u v w

/-- Privacy of each endpoint lets the supports on link AB depend only on the sum.
Privacy at C and separation by the full transcript then give one distinct AB
transcript at the all-zero input for each possible vector. -/
theorem sumTranscriptEmbedding [AddCommGroup G]
    (occurs : Occurs G AB AC BC)
    (zeroExecution : ∃ u v w, occurs 0 0 0 u v w)
    (privacyA : ∀ x y z y' z' u,
      x + y + z = x + y' + z' →
      (OnAB occurs x y z u ↔ OnAB occurs x y' z' u))
    (privacyB : ∀ x y z x' z' u,
      x + y + z = x' + y + z' →
      (OnAB occurs x y z u ↔ OnAB occurs x' y z' u))
    (privacyC : ∀ x y x' y' z v w,
      x + y + z = x' + y' + z →
      (AtC occurs x y z v w ↔ AtC occurs x' y' z v w))
    (separates : ∀ x y z x' y' z' u v w,
      occurs x y z u v w → occurs x' y' z' u v w → x = x') :
    Nonempty (G ↪ {u : AB // OnAB occurs 0 0 0 u}) := by
  let u₀ := Classical.choose zeroExecution
  let v := Classical.choose (Classical.choose_spec zeroExecution)
  let w := Classical.choose (Classical.choose_spec (Classical.choose_spec zeroExecution))
  have h₀ : occurs 0 0 0 u₀ v w :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec zeroExecution))
  have completion (x : G) : AtC occurs x (-x) 0 v w :=
    (privacyC 0 0 x (-x) 0 v w (by simp)).mp ⟨u₀, h₀⟩
  let chooseAB (x : G) : AB := Classical.choose (completion x)
  have occursAt (x : G) : occurs x (-x) 0 (chooseAB x) v w :=
    Classical.choose_spec (completion x)
  have occursAtZero (x : G) : OnAB occurs 0 0 0 (chooseAB x) := by
    have copied : OnAB occurs 0 (-x) x (chooseAB x) :=
      (privacyB x (-x) 0 0 x (chooseAB x) (by simp)).mp ⟨v, w, occursAt x⟩
    exact (privacyA 0 (-x) x 0 0 (chooseAB x) (by simp)).mp copied
  refine ⟨⟨fun x => ⟨chooseAB x, occursAtZero x⟩, ?_⟩⟩
  intro x x' same
  have eq : chooseAB x = chooseAB x' := congrArg Subtype.val same
  exact separates x (-x) 0 x' (-x') 0 (chooseAB x) v w (occursAt x)
    (eq ▸ occursAt x')

theorem boundedCost {bits unrestricted restricted hardCost : ℕ}
    (lower : bits ≤ unrestricted) (upper : restricted ≤ bits + hardCost)
    (padding : hardCost ≤ bits) :
    restricted ≤ 2 * unrestricted := by
  omega

#print axioms sumTranscriptEmbedding
#print axioms boundedCost

end SourceOverhead
