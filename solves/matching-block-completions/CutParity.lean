import ExchangeFilter

/- Every cut meets a binary cycle in an even number of edges. In particular
it cannot meet one in exactly one edge. This is the only cut hypothesis
used below, and it suffices for the reachability version of the filter. -/
namespace CyclePivot

structure Ends (E V : Type) where
  left : E → V
  right : E → V

variable {E V : Type} (a : Ends E V)

inductive Reach (r : Mask E) (v : V) : V → Prop
  | base : Reach r v v
  | step {f : E} : r f → Reach r v (a.left f) → Reach r v (a.right f)
  | back {f : E} : r f → Reach r v (a.right f) → Reach r v (a.left f)

def crosses (s : V → Prop) (e : E) : Prop :=
  ¬ (s (a.left e) ↔ s (a.right e))

def noSingleton (C : Code E) : Prop :=
  ∀ u, C.word u → ∀ s e, u e → crosses a s e →
    ∃ f, u f ∧ f ≠ e ∧ crosses a s f

def connected (e : E) (r : Mask E) : Prop :=
  Reach a r (a.left e) (a.right e)

theorem cut_joins {C : Code E} (h : noSingleton a C) :
    Joins C (connected a) := by
  intro b i hi r hr
  apply Classical.byContradiction
  intro no
  let s := Reach a r (a.left i)
  have cross : crosses a s i := fun t => no (t.mp .base)
  obtain ⟨f,hf,ne,sep⟩ := h _ (b.sound i hi) s i ((b.unit i hi i hi).mpr rfl) cross
  have off : ¬b.D f := fun df => ne ((b.unit i hi f df).mp hf)
  have use := hr f ⟨hi,off,hf⟩
  exact sep ⟨.step use, .back use⟩

theorem graphic_filter {C : Code E} (h : noSingleton a C) (b : Frame C)
    (bad : Mask E → Prop) (n : Nat)
    (empty : ∀ D, ¬ (iterate (connected a) bad n).live D) :
    ∃ f : Frame C, ¬bad f.D :=
  good_basis (cut_joins a h) b bad n empty

#print axioms cut_joins
#print axioms graphic_filter
end CyclePivot
