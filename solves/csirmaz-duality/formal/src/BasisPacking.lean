import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The simultaneous basis-projection packing lemma used on a joint type class.
Rows in a finite type class can be indexed by an arbitrary finite type. -/
namespace CsirmazAudit

variable {Row Basis View : Type} [Fintype Row] [Fintype Basis] [Nonempty Basis]
    [DecidableEq Row] [DecidableEq View]

def separate (proj : Basis → Row → View) (C : Finset Row) : Prop :=
  ∀ b, Set.InjOn (proj b) ↑C

/-- At most L rows per projection fibre implies a simultaneous code of size
at least |Row| / (|Basis| * L), stated without division or rounding. -/
theorem pack_bases (proj : Basis → Row → View) (L : ℕ)
    (fibres : ∀ b x, (Finset.univ.filter (fun y => proj b y = proj b x)).card ≤ L) :
    ∃ C : Finset Row, separate proj C ∧
      Fintype.card Row ≤ C.card * (Fintype.card Basis * L) := by
  classical
  let candidates := (Finset.univ : Finset Row).powerset.filter (separate proj)
  have mem (C : Finset Row) : C ∈ candidates ↔ separate proj C := by simp [candidates]
  have emp : (∅ : Finset Row) ∈ candidates := mem _ |>.mpr (fun b => by simp)
  obtain ⟨C, hC, maximal⟩ := candidates.exists_max_image Finset.card ⟨_, emp⟩
  have sep := (mem C).mp hC
  let fibre (x : Row) (b : Basis) := Finset.univ.filter (fun y => proj b y = proj b x)
  let conflicts (x : Row) := Finset.univ.biUnion (fibre x)
  have covered : (Finset.univ : Finset Row) ⊆ C.biUnion conflicts := by
    intro x _
    by_contra hx
    have fresh : ∀ y ∈ C, ∀ b, proj b x ≠ proj b y := by
      intro y hy b eq
      exact hx (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩⟩⟩)
    have out : x ∉ C := fun hxC => fresh x hxC (Classical.arbitrary Basis) rfl
    have ext : separate proj (insert x C) := by
      intro b p hp q hq eq
      rcases Finset.mem_insert.mp hp with px | pC
      · rcases Finset.mem_insert.mp hq with qx | qC
        · exact px.trans qx.symm
        · exact (fresh q qC b (px ▸ eq)).elim
      · rcases Finset.mem_insert.mp hq with qx | qC
        · exact (fresh p pC b (qx ▸ eq.symm)).elim
        · exact sep b pC qC eq
    have le := maximal _ ((mem _).mpr ext)
    simp [Finset.card_insert_of_notMem out] at le
  have nbd (x : Row) : (conflicts x).card ≤ Fintype.card Basis * L :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => fibres b x)
  exact ⟨C, sep, (Finset.card_le_card covered).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => nbd x))⟩

#print axioms pack_bases
end CsirmazAudit
