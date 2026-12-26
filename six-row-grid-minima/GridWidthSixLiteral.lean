module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import GridWidthSixCompression

@[expose] public section

namespace GridWidthSix

abbrev GridRow := Fin 6
abbrev GridCell (n : ℕ) := Fin n × GridRow
abbrev ColumnEdgeArray (n : ℕ) := Fin n → Fin 32 × Fin 64

/-- Column-major coordinates, with the retained cells read from the given masks. -/
def isRetained (word : List (Fin 64)) (u : GridCell word.length) : Prop :=
  word.get u.1 |>.val.testBit u.2.val

instance retainedDecidable (word : List (Fin 64)) (u : GridCell word.length) :
    Decidable (isRetained word u) := by unfold isRetained; infer_instance

/-- The vertical edge is named by its lower row and the horizontal edge by its
left column. These canonical names represent undirected edges. -/
def gridEdge (edges : ColumnEdgeArray n) (u v : GridCell n) : Prop :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧ (edges u.1).1.val.testBit u.2.val) ∨
  (u.1.val + 1 = v.1.val ∧ u.2 = v.2 ∧ (edges u.1).2.val.testBit u.2.val)

def undirectedGridEdge (edges : ColumnEdgeArray n) (u v : GridCell n) : Prop :=
  gridEdge edges u v ∨ gridEdge edges v u

/-- Grid degree from the selected vertical and both adjacent horizontal masks. -/
def selectedDegree (edges : ColumnEdgeArray n) (u : GridCell n) : ℕ :=
  let above := (edges u.1).1.val.testBit u.2.val
  let below := u.2.val != 0 && (edges u.1).1.val.testBit (u.2.val - 1)
  let after := (edges u.1).2.val.testBit u.2.val
  let before := if hi : u.1.val ≠ 0 then
    (edges ⟨u.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) u.1.isLt⟩).2.val.testBit u.2.val else false
  above.toNat + below.toNat + after.toNat + before.toNat

/-- An undirected Hamiltonian cycle specified by its spanning connected
2-regular edge set on the retained cells. The boundary condition eliminates
outgoing bits in the last column, which name no actual edge. -/
def LiteralHamiltonianCycle (word : List (Fin 64)) (edges : ColumnEdgeArray word.length) : Prop :=
  (∃ u, isRetained word u) ∧
  (∀ i, i.val + 1 = word.length → (edges i).2.val = 0) ∧
  (∀ u, selectedDegree edges u = if isRetained word u then 2 else 0) ∧
  OneComponent (isRetained word) (undirectedGridEdge edges)

/-- Uniqueness counts edge sets once, irrespective of choice of starting
vertex or of direction of traversal. -/
def LiteralUnique (word : List (Fin 64)) : Prop :=
  ∃! edges, LiteralHamiltonianCycle word edges

/-- The selected simple graph induced on the retained grid cells. -/
def literalCycleGraph (word : List (Fin 64)) (edges : ColumnEdgeArray word.length) :
    SimpleGraph {u // isRetained word u} where
  Adj u v := undirectedGridEdge edges u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> rcases h with h | h <;> omega⟩

lemma undirectedGridEdge_symm (edges : ColumnEdgeArray n) :
    Std.Symm (undirectedGridEdge edges) := ⟨fun _ _ h => h.symm⟩

lemma edgeEndsPositive {edges : ColumnEdgeArray n} {u v : GridCell n}
    (h : gridEdge edges u v) : 0 < selectedDegree edges u ∧ 0 < selectedDegree edges v := by
  unfold selectedDegree
  rcases h with ⟨hCol, hRow, hBit⟩ | ⟨hCol, hRow, hBit⟩
  · have hRow0 : v.2.val ≠ 0 := by omega
    have hCalc : v.2.val - 1 = u.2.val := by omega
    have hNZ : (v.2.val != 0) = true := bne_iff_ne.mpr hRow0
    have hBelow : (v.2.val != 0 && (edges v.1).1.val.testBit (v.2.val - 1)) = true := by
      rw [hNZ, hCalc, ← hCol, hBit]
      rfl
    simp only [hBit, hBelow, Bool.toNat_true]
    omega
  · have hCol0 : v.1.val ≠ 0 := by omega
    have hCalc : (⟨v.1.val - 1, by omega⟩ : Fin n) = u.1 := by
      apply Fin.ext
      change v.1.val - 1 = u.1.val
      omega
    simp only [dif_pos hCol0, hCalc, ← hRow, hBit, Bool.toNat_true]
    omega

lemma literalEdge_retained {word : List (Fin 64)} {edges : ColumnEdgeArray word.length}
    (cycle : LiteralHamiltonianCycle word edges) {u v : GridCell word.length}
    (h : undirectedGridEdge edges u v) : isRetained word u ∧ isRetained word v := by
  have hp : 0 < selectedDegree edges u ∧ 0 < selectedDegree edges v :=
    h.elim edgeEndsPositive (fun h => (edgeEndsPositive h).symm)
  constructor
  · by_contra hu
    rw [cycle.2.2.1 u, if_neg hu] at hp
    omega
  · by_contra hv
    rw [cycle.2.2.1 v, if_neg hv] at hp
    omega

lemma literalConnected {word : List (Fin 64)} {edges : ColumnEdgeArray word.length}
    (cycle : LiteralHamiltonianCycle word edges) : (literalCycleGraph word edges).Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, cycle.1.elim (fun u hu => ⟨⟨u, hu⟩⟩)⟩
  intro u v
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have h := (oneComponent_iff_eqvGen (isRetained word) (undirectedGridEdge edges)).mp
    cycle.2.2.2 u.val v.val u.property v.property
  have hConst : Respects (undirectedGridEdge edges) (fun r => decide (isRetained word r)) :=
    fun _ _ he => by
      have he' := literalEdge_retained cycle he
      simp [he'.1, he'.2]
  have hRetained : ∀ {a b}, Relation.EqvGen (undirectedGridEdge edges) a b →
      isRetained word a → isRetained word b := by
    intro a b hab ha
    exact of_decide_eq_true ((respects_eqvGen hConst _ _ hab).symm.trans
      (decide_eq_true ha))
  apply h.recOn (motive := fun a b _ => ∀ (ha : isRetained word a) (hb : isRetained word b),
    Relation.ReflTransGen (literalCycleGraph word edges).Adj ⟨a, ha⟩ ⟨b, hb⟩) _ _ _ _
    u.property v.property
  · intro a b h ha hb
    exact Relation.ReflTransGen.single h
  · intro a ha hb
    exact Relation.ReflTransGen.refl
  · intro a b _ ih ha hb
    let : Std.Symm (literalCycleGraph word edges).Adj := ⟨fun _ _ h => h.symm⟩
    exact symm (ih hb ha)
  · intro a b c hab hbc iha ihb ha hc
    have hb := hRetained hab ha
    exact (iha ha hb).trans (ihb hb hc)

/-- The outgoing stub of a row is fixed once the incoming and vertical
degrees have been accounted for. -/
lemma degree_forces (present outgoing : Bool) (already : ℕ) :
    already + outgoing.toNat = 2 * present.toNat ↔
      (if present then already = 1 ∨ already = 2 else already = 0) ∧
      outgoing = (present && (already == 1)) := by
  cases present <;> cases outgoing <;> simp <;> omega

/-- A spanning degree-two edge set has only one possible collection of
horizontal masks once all its vertical masks are fixed. -/
theorem literalCycle_eq_of_vertical {word : List (Fin 64)}
    {a b : ColumnEdgeArray word.length}
    (ha : LiteralHamiltonianCycle word a) (hb : LiteralHamiltonianCycle word b)
    (hVertical : ∀ i, (a i).1 = (b i).1) : a = b := by
  ext i
  · exact congrArg Fin.val (hVertical i)
  · have hSecond : ∀ c : ℕ, ∀ hc : c < word.length,
        (a ⟨c, hc⟩).2.val = (b ⟨c, hc⟩).2.val := by
      intro c
      induction c using Nat.strong_induction_on with
      | ind c ih =>
        intro hc
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 6
        · let cell : GridCell word.length := (⟨c, hc⟩, ⟨r, hr⟩)
          have e := (ha.2.2.1 cell).trans (hb.2.2.1 cell).symm
          unfold selectedDegree at e
          rw [hVertical cell.1] at e
          by_cases hd : c = 0
          · have hd' : cell.1.val = 0 := hd
            simp only [dif_neg (not_not_intro hd')] at e
            change _ + _ + ((a ⟨c, hc⟩).2.val.testBit r).toNat + _ =
              _ + _ + ((b ⟨c, hc⟩).2.val.testBit r).toNat + _ at e
            cases hA : (a ⟨c, hc⟩).2.val.testBit r <;>
              cases hB : (b ⟨c, hc⟩).2.val.testBit r <;>
              simp only [hA, hB, Bool.toNat_false, Bool.toNat_true] at e ⊢ <;> omega
          · have hd' : cell.1.val ≠ 0 := hd
            have hp : c - 1 < word.length := (Nat.sub_le c 1).trans_lt hc
            have hPrev := ih (c - 1) (by omega) hp
            simp only [dif_pos hd'] at e
            change _ + _ + ((a ⟨c, hc⟩).2.val.testBit r).toNat +
                ((a ⟨c - 1, hp⟩).2.val.testBit r).toNat =
              _ + _ + ((b ⟨c, hc⟩).2.val.testBit r).toNat +
                ((b ⟨c - 1, hp⟩).2.val.testBit r).toNat at e
            rw [hPrev] at e
            cases hA : (a ⟨c, hc⟩).2.val.testBit r <;>
              cases hB : (b ⟨c, hc⟩).2.val.testBit r <;>
              simp only [hA, hB, Bool.toNat_false, Bool.toNat_true] at e ⊢ <;> omega
        · have hPow : 64 ≤ 2 ^ r := by
            change 2 ^ 6 ≤ 2 ^ r
            exact Nat.pow_le_pow_right (by decide) (by omega)
          exact (Nat.testBit_lt_two_pow ((a ⟨c, hc⟩).2.isLt.trans_le hPow)).trans
            (Nat.testBit_lt_two_pow ((b ⟨c, hc⟩).2.isLt.trans_le hPow)).symm
    exact hSecond i.val i.isLt

end GridWidthSix
