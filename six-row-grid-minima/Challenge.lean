module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace GridWidthSix

/-- Six bits record the rows retained in a column. -/
abbrev Column := Fin 64

/-- Number of deleted cells in a column. -/
def price (column : Column) : ℕ := 6 - (BitVec.ofNat 6 column.val).cpop.toNat

/-- Total number of deleted cells. -/
def cost (word : List Column) : ℕ := (word.map price).sum

/-- A coloring is constant across every edge of the relation. -/
def Respects {α : Type*} (adj : α → α → Prop) (color : α → Bool) : Prop :=
  ∀ u v, adj u v → color u = color v

/-- Any edge-constant binary coloring is constant on the retained vertices. -/
def OneComponent {α : Type*} (present : α → Prop) (adj : α → α → Prop) : Prop :=
  ∀ color : α → Bool, Respects adj color →
    ∀ u v, present u → present v → color u = color v

/-- Rows are numbered from zero through five. -/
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

/-- Exact values at lengths two through fifteen, indexed by length minus one. The first entry is an unused sentinel. -/
def smallMinima : Array Nat :=
  #[10000,
  0,
  2,
  2,
  4,
  4,
  4,
  4,
  4,
  6,
  6,
  6,
  6,
  6,
  6,
  8]

/-- Tabulated values through fifteen followed by twice the floored fifth of the length plus two. -/
def predicted (n : ℕ) : ℕ :=
  if n < 16 then smallMinima[n - 1]?.getD 10000 else 2 * (n / 5) + 2

/-- From length sixteen onward the formula is both a lower bound and attainable by a grid with one undirected Hamiltonian cycle. -/
theorem literal_exact_grid_minimum (n : ℕ) (hn : 16 ≤ n) :
    (∀ word : List Column, word.length = n → LiteralUnique word → 2 * (n / 5) + 2 ≤ cost word) ∧
    (∃ word : List Column, word.length = n ∧ cost word = 2 * (n / 5) + 2 ∧ LiteralUnique word) := by
  sorry

/-- The piecewise minimum holds at every length at least two. -/
theorem literal_exact_all_lengths (n : ℕ) (hn : 2 ≤ n) :
    (∀ word : List Column, word.length = n → LiteralUnique word → predicted n ≤ cost word) ∧
    (∃ word : List Column, word.length = n ∧ cost word = predicted n ∧ LiteralUnique word) := by
  sorry

/-- The fourteen small values are explicit. -/
theorem literal_short_values : (List.range 14).map (fun i => predicted (i + 2)) =
    [0, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6] := by
  sorry

end GridWidthSix
