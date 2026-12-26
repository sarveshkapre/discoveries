module

public import Mathlib

@[expose] public section

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length
end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity.NestedCover

open PEqualNP.CircuitLowerBounds
/-- Gate number `j` of `C` (an OR gate with no input past the end of the list). -/
def gateAt (C : Circuit) (j : ℕ) : Gate :=
  C.gates.getD j ⟨GateOp.or, []⟩

/-- Every gate reads only earlier wires: gate `j` (wire `n + j`) reads wires below `n + j`. -/
def ReadsBack (n : ℕ) (C : Circuit) : Prop :=
  ∀ j < C.gates.length, ∀ i ∈ (gateAt C j).inputs, i < n + j
end PEqualNP.MetaComplexity.NestedCover

namespace PEqualNP.EdgeOwnership

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def AndOrOnly (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or
end PEqualNP.EdgeOwnership

namespace PEqualNP.TopForm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
/-- The model: AND and OR gates only, each reading earlier wires, each reading exactly two wires.
No constants, no NOT; not the public `Monotone2` (fan-in at most two). -/
def IsAO2 (n : ℕ) (C : Circuit) : Prop :=
  AndOrOnly C ∧ ReadsBack n C ∧ ∀ g ∈ C.gates, g.inputs.length = 2
end PEqualNP.TopForm

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover

namespace GridReplay

def rows : List ℕ := [29, 225, 1793, 294, 586, 1170]
def ports : List ℕ := [3, 40, 1064, 272, 336, 516, 644, 48, 560, 264, 392, 68, 1092]

def bank (p w : ℕ) : List Bool :=
  (List.range 6).map p.testBit ++ (List.range 11).map w.testBit ++
    ports.map (fun q => decide (w &&& q ≠ 0))

end GridReplay

namespace GridPairCover

def rows : List ℕ := [29,225,1793,294,586,1170]
def ports : List ℕ := [3,40,1064,272,336,516,644,48,560,264,392,68,1092]

def tests : List (ℕ × ℕ) :=
  [(0,1091),(2,534),(2,1290),(5,162),(9,1728),(12,216),(16,389),
   (16,1073),(18,1300),(30,16),(33,864),(36,108),(40,521),(51,256)]

def negative (p w : ℕ) : Prop :=
  p &&& 7 ≠ 7 ∧ p &&& 56 ≠ 56 ∧
  (∀ q ∈ rows ++ ports, ((List.range 11).filter (w &&& q).testBit).length ≤ 2) ∧
  (∀ i : Fin 6, p.testBit i.val = true → w &&& rows.getD i.val 0 = 0)

def point (i : Fin 17) : ℕ := if i.val < 6 then 2 ^ i.val else 0
def line (i : Fin 17) : ℕ := if i.val < 6 then 0 else 2 ^ (i.val - 6)
def points (i j : Fin 17) := point i ||| point j
def lines (i j : Fin 17) := line i ||| line j

end GridPairCover

namespace GridGeometry

abbrev Vertex := Fin 17

end GridGeometry

namespace GridCleanWitness

def wire (C : Circuit) (x : List Bool) (w : ℕ) := (C.wires x).getD w false

/-- A wire feeds itself or an actual downstream gate via a sequence of operand reads. -/
inductive Feeds (n : ℕ) (C : Circuit) : ℕ → ℕ → Prop where
  | refl (w) : Feeds n C w w
  | next {s w j} (path : Feeds n C s w) (existsGate : j < C.size)
      (reads : w ∈ (gateAt C j).inputs) : Feeds n C s (n + j)

open GridReplay (bank)

open GridPairCover (point line points lines)

def singleBank (i : Fin 17) := bank (point i) (line i)
def pairBank (i j : Fin 17) := bank (points i j) (lines i j)

end GridCleanWitness

namespace GridCircuitSigs

open GridCleanWitness GridGeometry GridReplay
open GridPairCover (points lines)

/-- Every AND on a path to the output is off on each forbidden two-bit input. -/
def LiveClean (C : Circuit) : Prop :=
  ∀ j < C.size, (gateAt C j).op = GateOp.and → Feeds 30 C (30+j) C.output →
    ∀ i t : Vertex, i ≠ t → GridPairCover.negative (points i t) (lines i t) →
      wire C (pairBank i t) (30+j) = false

def Positive (C : Circuit) : Prop :=
  ∀ (p : Fin 6) (l : Fin 11), (GridReplay.rows.getD p.val 0).testBit l.val = true →
    C.eval (bank (2^p.val) (2^l.val)) = true

def Negative (C : Circuit) : Prop :=
  ∀ p l, GridPairCover.negative p l → C.eval (bank p l) = false

end GridCircuitSigs

namespace GridFewTests

open GridReplay

def RejectsFourteen (C : Circuit) : Prop :=
  ∀ t ∈ GridPairCover.tests, C.eval (bank t.1 t.2) = false

end GridFewTests

namespace GridResult

open GridCircuitSigs

/-- The minimum is 29 gates if every output-relevant AND is silent on every forbidden two-bit input. -/
theorem exact_clean_minimum :
    IsLeast {n : ℕ | ∃ C : Circuit, IsAO2 30 C ∧ C.size = n ∧
      Positive C ∧ Negative C ∧ LiveClean C} 29 := by
  sorry

end GridResult

namespace GridSideWitness

open GridGeometry GridCleanWitness GridCircuitSigs
open GridPairCover (points lines)

def side (pointsFirst : Bool) (v : Vertex) : Bool :=
  if pointsFirst then decide (v.val < 6) else decide (6 ≤ v.val)

/-- An AND may misfire on pairs containing no vertex from the selected side. -/
def CleanOn (s : Bool) (C : Circuit) : Prop :=
  ∀ j < C.size, (gateAt C j).op = GateOp.and → Feeds 30 C (30+j) C.output →
    ∀ u v : Vertex, (side s u || side s v) = true → u ≠ v →
      GridPairCover.negative (points u v) (lines u v) →
      wire C (pairBank u v) (30+j) = false

/-- A live AND gate activates on this legal negative pair of physical bits. -/
def Fires (C : Circuit) (u v : Vertex) : Prop := u ≠ v ∧
    GridPairCover.negative (points u v) (lines u v) ∧
    ∃ j < C.size, (gateAt C j).op = GateOp.and ∧ Feeds 30 C (30+j) C.output ∧
      wire C (pairBank u v) (30+j) = true

/-- Either a point and a line witness an internal error, or both a two-point
input and a two-line input do. The two internal errors may use different ANDs. -/
def WitnessKinds (C : Circuit) : Prop :=
  (∃ u v : Vertex, Fires C u v ∧ side true u ≠ side true v) ∨
  ((∃ u v : Vertex, Fires C u v ∧ side true u = true ∧ side true v = true) ∧
   (∃ u v : Vertex, Fires C u v ∧ side true u = false ∧ side true v = false))

/-- The same sharp minimum holds when silence is required only on forbidden pairs meeting a chosen side. -/
theorem exact_one_side_minimum (s : Bool) :
    IsLeast {n : ℕ | ∃ C : Circuit, IsAO2 30 C ∧ C.size = n ∧
      Positive C ∧ Negative C ∧ CleanOn s C} 29 := by
  sorry

/-- With at most 28 gates, positives and the fourteen diagnostics force a mixed violation or both kinds of same-side violations. -/
theorem kinds_required (C : Circuit) (shape : IsAO2 30 C) (pos : Positive C)
    (neg : GridFewTests.RejectsFourteen C) (small : C.size ≤ 28) : WitnessKinds C := by
  sorry

/-- A live AND firing on a forbidden pair must feed a later AND that suppresses the signal. -/
theorem fires_is_filtered (C : Circuit) (shape : IsAO2 30 C) (neg : Negative C)
    {u v : Vertex} (f : Fires C u v) :
    ∃ j < C.size, ∃ k < C.size, j < k ∧ (gateAt C j).op = GateOp.and ∧
      (gateAt C k).op = GateOp.and ∧ wire C (pairBank u v) (30+j) = true ∧
      ∃ t ∈ (gateAt C k).inputs, Feeds 30 C (30+j) t ∧ Feeds 30 C (30+k) C.output ∧
        wire C (pairBank u v) t = true ∧ wire C (pairBank u v) (30+k) = false := by
  sorry

end GridSideWitness
