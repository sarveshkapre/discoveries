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

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

end PEqualNP.MetaComplexity

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- The function the circuit `C` computes on `n` inputs: its value on the input string
`List.ofFn x`. Wires `0` to `n - 1` are the inputs; a wire that does not exist reads `false`. -/
def circuitFun (n : ℕ) (C : Circuit) : (Fin n → Bool) → Bool :=
  fun x => C.eval (List.ofFn x)

end PEqualNP.MetaComplexity

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- The circuit uses only AND and OR gates, each reading at most two wires: `FanInTwo` without
NOT. An AND gate reading no wire is the constant `true` and an OR gate reading no wire is the
constant `false`; a gate reading one wire copies it. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.MetaComplexity

namespace PEqualNP.CircuitLowerBounds

/-- Equality of gate operations is decidable. Not a global instance (the circuit module does not
declare one); a local instance here, for the test `g.op = GateOp.and` in `Gate.lineDegree`. -/
@[instance_reducible]
def lineDegreeGateOpDecEq : DecidableEq GateOp := by
  intro a b
  cases a <;> cases b <;>
    first
    | exact isTrue rfl
    | (rename_i m m'
       exact if h : m = m' then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl)))
    | exact isFalse (by intro h; cases h)

attribute [local instance] lineDegreeGateOpDecEq

/-- The line-degree of one gate, given the list `d` of the degrees of the wires before it: the sum
over its inputs for AND, the maximum for every other operation (OR, and by convention NOT, MOD,
MAJORITY). A missing wire counts `0`. -/
def Gate.lineDegree (g : Gate) (d : List ℕ) : ℕ :=
  if g.op = GateOp.and then (g.inputs.map fun i => d.getD i 0).sum
  else (g.inputs.map fun i => d.getD i 0).foldr max 0

/-- The line-degree of every wire of `C` on `n` inputs, with the inputs at positions in `marked`
of degree `1` and the others of degree `0`: the input degrees, then one degree per gate. -/
def Circuit.lineDegrees (C : Circuit) (n : ℕ) (marked : Finset ℕ) : List ℕ :=
  C.gates.foldl (fun d g => d ++ [g.lineDegree d])
    ((List.range n).map fun i => if i ∈ marked then 1 else 0)

/-- The line-degree of `C` on `n` inputs over the marked inputs: the degree of its output wire
(`0` if there is none). -/
def Circuit.lineDeg (C : Circuit) (n : ℕ) (marked : Finset ℕ) : ℕ :=
  (C.lineDegrees n marked).getD C.output 0

/-- `C`, on `n` inputs, has line-degree at most `D` over the marked inputs. -/
def HasLineDegree (n : ℕ) (marked : Finset ℕ) (C : Circuit) (D : ℕ) : Prop :=
  C.lineDeg n marked ≤ D

/-- Every gate of `C` is an AND or an OR gate, of any fan-in. The setting of line-degree. -/
def IsMonotoneCircuit (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or

instance (n : ℕ) (marked : Finset ℕ) (C : Circuit) (D : ℕ) :
    Decidable (HasLineDegree n marked C D) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (C : Circuit) : Decidable (IsMonotoneCircuit C) := by
  unfold IsMonotoneCircuit; infer_instance

end PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PuncturedLineBound

abbrev Inc (i j : Fin 25) : Prop :=
  i.val < 12 ∧ 12 ≤ j.val ∧ (i.val + j.val + 2) % 13 ∈ ([0,1,3,9] : List ℕ)

abbrev CorrectAt (C : Circuit) (tap : ℕ) (y : Fin 25 → Bool) : Prop :=
  (C.eval (List.ofFn y) = true ↔ ∃ i j, Inc i j ∧ y i = true ∧ y j = true) ∧
  (C.eval (List.ofFn y) = false → (C.wires (List.ofFn y)).getD tap false =
    (y ⟨12, Nat.lt_succ_of_le (Nat.le_add_right 12 12)⟩ ||
      y ⟨13, Nat.lt_succ_of_le (Nat.le_add_right 13 11)⟩ ||
      y ⟨15, Nat.lt_succ_of_le (Nat.le_add_right 15 9)⟩ ||
      y ⟨21, Nat.lt_succ_of_le (Nat.le_add_right 21 3)⟩))

abbrev Computes (C : Circuit) (tap : ℕ) := ∀ y, CorrectAt C tap y

end PuncturedLineBound

namespace PuncturedPlane

open PuncturedLineBound

/-- With line-degree at most one on each designated wire, the minimum gate count for this two-output problem is 62. -/
theorem exact_linear_minimum :
    IsLeast {k : ℕ | ∃ (C : Circuit) (tap : ℕ), C.size = k ∧ Monotone2 C ∧
      C.output < 25 + C.size ∧ tap < 25 + C.size ∧ Computes C tap ∧
      C.lineDeg 25 (Finset.Ico 12 25) ≤ 1 ∧
      (C.lineDegrees 25 (Finset.Ico 12 25)).getD tap 0 ≤ 1} 62 := by
  sorry

end PuncturedPlane
