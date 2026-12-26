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

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

/-- The position of the input `x` in a truth table: the number whose binary digit `i` (digit
`0` is the least significant) is `x i`. It is below `2 ^ n`. -/
def tableIndex {n : ℕ} (x : Fin n → Bool) : ℕ :=
  Finset.univ.sum (fun i : Fin n => if x i = true then 2 ^ (i : ℕ) else 0)

end PEqualNP.MetaComplexity

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- The circuit uses only AND and OR gates, each reading at most two wires: `FanInTwo` without
NOT. An AND gate reading no wire is the constant `true` and an OR gate reading no wire is the
constant `false`; a gate reading one wire copies it. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.MetaComplexity

/-- A ten-gate minimum for L-meta-76925 -/
theorem PEqualNP.Outside.V_meta_76925__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398069920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398069920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  sorry

/-- A ten-gate minimum for L-meta-77011 -/
theorem PEqualNP.Outside.V_meta_77011__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752050289819776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752050289819776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  sorry

/-- A ten-gate minimum for L-meta-77233 -/
theorem PEqualNP.Outside.V_meta_77233__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915775840761997440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915775840761997440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  sorry

/-- A ten-gate minimum for L-meta-77401 -/
theorem PEqualNP.Outside.V_meta_77401__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366660557512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366660557512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  sorry
