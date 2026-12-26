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

end PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- No circuit of six or fewer gates realizes the required table on five singletons and their pairs. -/
theorem Mask69.no_six :
    ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 6 ∧
      ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
        (69 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by
  sorry

namespace FivePointMask69

/-- Seven gates suffice for the same five-input table. -/
theorem seven_suffice :
    ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧
      ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
        (69 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by
  sorry

end FivePointMask69

namespace SixPointMask133

def lit {n : Nat} (i j : Fin n) (k : Fin n) : Bool := decide (k = i ∨ k = j)

def answer {n : Nat} (mask : Nat) (i j : Fin n) : Bool :=
  mask.testBit (n * min i.val j.val + max i.val j.val)

/-- No circuit with at most seven gates realizes the six-input extension. -/
theorem no_seven : ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 7 ∧
    ∀ i j : Fin 6, C.eval (List.ofFn (lit i j)) = answer 133 i j := by
  sorry

/-- Eight gates suffice for the six-input extension. -/
theorem eight_suffice : ∃ C : Circuit, FanInTwo C ∧ C.size = 8 ∧
    ∀ i j : Fin 6, C.eval (List.ofFn (lit i j)) = answer 133 i j := by
  sorry

end SixPointMask133
