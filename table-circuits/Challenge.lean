module

public import Mathlib

@[expose] public section

-- Adapted definitions from open-goat/pequalnp-proofs, revision e6bfe1a56efc768d244627b78f175b18de1acd6f.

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

open PEqualNP.CircuitLowerBounds

/-- The circuit uses only AND and OR gates, each reading at most two wires: `FanInTwo` without
NOT. An AND gate reading no wire is the constant `true` and an OR gate reading no wire is the
constant `false`; a gate reading one wire copies it. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.MetaComplexity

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

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

end PEqualNP.MetaComplexity

namespace PEqualNP.Represents

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The input on `n + m` wires with exactly left vertex `u` and right vertex `v` on. -/
def oneEach {n m : ℕ} (u : Fin n) (v : Fin m) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (fun j : Fin m => decide (j = v))

/-- `C` represents the bipartite graph `A`: it is right at every input with exactly one vertex
on each side on. -/
def Represents {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) : Prop :=
  ∀ (u : Fin n) (v : Fin m), C.eval (oneEach u v) = A u v

instance {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) : Decidable (Represents A C) := by
  unfold Represents; infer_instance

/-- Some circuit of at most `s` AND and OR gates of at most two inputs represents `A`. -/
def RepSizeAtMost {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ Represents A C

end PEqualNP.Represents

/-- Surjective row and column copying has additive gate cost under the stated essentiality assumptions. -/
theorem PEqualNP.Outside.CircuitCopies :
  ∀ (R C M N : Nat) (G : Fin R → Fin C → Bool),
    0 < R → 0 < C →
    (∀ r, ∃ s c, G r c = true ∧ G s c = false) →
    (∀ c, ∃ d r, G r c = true ∧ G r d = false) →
    ∀ (p : Fin M → Fin R) (q : Fin N → Fin C),
      Function.Surjective p → Function.Surjective q → ∀ k : Nat,
      PEqualNP.Represents.RepSizeAtMost (fun r c => G (p r) (q c)) k ↔
        ∃ j, PEqualNP.Represents.RepSizeAtMost G j ∧ j + (M-R) + (N-C) ≤ k := by
  sorry

/-- Exact monotone gate costs for the listed finite census of 104 tables. -/
theorem PEqualNP.Outside.CopyDeskCensus :
  ∀ e ∈ ([
    (3, 4, 301), (3, 4, 366), (4, 5, 33886), (4, 5, 33916), (4, 5, 34009),
    (4, 5, 34014), (4, 5, 35773), (4, 5, 35964), (4, 5, 39129), (4, 5, 39134),
    (4, 5, 39737), (4, 5, 39902), (4, 5, 47582), (4, 5, 48094), (4, 5, 101624),
    (4, 5, 101788), (4, 5, 105720), (4, 6, 266429), (4, 6, 266430), (4, 6, 266686),
    (4, 6, 267198), (4, 6, 268222), (4, 6, 274301), (4, 6, 287161), (4, 6, 287166),
    (4, 6, 290425), (4, 6, 290750), (4, 6, 291320), (4, 6, 320446), (4, 6, 323518),
    (3, 6, 4285), (3, 6, 4348), (3, 6, 4537), (3, 6, 4542), (3, 6, 5054),
    (3, 6, 6078), (3, 6, 13107), (3, 6, 14140), (4, 6, 389054), (4, 6, 799224),
    (4, 6, 799539), (4, 6, 799548), (4, 6, 800572), (4, 6, 815608), (4, 6, 838899),
    (4, 6, 902972), (4, 6, 905020), (5, 5, 26412065), (5, 5, 26417185), (5, 5, 27039937),
    (5, 5, 30280737), (5, 5, 30280801), (5, 5, 30306401), (5, 5, 30475297), (5, 5, 31361057),
    (5, 5, 31388737), (5, 5, 31523873), (5, 5, 31654945), (5, 5, 31660065), (5, 5, 31917089),
    (5, 5, 31930401), (5, 5, 32442401), (4, 5, 34010), (4, 5, 34940), (4, 5, 39130),
    (4, 5, 39160), (4, 5, 39710), (4, 5, 47574), (4, 5, 101560), (4, 5, 101780),
    (4, 6, 266682), (4, 6, 267186), (4, 6, 267190), (4, 6, 270588), (4, 6, 274237),
    (4, 6, 287162), (4, 6, 287224), (4, 6, 290361), (4, 6, 290366), (4, 6, 290490),
    (4, 6, 320434), (4, 6, 320438), (4, 6, 322998), (4, 6, 386990), (3, 6, 4538),
    (3, 6, 5046), (3, 6, 6062), (3, 6, 12664), (3, 6, 14124), (4, 6, 799096),
    (4, 6, 799537), (4, 6, 800556), (4, 6, 836592), (4, 6, 902956), (5, 5, 27007169),
    (5, 5, 27460641), (5, 5, 27465761), (5, 5, 28121121), (5, 5, 30280769), (5, 5, 31328289),
    (5, 5, 31354945), (5, 5, 32249889), (5, 5, 32250049), (5, 5, 32376865)] : List (Nat × Nat × Nat)), ∀ k : Nat,
    PEqualNP.Represents.RepSizeAtMost
      (fun (r : Fin e.1) (c : Fin e.2.1) => e.2.2.testBit (e.2.1*r.val+c.val)) k ↔ e.1+e.2.1 ≤ k := by
  sorry

/-- A family separating positive formula leaf counts and monotone circuit cost. -/
theorem PEqualNP.Outside.FormulaGap :
  let Pos := fun {n : Nat} (f : PEqualNP.MetaComplexity.DMFormula n) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true)
      (fun _ _ l r => l ∧ r) (fun _ _ l r => l ∧ r) f
  (∀ k : Nat, 0 < k →
    let G := fun (r c : Fin (k+2)) =>
      decide ((r.val ≤ k ∧ c.val ≤ k ∧ (r.val < k ∨ c.val < k)) ∨ (r.val = k+1 ∧ c.val = k+1))
    let Fits := fun (f : PEqualNP.MetaComplexity.DMFormula ((k+2)+(k+2))) =>
      ∀ a : Fin (k+2) × Fin (k+2),
        f.eval (Fin.addCases (fun i => decide (i = a.1)) (fun j => decide (j = a.2))) = G a.1 a.2
    (¬ PEqualNP.Represents.RepSizeAtMost G (2*k+3)) ∧ PEqualNP.Represents.RepSizeAtMost G (2*k+4) ∧
    (∀ f, Pos f → Fits f → 3*k+4 ≤ f.leaves) ∧ ∃ f, Pos f ∧ Fits f ∧ f.leaves = 3*k+4) ∧
  (∀ m ∈ ([34262,39902,47574,48094,105720] : List Nat),
    let G := fun (r : Fin 4) (c : Fin 5) => m.testBit (5*r.val+c.val)
    let Fits := fun (f : PEqualNP.MetaComplexity.DMFormula 9) =>
      ∀ (r : Fin 4) (c : Fin 5), f.eval (fun i => (PEqualNP.Represents.oneEach r c).getD i.val false) = G r c
    (¬ PEqualNP.Represents.RepSizeAtMost G 8) ∧ PEqualNP.Represents.RepSizeAtMost G 9 ∧
    (∀ f, Pos f → Fits f → 11 ≤ f.leaves) ∧ ∃ f, Pos f ∧ Fits f ∧ f.leaves = 11) := by
  sorry

/-- Exact bounds with negation for a missing matching and positive bounds for the complement. -/
theorem PEqualNP.Outside.MissingMatching :
  ∀ (R C s : Nat), 2 ≤ s → s < R → s < C → ∀ k : Nat,
    ((∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size ≤ k ∧
      PEqualNP.Represents.Represents
        (fun (u : Fin R) (v : Fin C) => !decide (u.val = v.val ∧ u.val < s)) D) ↔ 2*s ≤ k) ∧
    (PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin R) (v : Fin C) => decide (u.val = v.val ∧ u.val < s)) k ↔ 2*s-1 ≤ k) := by
  sorry

/-- Exact gate budgets for surjective copies of the displayed rectangular seed. -/
theorem PEqualNP.Outside.OriginalCopyFamily :
  ∀ (M N : Nat) (p : Fin M → Fin 3) (q : Fin N → Fin 4),
    Function.Surjective p → Function.Surjective q → ∀ k : Nat,
      PEqualNP.Represents.RepSizeAtMost
        (fun r c => (856 : Nat).testBit (4 * (p r).val + (q c).val)) k ↔ M+N ≤ k := by
  sorry

/-- Exact gate costs for three missing disjoint pairs, with and without negation, and for the complement. -/
theorem PEqualNP.Outside.ThreeMissing :
  ∀ (R C : Nat), 4 ≤ R → 4 ≤ C → ∀ k : Nat,
    let G := fun (r : Fin R) (c : Fin C) => (64478 : Nat).testBit (4 * min r.val 3 + min c.val 3)
    (PEqualNP.Represents.RepSizeAtMost G k ↔ R+C+1 ≤ k) ∧
    ((∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
        D.size ≤ k ∧ PEqualNP.Represents.Represents G D) ↔ 6 ≤ k) ∧
    (PEqualNP.Represents.RepSizeAtMost (fun r c => !G r c) k ↔ 5 ≤ k) := by
  sorry

/-- An obstruction for three corners and exact budgets on the displayed finite family. -/
theorem PEqualNP.Outside.TightFamily :
  (∀ (m : Nat) (r s : Fin 4) (c d : Fin 5),
      ((∀ (u : Fin 4), ∃ (v : Fin 5), m.testBit (5 * u.val + v.val) = true) ∧
       (∀ (u : Fin 4), ∃ (v : Fin 5), m.testBit (5 * u.val + v.val) = false) ∧
       (∀ (v : Fin 5), ∃ (u : Fin 4), m.testBit (5 * u.val + v.val) = true) ∧
       (∀ (v : Fin 5), ∃ (u : Fin 4), m.testBit (5 * u.val + v.val) = false)) →
      m.testBit (5 * r.val + c.val) = true → m.testBit (5 * r.val + d.val) = true →
      m.testBit (5 * s.val + c.val) = true → m.testBit (5 * s.val + d.val) = false →
      ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => m.testBit (5 * u.val + v.val)) 8) ∧
    (∀ m ∈ ([33885, 33886, 33916, 34009, 34010, 34014, 34262, 34270, 34940, 34969, 35000, 35220, 35228, 35741, 35773, 35964, 36764, 39129, 39130, 39134, 39160, 39710, 39737, 39770, 39902, 47574, 47582, 48094, 101560, 101624, 101780, 101788, 105720] : List Nat),
      (¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => m.testBit (5 * u.val + v.val)) 8) ∧ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => m.testBit (5 * u.val + v.val)) 9) := by
  sorry

/-- The second dated batch overlaps the larger census. It is not an additional set of 49 discoveries. -/
theorem PEqualNP.Outside.TwinDeskBatch :
  let Pos := fun {d : Nat} (f : PEqualNP.MetaComplexity.DMFormula d) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true)
      (fun _ _ l r => l ∧ r) (fun _ _ l r => l ∧ r) f
  ∀ e ∈ ([
    (3,4,301,7), (3,4,316,7), (3,4,366,7), (4,5,33886,9),
    (4,5,33916,9), (4,5,34009,9), (4,5,34014,9), (4,5,35773,9),
    (4,5,35964,9), (4,5,39129,9), (4,5,39134,9), (4,5,39737,9),
    (4,5,39902,10), (4,5,47582,9), (4,5,48094,10), (4,5,101624,9),
    (4,5,101788,9), (4,5,105720,10), (4,6,266429,10), (4,6,266430,10),
    (4,6,266686,10), (4,6,266744,10), (4,6,267198,10), (4,6,268222,10),
    (4,6,274301,10), (4,6,287161,10), (4,6,287166,10), (4,6,290425,10),
    (4,6,290750,11), (4,6,291320,10), (4,6,320446,10), (4,6,323518,11),
    (3,6,4285,9), (3,6,4348,9), (3,6,4537,9), (3,6,4542,9),
    (3,6,5054,9), (3,6,6078,9), (3,6,13107,9), (3,6,14140,9),
    (4,6,389054,11), (4,6,799224,10), (4,6,799539,10), (4,6,799548,10),
    (4,6,800572,10), (4,6,815608,11), (4,6,838899,11), (4,6,902972,10),
    (4,6,905020,11)] : List (Nat × Nat × Nat × Nat)),
    let R := e.1
    let C := e.2.1
    let G := fun (r : Fin R) (c : Fin C) => e.2.2.1.testBit (C*r.val+c.val)
    PEqualNP.Represents.RepSizeAtMost G (R+C) ∧
    (¬ PEqualNP.Represents.RepSizeAtMost G (R+C-1)) ∧
    ∀ k : Nat,
      (∃ f : PEqualNP.MetaComplexity.DMFormula (R+C), Pos f ∧
        (∀ r c, f.eval (Fin.addCases (fun i => decide (i = r)) (fun j => decide (j = c))) = G r c) ∧
        f.leaves ≤ k) ↔ e.2.2.2 + 1 ≤ k := by
  sorry

/-- Reduction to the weighted leaf count of a table with copied rows and columns. -/
theorem PEqualNP.Outside.TwinReduction :
  let Pos := fun {d : Nat} (f : PEqualNP.MetaComplexity.DMFormula d) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true)
      (fun _ _ l r => l ∧ r) (fun _ _ l r => l ∧ r) f
  let Reads := fun {d : Nat} (f : PEqualNP.MetaComplexity.DMFormula d) (i : Fin d) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => Nat) (fun j _ => if j = i then 1 else 0)
      (fun _ _ l r => l + r) (fun _ _ l r => l + r) f
  ∀ (n m : Nat) (p : Fin m → Fin n), Function.Surjective p →
    ∀ (X : (Fin n → Bool) → Prop) (H : (Fin n → Bool) → Bool), (∃ x, X x ∧ H x = true) →
    let Base := fun (f : PEqualNP.MetaComplexity.DMFormula n) => ∀ x, X x → f.eval x = H x
    let Copies := fun (g : PEqualNP.MetaComplexity.DMFormula m) =>
      ∀ (s : Fin n → Fin m), (∀ i, p (s i) = i) → ∀ x, X x →
        g.eval (fun j => if s (p j) = j then x (p j) else false) = H x
    (∀ k : Nat, (∃ f, Pos f ∧ Base f ∧ (∑ j, Reads f (p j)) ≤ k) ↔ ∃ g, Pos g ∧ Copies g ∧ g.leaves ≤ k) ∧
    (∀ B : Fin m → Nat, (∃ f, Pos f ∧ Base f ∧ ∀ j, Reads f (p j) ≤ B j) ↔ ∃ g, Pos g ∧ Copies g ∧ ∀ j, Reads g j ≤ B j) := by
  sorry

/-- Exact circuit and positive formula costs for the specified copies of a three by three seed. -/
theorem PEqualNP.Outside.TwinTable :
  let Pos := fun {d : Nat} (f : PEqualNP.MetaComplexity.DMFormula d) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true)
      (fun _ _ l r => l ∧ r) (fun _ _ l r => l ∧ r) f
  ∀ (R C : Nat) (pr : Fin R → Fin 3) (pc : Fin C → Fin 3),
    Function.Surjective pr → Function.Surjective pc →
    let G := fun (r : Fin R) (c : Fin C) =>
      decide (((pr r).val ≤ 1 ∧ (pc c).val ≤ 1 ∧ ((pr r).val < 1 ∨ (pc c).val < 1)) ∨
              ((pr r).val = 2 ∧ (pc c).val = 2))
    PEqualNP.Represents.RepSizeAtMost G (R+C) ∧
    (∀ k : Nat, k < R+C → ¬ PEqualNP.Represents.RepSizeAtMost G k) ∧
    ∀ k : Nat,
      (∃ f : PEqualNP.MetaComplexity.DMFormula (R+C), Pos f ∧
        (∀ r c, f.eval (Fin.addCases (fun i => decide (i = r)) (fun j => decide (j = c))) = G r c) ∧
        f.leaves ≤ k) ↔
      R+C+min (Finset.univ.filter (fun r => pr r = 0)).card (Finset.univ.filter (fun c => pc c = 0)).card ≤ k := by
  sorry
