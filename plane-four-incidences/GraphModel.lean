module
-- Adapted from the Apache 2.0 sources cited in the README. Module headers and imports were updated.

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

namespace PEqualNP.MetaComplexity.NestedCover

open PEqualNP.CircuitLowerBounds

/-- The role of a gate in a nested cover circuit. -/
inductive Kind where
  /-- An OR gate of the tree `Z_t`. -/
  | z
  /-- An OR gate of the tree `O_t`. -/
  | o
  /-- The AND gate `B_t`. -/
  | b
  /-- An OR gate of the tree TOP. -/
  | top
  deriving DecidableEq

/-- The data of a nested cover circuit on `n` inputs, read against a circuit. -/
structure NCCData (n : ℕ) where
  /-- The minimum vertex cover `T`. -/
  cover : Finset (Fin n)
  /-- `owns u v`: `u` is the owner of the edge `uv`. -/
  owns : Fin n → Fin n → Bool
  /-- The ties: `tie s = some t` is `s -> t`. -/
  tie : Fin n → Option (Fin n)
  /-- The role of gate number `j`: a kind and a vertex number (ignored for TOP). -/
  role : ℕ → Kind × ℕ
  /-- The wire of the term `B_t`. -/
  bw : Fin n → ℕ
  /-- The wire of the root of `Z_t`. -/
  zroot : Fin n → ℕ
  /-- The wire of the root of `O_t`. -/
  oroot : Fin n → ℕ
  /-- `lam t r`: the wire `O_t` reads for its owned neighbour `r`. -/
  lam : Fin n → Fin n → ℕ

/-- Gate number `j` of `C` (an OR gate with no input past the end of the list). -/
def gateAt (C : Circuit) (j : ℕ) : Gate :=
  C.gates.getD j ⟨GateOp.or, []⟩

/-- Every gate reads only earlier wires: gate `j` (wire `n + j`) reads wires below `n + j`. -/
def ReadsBack (n : ℕ) (C : Circuit) : Prop :=
  ∀ j < C.gates.length, ∀ i ∈ (gateAt C j).inputs, i < n + j

/-- The number of operand positions of the gates with index in `G` that read wire `w`. -/
def readsIn (C : Circuit) (G : Finset ℕ) (w : ℕ) : ℕ :=
  ∑ j ∈ G, (gateAt C j).inputs.count w

/-- The gates with index in `G` form a binary OR tree with leaf set `L` and root wire `ρ`: each is
an OR gate of two operands, each operand a leaf or a gate of `G`; no leaf is a gate of `G`; every
leaf and every gate of `G` is read exactly once inside `G`, except the root, read never; with no
gate, `L` is the single leaf `ρ`, otherwise `ρ` is a gate of `G`. Together with `ReadsBack` this
is exactly a binary tree in which each leaf occurs once. -/
def IsOrTree (n : ℕ) (C : Circuit) (G L : Finset ℕ) (ρ : ℕ) : Prop :=
  (∀ j ∈ G, (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2 ∧
      ∀ i ∈ (gateAt C j).inputs, i ∈ L ∨ (n ≤ i ∧ i - n ∈ G)) ∧
    (∀ w ∈ L, ¬ (n ≤ w ∧ w - n ∈ G) ∧ readsIn C G w = (if w = ρ then 0 else 1)) ∧
    (∀ j ∈ G, readsIn C G (n + j) = (if n + j = ρ then 0 else 1)) ∧
    (if G = ∅ then L = {ρ} else ∃ j ∈ G, ρ = n + j)

/-- `T` is a minimum vertex cover of `K`: a vertex cover (Mathlib's `IsVertexCover`) with no
vertex cover of smaller size. -/
def IsMinCover {n : ℕ} (K : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  K.IsVertexCover (T : Set (Fin n)) ∧
    ∀ T' : Finset (Fin n), K.IsVertexCover (T' : Set (Fin n)) → T.card ≤ T'.card

/-- The gate indices of role `(k, t)`. -/
def gatesOf {n : ℕ} (d : NCCData n) (C : Circuit) (k : Kind) (t : ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun j => d.role j = (k, t))

/-- The gate indices of TOP. -/
def topGates {n : ℕ} (d : NCCData n) (C : Circuit) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun j => (d.role j).1 = Kind.top)

/-- The leaves of `Z_t`: `x_t` and the terms `B_s` of the `s` tied to `t`. -/
def zLeaves {n : ℕ} (d : NCCData n) (t : Fin n) : Finset ℕ :=
  insert t.val ((d.cover.filter (fun s => d.tie s = some t)).image d.bw)

/-- The leaves of `O_t`: the wires `lam t r`, `r` owned by `t`. -/
def oLeaves {n : ℕ} (d : NCCData n) (t : Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun r => d.owns t r = true)).image (d.lam t)

/-- The leaves of TOP: the `x_a`, `a` in `A`, and the terms `B_t` of the untied `t`. -/
def topLeaves {n : ℕ} (d : NCCData n) (A : Finset (Fin n)) : Finset ℕ :=
  A.image Fin.val ∪ (d.cover.filter (fun t => d.tie t = none)).image d.bw

/-- One flag per wire: an input is flagged iff it is in the cover; a gate iff its role is a Z
role and it reads a flagged wire. On a valid labelling the flagged wires are the Z-nodes with
centre. Same fold as `Circuit.wires`. -/
def centreFlags (n : ℕ) (C : Circuit) (d : NCCData n) : List Bool :=
  C.gates.foldl
    (fun w g => w ++ [decide ((d.role (w.length - n)).1 = Kind.z) &&
      g.inputs.any (fun i => w.getD i false)])
    (List.ofFn fun i : Fin n => decide (i ∈ d.cover))

/-- Wire `w` is flagged by `centreFlags`. -/
def IsCentred (n : ℕ) (C : Circuit) (d : NCCData n) (w : ℕ) : Prop :=
  (centreFlags n C d).getD w false = true

/-- Owners: only an adjacent cover vertex owns an edge, and every edge has exactly one owner. -/
def OwnerOK {n : ℕ} (K : SimpleGraph (Fin n)) (d : NCCData n) : Prop :=
  (∀ u v, d.owns u v = true → K.Adj u v ∧ u ∈ d.cover) ∧
    ∀ u v, K.Adj u v → d.owns u v ≠ d.owns v u

/-- Ties: `s -> t` only for `s` in the cover and `t` the owner of the edge `ts`. -/
def TieOK {n : ℕ} (d : NCCData n) : Prop :=
  ∀ s t, d.tie s = some t → s ∈ d.cover ∧ d.owns t s = true

/-- Every gate has a role: TOP, or a role of a cover vertex `t`; a `B` role of `t` sits at the
wire `bw t` (so there is at most one per `t`). -/
def RolesOK (n : ℕ) (C : Circuit) (d : NCCData n) : Prop :=
  ∀ j < C.gates.length, (d.role j).1 = Kind.top ∨
    ∃ t ∈ d.cover, (d.role j).2 = t.val ∧ ((d.role j).1 = Kind.b → d.bw t = n + j)

/-- The term of `t`: the gate at wire `bw t` has role `B` of `t` and is the AND of the roots of
`Z_t` and `O_t`, in either order. -/
def TermOK (n : ℕ) (C : Circuit) (d : NCCData n) (t : Fin n) : Prop :=
  ∃ j < C.gates.length, d.bw t = n + j ∧ d.role j = (Kind.b, t.val) ∧
    (gateAt C j).op = GateOp.and ∧
    ((gateAt C j).inputs = [d.zroot t, d.oroot t] ∨ (gateAt C j).inputs = [d.oroot t, d.zroot t])

/-- The leaf `lam t r`: `x_r` for `r` outside the cover; for `r` in the cover a Z-node of `r`
with centre (`x_r` itself or a flagged gate of role `Z` of `r`), the root of `Z_r` if `r -> t`. -/
def LamOK (n : ℕ) (C : Circuit) (d : NCCData n) (t r : Fin n) : Prop :=
  if r ∈ d.cover then
    IsCentred n C d (d.lam t r) ∧
      (d.lam t r = r.val ∨ ∃ j < C.gates.length, d.lam t r = n + j ∧ d.role j = (Kind.z, r.val)) ∧
      (d.tie r = some t → d.lam t r = d.zroot r)
  else d.lam t r = r.val

/-- The data `d` labels `C` as a nested cover circuit of `(K, A)`. -/
def Valid (n : ℕ) (K : SimpleGraph (Fin n)) (A : Finset (Fin n)) (C : Circuit)
    (d : NCCData n) : Prop :=
  ReadsBack n C ∧ IsMinCover K d.cover ∧ OwnerOK K d ∧ TieOK d ∧ RolesOK n C d ∧
    (∀ t ∈ d.cover, TermOK n C d t ∧
      IsOrTree n C (gatesOf d C Kind.z t.val) (zLeaves d t) (d.zroot t) ∧
      IsOrTree n C (gatesOf d C Kind.o t.val) (oLeaves d t) (d.oroot t) ∧
      ∀ r, d.owns t r = true → LamOK n C d t r) ∧
    IsOrTree n C (topGates d C) (topLeaves d A) C.output

/-- `C` is a nested cover circuit of `(K, A)` on `n` inputs (definition 1.1 of the note). -/
def IsNestedCoverCircuit (n : ℕ) (K : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (C : Circuit) : Prop :=
  ∃ d : NCCData n, Valid n K A C d

/-! ## Decidability, so that small rows can be checked by `decide` -/

/-- Equality of gate operations is decidable. Not a global instance (the circuit module does not
declare one); it is made a local instance for the instances below. -/
@[instance_reducible]
def gateOpDecEq : DecidableEq GateOp := by
  intro a b
  cases a <;> cases b <;>
    first
    | exact isTrue rfl
    | (rename_i m m'
       exact if h : m = m' then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl)))
    | exact isFalse (by intro h; cases h)

attribute [local instance] gateOpDecEq

instance (n : ℕ) (C : Circuit) : Decidable (ReadsBack n C) := by
  unfold ReadsBack; infer_instance

instance (n : ℕ) (C : Circuit) (G L : Finset ℕ) (ρ : ℕ) : Decidable (IsOrTree n C G L ρ) := by
  unfold IsOrTree; infer_instance

instance {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (T : Finset (Fin n)) :
    Decidable (IsMinCover K T) :=
  inferInstanceAs (Decidable ((∀ v w : Fin n, K.Adj v w → v ∈ T ∨ w ∈ T) ∧
    ∀ T' : Finset (Fin n), (∀ v w : Fin n, K.Adj v w → v ∈ T' ∨ w ∈ T') → T.card ≤ T'.card))

instance (n : ℕ) (C : Circuit) (d : NCCData n) (w : ℕ) : Decidable (IsCentred n C d w) := by
  unfold IsCentred; infer_instance

instance {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (d : NCCData n) :
    Decidable (OwnerOK K d) := by
  unfold OwnerOK; infer_instance

instance {n : ℕ} (d : NCCData n) : Decidable (TieOK d) := by
  unfold TieOK; infer_instance

instance (n : ℕ) (C : Circuit) (d : NCCData n) : Decidable (RolesOK n C d) := by
  unfold RolesOK; infer_instance

instance (n : ℕ) (C : Circuit) (d : NCCData n) (t : Fin n) : Decidable (TermOK n C d t) := by
  unfold TermOK; infer_instance

instance (n : ℕ) (C : Circuit) (d : NCCData n) (t r : Fin n) : Decidable (LamOK n C d t r) := by
  unfold LamOK; infer_instance

instance (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (A : Finset (Fin n))
    (C : Circuit) (d : NCCData n) : Decidable (Valid n K A C d) := by
  unfold Valid; infer_instance

/-- The graph function `F_(K,A)`: some `x_a`, `a` in `A`, is true, or both ends of some edge. -/
def graphFun {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (A : Finset (Fin n))
    (x : Fin n → Bool) : Bool :=
  decide (∃ a ∈ A, x a = true) || decide (∃ u v, K.Adj u v ∧ x u = true ∧ x v = true)

end PEqualNP.MetaComplexity.NestedCover


namespace PEqualNP.EdgeOwnership

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

attribute [local instance] gateOpDecEq

/-- The input `1_uv` on `Fin n`: true exactly at `u` and at `v`. -/
def pairInput {n : ℕ} (u v : Fin n) : Fin n → Bool :=
  fun w => decide (w = u ∨ w = v)

/-- The value of gate number `j` of `C` (wire `n + j`) at the input `x` on `n` inputs. -/
def gateVal (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn x)).getD (n + j) false

/-- One step of the cone computation: given the strict cones `cs` of the gates so far (gate
`cs.length` is the next one, wire `n + cs.length`), the strict cone of gate `g` is the union,
over the wires it reads that are earlier gates, of that gate and its own strict cone. -/
def coneStep (n : ℕ) (cs : List (List ℕ)) (g : Gate) : List (List ℕ) :=
  cs ++ [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
    (fun w => (w - n) :: cs.getD (w - n) [])]

/-- The strict cones of all gates of `C` on `n` inputs, in gate order (as lists, repetitions
allowed; only membership matters). -/
def cones (n : ℕ) (C : Circuit) : List (List ℕ) :=
  C.gates.foldl (coneStep n) []

/-- Gate `i` lies strictly inside the cone of gate `j`: `j` reads the wire of `i`, directly or
through a chain of gates. -/
def InCone (n : ℕ) (C : Circuit) (i j : ℕ) : Prop :=
  i ∈ (cones n C).getD j []

instance (n : ℕ) (C : Circuit) (i j : ℕ) : Decidable (InCone n C i j) := by
  unfold InCone; infer_instance

/-- Gate `j` of `C` OWNS the pair `uv`: it is an AND gate, it is true at `1_uv`, and no AND gate
strictly inside its cone is true at `1_uv`. -/
def Owns (n : ℕ) (C : Circuit) (j : ℕ) (u v : Fin n) : Prop :=
  j < C.gates.length ∧ (gateAt C j).op = GateOp.and ∧ gateVal n C j (pairInput u v) = true ∧
    ∀ i < j, InCone n C i j → (gateAt C i).op = GateOp.and →
      gateVal n C i (pairInput u v) = false

instance (n : ℕ) (C : Circuit) (j : ℕ) (u v : Fin n) : Decidable (Owns n C j u v) := by
  unfold Owns; infer_instance

/-- `C` has a STAR PROFILE with respect to `G`: for every AND gate, either it owns no edge of
`G`, or some vertex `c` lies on every edge of `G` it owns. -/
def HasStarProfile (n : ℕ) (G : SimpleGraph (Fin n)) (C : Circuit) : Prop :=
  ∀ j < C.gates.length, (gateAt C j).op = GateOp.and →
    (∀ u v : Fin n, G.Adj u v → ¬ Owns n C j u v) ∨
      ∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → Owns n C j u v → u = c ∨ v = c

instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) :
    Decidable (HasStarProfile n G C) := by
  unfold HasStarProfile
  have : ∀ j : ℕ, Decidable ((∀ u v : Fin n, G.Adj u v → ¬ Owns n C j u v) ∨
      ∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → Owns n C j u v → u = c ∨ v = c) :=
    fun _ => inferInstance
  infer_instance

/-- Every edge of `G` is owned by some AND gate of `C`. -/
def EveryEdgeOwned (n : ℕ) (G : SimpleGraph (Fin n)) (C : Circuit) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ∃ j < C.gates.length, Owns n C j u v

instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) :
    Decidable (EveryEdgeOwned n G C) := by
  unfold EveryEdgeOwned; infer_instance

/-- Every gate of `C` is an AND or an OR gate. -/
def AndOrOnly (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or

instance (C : Circuit) : Decidable (AndOrOnly C) := by
  unfold AndOrOnly; infer_instance

/-- The simple graph on `Fin n` whose edges are the pairs of numbers listed in `l` (in either
order); a loop `(a, a)` is dropped, and a pair naming a number `≥ n` names no vertex. -/
def edgeGraph (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (edgeGraph n l).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l)))

end PEqualNP.EdgeOwnership


namespace PEqualNP.CleanedNonEdge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership

attribute [local instance] gateOpDecEq

/-- The value of wire `w` of `C` at the input `x` on `n` inputs (`false` if it does not exist). -/
def wireVal (n : ℕ) (C : Circuit) (w : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn x)).getD w false

/-- The value gate `a` reads from wire `w` at the input `x`: the wire's value if it was computed
before gate `a` (`w < n + a`), else `false`. -/
def readVal (n : ℕ) (C : Circuit) (a w : ℕ) (x : Fin n → Bool) : Bool :=
  if w < n + a then wireVal n C w x else false

/-- Gate `j` of `C` is DIRTY for `G`: it exists and is true at some input where the edge
function of `G` is false. -/
def IsDirty (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j : ℕ) :
    Prop :=
  j < C.gates.length ∧ ∃ x : Fin n → Bool, gateVal n C j x = true ∧ graphFun G ∅ x = false

instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j : ℕ) :
    Decidable (IsDirty n G C j) := by
  unfold IsDirty; infer_instance

/-- Gate `j` of `C` is a DIRTY AND gate for `G`: an AND gate that is dirty. (In the root model
the sides of an AND are OR gates, and an OR of variables is always dirty; the thinker's "dirty
gate" is a dirty product, which is this.) -/
def IsDirtyAnd (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j : ℕ) :
    Prop :=
  (gateAt C j).op = GateOp.and ∧ IsDirty n G C j

instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j : ℕ) :
    Decidable (IsDirtyAnd n G C j) := by
  unfold IsDirtyAnd; infer_instance

/-- The CLEANERS of `u, v`: the vertices adjacent to `u` or to `v`. -/
def cleaners {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun w => G.Adj u w ∨ G.Adj v w

/-- The OR of `x_w` over the cleaners of `u, v`. -/
def cleanerOr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)
    (x : Fin n → Bool) : Bool :=
  decide (∃ w ∈ cleaners G u v, x w = true)

/-- One step of the OR closure computation: given the OR closures `cs` of the gates so far
(gate `cs.length` is the next one), the OR closure of gate `g` is `[cs.length]` if `g` is not an
OR gate, and `cs.length` followed by the OR closures of its earlier gate inputs if it is. -/
def orStep (n : ℕ) (cs : List (List ℕ)) (g : Gate) : List (List ℕ) :=
  cs ++ [cs.length :: (if g.op = GateOp.or then
    (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
      (fun w => cs.getD (w - n) [])
    else [])]

/-- The OR closures of all gates of `C` on `n` inputs, in gate order. -/
def orSets (n : ℕ) (C : Circuit) : List (List ℕ) :=
  C.gates.foldl (orStep n) []

/-- Gate `g` lies in the OR closure of wire `w`: `w` is the wire of gate `g`, or of an OR gate
one of whose earlier gate inputs has `g` in its OR closure. Input wires reach no gate. -/
def OrReaches (n : ℕ) (C : Circuit) (w g : ℕ) : Prop :=
  n ≤ w ∧ g ∈ (orSets n C).getD (w - n) []

instance (n : ℕ) (C : Circuit) (w g : ℕ) : Decidable (OrReaches n C w g) := by
  unfold OrReaches; infer_instance

/-- Gate `a` is an AND gate of `C` that reads gate `g` (through OR gates) at position `p` of its
input list, the wire at that position having been computed before `a`. -/
def ReadsAt (n : ℕ) (C : Circuit) (a p g : ℕ) : Prop :=
  a < C.gates.length ∧ (gateAt C a).op = GateOp.and ∧ p < (gateAt C a).inputs.length ∧
    (gateAt C a).inputs.getD p 0 < n + a ∧ OrReaches n C ((gateAt C a).inputs.getD p 0) g

instance (n : ℕ) (C : Circuit) (a p g : ℕ) : Decidable (ReadsAt n C a p g) := by
  unfold ReadsAt; infer_instance

/-- The OTHER SIDE of gate `a` at position `p`: the AND of the values `a` reads at every
position of its input list other than `p`. -/
def otherSide (n : ℕ) (C : Circuit) (a p : ℕ) (x : Fin n → Bool) : Bool :=
  ((gateAt C a).inputs.eraseIdx p).all fun w => readVal n C a w x

/-- Gate `j` of `C` and the non-edge `{u, v}` of `G` form a CLEANED NON-EDGE:
(a) gate `j` is pointwise below `f_G ∨ (x_u ∧ x_v)`, and (b) every AND gate reading gate `j`
(through OR gates) has its other side pointwise below the OR of the cleaners of `u, v`. -/
def IsCleanedNonEdge (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (j : ℕ) (u v : Fin n) : Prop :=
  j < C.gates.length ∧ u ≠ v ∧ ¬ G.Adj u v ∧
    (∀ x : Fin n → Bool, gateVal n C j x = true →
      graphFun G ∅ x = true ∨ (x u = true ∧ x v = true)) ∧
    (∀ a < C.gates.length, ∀ p < (gateAt C a).inputs.length, ReadsAt n C a p j →
      ∀ x : Fin n → Bool, otherSide n C a p x = true → cleanerOr G u v x = true)

instance (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j : ℕ)
    (u v : Fin n) : Decidable (IsCleanedNonEdge n G C j u v) := by
  unfold IsCleanedNonEdge; infer_instance

/-- Gate `j` lies in the OR closure of the output wire of `C`: its value reaches the output
through OR gates alone. -/
def OrToOutput (n : ℕ) (C : Circuit) (j : ℕ) : Prop :=
  OrReaches n C C.output j

instance (n : ℕ) (C : Circuit) (j : ℕ) : Decidable (OrToOutput n C j) := by
  unfold OrToOutput; infer_instance

end PEqualNP.CleanedNonEdge


namespace PEqualNP.TopForm

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge

attribute [local instance] gateOpDecEq

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

/-- `G` has no 4-cycle: two distinct vertices have at most one common neighbour. -/
def NoFourCycle : Prop :=
  ∀ a b : Fin n, a ≠ b → (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card ≤ 1

instance : Decidable (NoFourCycle G) := by unfold NoFourCycle; infer_instance

/-- The model: AND and OR gates only, each reading earlier wires, each reading exactly two wires.
No constants, no NOT; not the public `Monotone2` (fan-in at most two). -/
def IsAO2 (n : ℕ) (C : Circuit) : Prop :=
  AndOrOnly C ∧ ReadsBack n C ∧ ∀ g ∈ C.gates, g.inputs.length = 2

instance (n : ℕ) (C : Circuit) : Decidable (IsAO2 n C) := by unfold IsAO2; infer_instance

/-- Gate `j` is below `F = graphFun G ∅`: wherever it is true, `F` is true. -/
def BelowF (j : ℕ) : Prop := ∀ x : Fin n → Bool, gateVal n C j x = true → graphFun G ∅ x = true

instance (j : ℕ) : Decidable (BelowF G C j) := by unfold BelowF; infer_instance

/-- `C` is a least circuit for `F` in the no-constant, fan-in-exactly-two AND/OR model `IsAO2`
(not the public `Monotone2`): it is in the model, computes `F`, and every circuit of the model
computing `F` has at least as many gates. -/
def IsLeastAO : Prop := IsAO2 n C ∧ circuitFun n C = graphFun G ∅ ∧
  ∀ C' : Circuit, IsAO2 n C' → circuitFun n C' = graphFun G ∅ → C.size ≤ C'.size

/-- Top form: no AND gate below `F` lies strictly inside the cone of an AND gate. -/
def TopForm : Prop := ∀ i < C.gates.length, ∀ j < C.gates.length,
  (gateAt C i).op = GateOp.and → BelowF G C i → (gateAt C j).op = GateOp.and → ¬ InCone n C i j

instance : Decidable (TopForm G C) := by
  unfold TopForm
  have : ∀ i : ℕ, Decidable (∀ j < C.gates.length, (gateAt C i).op = GateOp.and → BelowF G C i →
      (gateAt C j).op = GateOp.and → ¬ InCone n C i j) := fun _ => inferInstance
  infer_instance

/-- The number of ordered pairs of AND gates `(i, j)` with `i` strictly inside the cone of `j`. -/
def andPairs (n : ℕ) (C : Circuit) : ℕ :=
  ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter fun p =>
    (gateAt C p.1).op = GateOp.and ∧ (gateAt C p.2).op = GateOp.and ∧ InCone n C p.1 p.2).card

/-- The gate indices `j < C.gates.length` with `P j`. -/
def gatesWhere (P : ℕ → Prop) [DecidablePred P] : Finset ℕ := (Finset.range C.gates.length).filter P

/-- The junk AND gates: AND gates not below `F` (`IsDirtyAnd`). -/
def junk  := gatesWhere C fun j => IsDirtyAnd n G C j
/-- The tops: AND gates below `F`. -/
def tops  := gatesWhere C fun j => (gateAt C j).op = GateOp.and ∧ BelowF G C j
/-- The OR gates below `F`. -/
def orT   := gatesWhere C fun j => (gateAt C j).op = GateOp.or ∧ BelowF G C j
/-- The OR gates not below `F`. -/
def orN   := gatesWhere C fun j => (gateAt C j).op = GateOp.or ∧ ¬ BelowF G C j

/-- The gates whose input list contains the wire `n + j` of gate `j`. -/
def readers (n : ℕ) (C : Circuit) (j : ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun k => n + j ∈ (gateAt C k).inputs

/-- Operand `b` of gate `a`: the wire at position `b` of its input list (default `0`). -/
def opnd (C : Circuit) (a : ℕ) (b : Fin 2) : ℕ := (gateAt C a).inputs.getD b 0

/-- S_in: the inputs reached from wire `w` through OR gates. -/
def orIn (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i : ℕ) = w ∨ ∃ k < C.gates.length,
    OrReaches n C w k ∧ (gateAt C k).op = GateOp.or ∧ (i : ℕ) ∈ (gateAt C k).inputs

/-- The inputs reached through OR gates from operand `b` of gate `a`. -/
def side (a : ℕ) (b : Fin 2) : Finset (Fin n) := orIn n C (opnd C a b)

/-- The tops with a side reaching no input. -/
def centreless := (tops G C).filter fun a => side (n := n) C a 0 = ∅ ∨ side (n := n) C a 1 = ∅

/-- The cross pairs of the tops. -/
def starEdges : Finset (Sym2 (Fin n)) :=
  (tops G C).biUnion fun a => (side C a 0 ×ˢ side C a 1).image fun p => s(p.1, p.2)

/-- U*: the edges of `G` that are no top's cross pair. -/
def Ustar := G.edgeFinset \ starEdges G C

/-- Lambda: OR gates outside T with both children reaching inputs, inside the leaf operand of a top
whose other operand reaches exactly one input. -/
def lam := (orN G C).filter fun h => (orIn n C (opnd C h 0)).Nonempty ∧ (orIn n C (opnd C h 1)).Nonempty ∧
  ∃ a ∈ tops G C, ∃ b : Fin 2, (side (n := n) C a (1 - b)).card = 1 ∧ OrReaches n C (opnd C a b) h

/-- The mixing gates: OR gates not below `F` exactly one of whose operands reaches no input. -/
def mixing := (orN G C).filter fun m =>
  (orIn n C (opnd C m 0) = ∅) ≠ (orIn n C (opnd C m 1) = ∅)

/-- The edges `uv` of `G` with gate `g` true at the input `1_uv`. -/
def gammaE (g : ℕ) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ gateVal n C g (pairInput u v) = true

/-- Wmax(g): the vertices `w` with `g AND x_w` below `F`. -/
def wmax (g : ℕ) : Finset (Fin n) := Finset.univ.filter fun w =>
  ∀ x : Fin n → Bool, gateVal n C g x = true → x w = true → graphFun G ∅ x = true

end PEqualNP.TopForm


namespace PEqualNP.TopForm

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge

attribute [local instance] gateOpDecEq

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

/-- FORM-u: the vertices `u` that are a one-input side of a top whose operand on that side reaches
gate `g` through OR gates. -/
def formU (g : ℕ) : Finset (Fin n) := Finset.univ.filter fun u =>
  ∃ a ∈ tops G C, ∃ b : Fin 2, side C a b = {u} ∧ OrReaches n C (opnd C a b) g

/-- FORM-z: the vertices `w` that are the one-input side of a top whose other operand reaches gate
`g` through OR gates and reaches two or more inputs. -/
def formZ (g : ℕ) : Finset (Fin n) := Finset.univ.filter fun w =>
  ∃ a ∈ tops G C, ∃ b : Fin 2, 2 ≤ (side (n := n) C a b).card ∧ OrReaches n C (opnd C a b) g ∧
    side C a (1 - b) = {w}

/-- The penalised vertices for `K`: the FORM-u vertices `u` with a neighbour `v` such that `uv` is
a star edge (not in `U*`), `v` is not in `Wmax(g)` and `v` is not in `K`. -/
def pen (g : ℕ) (K : Finset (Fin n)) : Finset (Fin n) := (formU G C g).filter fun u =>
  ∃ v, G.Adj u v ∧ s(u, v) ∉ Ustar G C ∧ v ∉ wmax G C g ∧ v ∉ K

/-- The cone gates: OR gates not below `F`, outside Lambda and not mixing, in the OR closure of an
operand of `g` or of the filter operand of a centreless top reading `g`. -/
def coneGates (g : ℕ) : Finset ℕ := ((orN G C \ lam G C) \ mixing G C).filter fun h =>
  OrReaches n C (opnd C g 0) h ∨ OrReaches n C (opnd C g 1) h ∨
  ∃ a ∈ centreless G C, ∃ b : Fin 2, opnd C a b = n + g ∧ OrReaches n C (opnd C a (1 - b)) h

end PEqualNP.TopForm

