module

public import Mathlib

@[expose] public section

namespace PEqualNP.CircuitLowerBounds
inductive GateOp where
  | and
  | or
  | not
  | mod (m : ℕ)
  | maj
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)
structure Gate where
  op : GateOp
  inputs : List ℕ
structure Circuit where
  gates : List Gate
  output : ℕ
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length
end PEqualNP.CircuitLowerBounds
namespace PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def circuitFun (n : ℕ) (C : Circuit) : (Fin n → Bool) → Bool :=
  fun x => C.eval (List.ofFn x)
end PEqualNP.MetaComplexity
namespace PEqualNP.MetaComplexity.NestedCover
open PEqualNP.CircuitLowerBounds
def gateAt (C : Circuit) (j : ℕ) : Gate :=
  C.gates.getD j ⟨GateOp.or, []⟩
def ReadsBack (n : ℕ) (C : Circuit) : Prop :=
  ∀ j < C.gates.length, ∀ i ∈ (gateAt C j).inputs, i < n + j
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
def graphFun {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (A : Finset (Fin n))
    (x : Fin n → Bool) : Bool :=
  decide (∃ a ∈ A, x a = true) || decide (∃ u v, K.Adj u v ∧ x u = true ∧ x v = true)
end PEqualNP.MetaComplexity.NestedCover
namespace PEqualNP.EdgeOwnership
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
attribute [local instance] gateOpDecEq
def gateVal (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn x)).getD (n + j) false
def coneStep (n : ℕ) (cs : List (List ℕ)) (g : Gate) : List (List ℕ) :=
  cs ++ [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
    (fun w => (w - n) :: cs.getD (w - n) [])]
def cones (n : ℕ) (C : Circuit) : List (List ℕ) :=
  C.gates.foldl (coneStep n) []
def InCone (n : ℕ) (C : Circuit) (i j : ℕ) : Prop :=
  i ∈ (cones n C).getD j []
instance (n : ℕ) (C : Circuit) (i j : ℕ) : Decidable (InCone n C i j) := by
  unfold InCone; infer_instance
def AndOrOnly (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or
instance (C : Circuit) : Decidable (AndOrOnly C) := by
  unfold AndOrOnly; infer_instance
end PEqualNP.EdgeOwnership
namespace PEqualNP.CleanedNonEdge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership
attribute [local instance] gateOpDecEq
def orStep (n : ℕ) (cs : List (List ℕ)) (g : Gate) : List (List ℕ) :=
  cs ++ [cs.length :: (if g.op = GateOp.or then
    (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
      (fun w => cs.getD (w - n) [])
    else [])]
def orSets (n : ℕ) (C : Circuit) : List (List ℕ) :=
  C.gates.foldl (orStep n) []
def OrReaches (n : ℕ) (C : Circuit) (w g : ℕ) : Prop :=
  n ≤ w ∧ g ∈ (orSets n C).getD (w - n) []
instance (n : ℕ) (C : Circuit) (w g : ℕ) : Decidable (OrReaches n C w g) := by
  unfold OrReaches; infer_instance
end PEqualNP.CleanedNonEdge
namespace PEqualNP.TopForm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge
attribute [local instance] gateOpDecEq
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
def NoFourCycle : Prop :=
  ∀ a b : Fin n, a ≠ b → (Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w).card ≤ 1
instance : Decidable (NoFourCycle G) := by unfold NoFourCycle; infer_instance
def IsAO2 (n : ℕ) (C : Circuit) : Prop :=
  AndOrOnly C ∧ ReadsBack n C ∧ ∀ g ∈ C.gates, g.inputs.length = 2
instance (n : ℕ) (C : Circuit) : Decidable (IsAO2 n C) := by unfold IsAO2; infer_instance
def BelowF (j : ℕ) : Prop := ∀ x : Fin n → Bool, gateVal n C j x = true → graphFun G ∅ x = true
instance (j : ℕ) : Decidable (BelowF G C j) := by unfold BelowF; infer_instance
def IsLeastAO : Prop := IsAO2 n C ∧ circuitFun n C = graphFun G ∅ ∧
  ∀ C' : Circuit, IsAO2 n C' → circuitFun n C' = graphFun G ∅ → C.size ≤ C'.size
def TopForm : Prop := ∀ i < C.gates.length, ∀ j < C.gates.length,
  (gateAt C i).op = GateOp.and → BelowF G C i → (gateAt C j).op = GateOp.and → ¬ InCone n C i j
def gatesWhere (P : ℕ → Prop) [DecidablePred P] : Finset ℕ := (Finset.range C.gates.length).filter P
def tops  := gatesWhere C fun j => (gateAt C j).op = GateOp.and ∧ BelowF G C j
def opnd (C : Circuit) (a : ℕ) (b : Fin 2) : ℕ := (gateAt C a).inputs.getD b 0
def orIn (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i : ℕ) = w ∨ ∃ k < C.gates.length,
    OrReaches n C w k ∧ (gateAt C k).op = GateOp.or ∧ (i : ℕ) ∈ (gateAt C k).inputs
def side (a : ℕ) (b : Fin 2) : Finset (Fin n) := orIn n C (opnd C a b)
def starEdges : Finset (Sym2 (Fin n)) :=
  (tops G C).biUnion fun a => (side C a 0 ×ˢ side C a 1).image fun p => s(p.1, p.2)
def Ustar := G.edgeFinset \ starEdges G C
end PEqualNP.TopForm

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm

namespace GeneralThree

/-- The actual repeated-read bound on the desk, with the chosen matching's size. -/
abbrev wireBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (S : Finset (Fin n)) :=
  let uses := C.gates.flatMap Gate.inputs
  let inputs := uses.toFinset.filter fun w => w < n
  G.edgeFinset.card + S.card - inputs.card ≤ uses.length - uses.toFinset.card

end GeneralThree

namespace PrivateMatching

variable {n : ℕ}

abbrev shape (a b c d e : Fin n) : Finset (Sym2 (Fin n)) :=
  {s(a,b),s(b,c),s(d,e)}

end PrivateMatching

namespace DisjointEdgeBound

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Circuit}

/-- Amritpal’s repeated-read inequality holds when the three residual edges are two touching edges and one disjoint edge. -/
theorem two_touching_and_one_separate (four : NoFourCycle G) (bip : G.IsBipartite)
    (least : IsLeastAO G C) (top : TopForm G C)
    (S : Finset (Fin n)) (f : S → Fin n) (inj : Function.Injective f)
    (partners : ∀ i, f i ∉ S ∧ G.Adj i.val (f i))
    (v : Fin 5 → Fin n) (distinct : Function.Injective v)
    (shape : Ustar G C = PrivateMatching.shape (v 0) (v 1) (v 2) (v 3) (v 4)) :
    GeneralThree.wireBound G C S := by
  sorry

/-- Under the displayed hypotheses, failure with three residual edges forces those edges to be pairwise disjoint. -/
theorem failure_requires_three_disjoint (four : NoFourCycle G) (bip : G.IsBipartite)
    (least : IsLeastAO G C) (top : TopForm G C) (three : (Ustar G C).card = 3)
    (S : Finset (Fin n)) (f : S → Fin n) (inj : Function.Injective f)
    (partners : ∀ i, f i ∉ S ∧ G.Adj i.val (f i)) (failure : ¬GeneralThree.wireBound G C S)
    {p q : Sym2 (Fin n)} (hp : p ∈ Ustar G C) (hq : q ∈ Ustar G C) (ne : p ≠ q) :
    ∀ z : Fin n, z ∈ p → z ∉ q := by
  sorry

end DisjointEdgeBound

namespace ThreeMatchingBound

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.CleanedNonEdge

variable {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Circuit}

abbrev PairwiseDisjoint (U : Finset (Sym2 (Fin n))) :=
  ∀ {e f}, e ∈ U → f ∈ U → e ≠ f → ∀ x : Fin n, x ∈ e → x ∉ f

/-- Every matching satisfies the bound when the three residual edges have disjoint endpoints. Amritpal Nijjar posted the first public proof of this case. -/
theorem pairwise_disjoint (four : NoFourCycle G) (bip : G.IsBipartite)
    (least : IsLeastAO G C) (top : TopForm G C) (three : (Ustar G C).card = 3)
    (disjoint : PairwiseDisjoint (Ustar G C)) (S : Finset (Fin n)) (f : S → Fin n)
    (inj : Function.Injective f) (partners : ∀ i, f i ∉ S ∧ G.Adj i.val (f i)) :
    GeneralThree.wireBound G C S := by
  sorry

/-- Every matching satisfies the repeated-read bound for every configuration of exactly three residual edges. -/
theorem all_three (four : NoFourCycle G) (bip : G.IsBipartite)
    (least : IsLeastAO G C) (top : TopForm G C) (three : (Ustar G C).card = 3)
    (S : Finset (Fin n)) (f : S → Fin n)
    (inj : Function.Injective f) (partners : ∀ i, f i ∉ S ∧ G.Adj i.val (f i)) :
    GeneralThree.wireBound G C S := by
  sorry

end ThreeMatchingBound
