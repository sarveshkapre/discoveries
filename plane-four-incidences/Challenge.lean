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

namespace PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- The circuit uses only AND and OR gates, each reading at most two wires: `FanInTwo` without
NOT. An AND gate reading no wire is the constant `true` and an OR gate reading no wire is the
constant `false`; a gate reading one wire copies it. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
end PEqualNP.MetaComplexity

namespace PEqualNP.EdgeOwnership
def edgeGraph (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (edgeGraph n l).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l)))
end PEqualNP.EdgeOwnership

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

namespace ResidualDegree

/-- The incidence graph has 13 points and 13 lines, with differences 0, 1, 3 and 9 modulo 13. -/
abbrev plane := edgeGraph 26 ((List.finRange 13).flatMap fun p =>
  ((List.finRange 13).filter fun l => decide (p = l ∨ p = l+1 ∨ p = l+3 ∨ p = l+9)).map
    fun l => (p.val, 13 + l.val))

end ResidualDegree

namespace PlaneBound

open ResidualDegree

/-- At most four residual incidences force a least top-form circuit to have at least 64 gates. -/
theorem four_size (C : Circuit) (least : IsLeastAO plane C) (top : TopForm plane C)
    (small : (Ustar plane C).card ≤ 4) : 64 ≤ C.size := by
  sorry

/-- An exact fan-in-two circuit of size at most 63 would give a least top form with at least five residual incidences. -/
theorem five_required (C : Circuit) (ao : IsAO2 26 C)
    (computes : circuitFun 26 C = graphFun plane ∅) (small : C.size ≤ 63) :
    ∃ D, IsLeastAO plane D ∧ TopForm plane D ∧ D.size ≤ C.size ∧
      5 ≤ (Ustar plane D).card := by
  sorry

/-- Under the four-incidence bound each matching gives a lower bound for the number of repeated wire reads. -/
theorem repeat_four (C : Circuit) (least : IsLeastAO plane C) (top : TopForm plane C)
    (small : (Ustar plane C).card ≤ 4) (S : Finset (Fin 26)) (f : S → Fin 26)
    (inj : Function.Injective f) (partners : ∀ v, f v ∉ S ∧ plane.Adj v.val (f v)) :
    let uses := C.gates.flatMap Gate.inputs
    let inputs := uses.toFinset.filter fun w => w < 26
    plane.edgeFinset.card + S.card - inputs.card ≤ uses.length - uses.toFinset.card := by
  sorry

end PlaneBound

namespace PlaneDesk

open ResidualDegree

/-- The equivalent point and line labels used in the desk question. -/
abbrev coordinates (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, (p - l = 0 ∨ p - l = 1 ∨ p - l = 3 ∨ p - l = 9) ∧
    ((u = Fin.castAdd 13 p ∧ v = Fin.natAdd 13 l) ∨
     (v = Fin.castAdd 13 p ∧ u = Fin.natAdd 13 l))

/-- The same 64-gate lower bound holds for any graph specified by these incidence coordinates. -/
theorem four_for_desk (G : SimpleGraph (Fin 26)) [dec : DecidableRel G.Adj]
    (spec : ∀ u v, G.Adj u v ↔ coordinates u v) (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (four : (Ustar G C).card ≤ 4) :
    64 ≤ C.size := by
  sorry

/-- The necessary condition also holds starting from an arbitrary monotone circuit with at most two inputs per gate. -/
theorem five_for_monotone (C : Circuit) (mono : Monotone2 C)
    (computes : circuitFun 26 C = graphFun plane ∅) (small : C.size ≤ 63) :
    ∃ D, IsLeastAO plane D ∧ TopForm plane D ∧ D.size ≤ C.size ∧
      5 ≤ (Ustar plane D).card := by
  sorry

end PlaneDesk
