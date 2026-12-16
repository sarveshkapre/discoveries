import Vectors
import Mathlib.Data.Fintype.Sum
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


abbrev Word (α : Type) := α × α × α
abbrev Quad (α : Type) := α × α × α × α

def Good (p : Word α) : Prop := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
def Distinct (p : Quad α) : Prop :=
  Good (p.1,p.2.1,p.2.2.1) ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2

instance (p : Word α) : Decidable (Good p) := by unfold Good; infer_instance
instance (p : Quad α) : Decidable (Distinct p) := by unfold Distinct; infer_instance

variable {β : Type} [Fintype β]
def dot (x y : β → ℝ) : ℝ := ∑ i, x i * y i

lemma dot_symm (x y : β → ℝ) : dot x y = dot y x := by simp only [dot,mul_comm]

/-- Squared lengths are L, so dividing all vectors by √L gives the unit formulation. -/
structure Feasible (v : Word α → β → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  unit : ∀ a, Good a → dot (v a) (v a) = L
  path : ∀ a b c, Good a → Good b → Good c →
      dot (v a) (v c) + dot (v c) (v b) ≤ L + dot (v a) (v b)
  perim : ∀ a b c, Good a → Good b → Good c →
      -L ≤ dot (v a) (v b) + dot (v b) (v c) + dot (v c) (v a)

def node (p : Word α) (h : Good p) : Node α where
  mid := p.2.1
  ends := {p.1,p.2.2}
  size := by simp [h.2.1]
  out := by simp [h.1.symm,h.2.2]

variable [Fintype α]

def witness (p : Word α) : (α ⊕ Finset α) → ℝ :=
  if h : Good p then Sum.elim (node p h).coord (node p h).extra else 0

lemma witness_ip {a b : Word α} (ha : Good a) (hb : Good b) :
    dot (witness a) (witness b) = (node a ha).K (node b hb) := by
  rw [Node.gram]
  unfold dot witness
  rw [dif_pos ha,dif_pos hb,Fintype.sum_sum_type]
  rfl

theorem feasible : Feasible (witness (α:=α)) (4 + Node.t) where
  pos := by linarith [Node.t_pos]
  unit := fun a ha => (witness_ip ha ha).trans (Node.diag _)
  path := by
    intro a b c ha hb hc
    rw [witness_ip ha hc,witness_ip hc hb,witness_ip ha hb]
    exact Node.triangle _ _ _
  perim := by
    intro a b c ha hb hc
    rw [witness_ip ha hb,witness_ip hb hc,witness_ip hc ha]
    exact Node.perimeter _ _ _

lemma edge {i j k l : α} (h : Distinct (i,j,k,l)) :
    dot (witness (i,j,k)) (witness (j,k,l)) = -2 * Node.t := by
  obtain ⟨⟨hij,hik,hjk⟩,hil,hjl,hkl⟩ := h
  dsimp at *
  have h1 : Good (i,j,k) := ⟨hij,hik,hjk⟩
  have h2 : Good (j,k,l) := ⟨hjk,hjl,hkl⟩
  have hd : node (i,j,k) h1 ≠ node (j,k,l) h2 := fun he => hjk (congrArg Node.mid he)
  have ho : (node (i,j,k) h1).ov (node (j,k,l) h2) = 0 := by
    change ({i,k} ∩ {j,l} : Finset α).card = 0
    rw [card_eq_zero]
    ext z
    simp
    rintro (rfl|rfl) <;> simp_all [Ne.symm hjk]
  rw [witness_ip h1 h2,Node.K,if_neg hd,Node.base,Node.mixNum,ho]
  simp [Node.hit,node,hjk]
  ring

#print axioms feasible
#print axioms edge

end SDP

end
end NestedCut.Four
