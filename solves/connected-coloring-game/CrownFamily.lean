import CrownPairing
import CrownBudget

/-! Explicit base graph, corona operation, vertex counts and comparison
    arithmetic. The argument relating strategies to these graph parameters
    is given in the paper. -/
namespace CrownFamily
open CrownPairing

abbrev Part (h : ℕ) := Bool ⊕ Fin (extra h)
abbrev Base (n h : ℕ) := Bool × Option (Fin n × Part h)
abbrev Vertex (n h : ℕ) := Base n h × Option (Fin h)
variable {h n : ℕ}

def localEdge (x y : Fin n × Part h) : Prop :=
  match x.2, y.2 with
  | .inl a, .inl b => x.1 ≠ y.1 ∧ a ≠ b
  | .inl a, .inr _ => x.1 = y.1 ∧ a = false
  | .inr _, .inl b => x.1 = y.1 ∧ b = false
  | .inr _, .inr _ => False

def baseEdge (x y : Base n h) : Prop :=
  match x.2, y.2 with
  | none, none => x.1 ≠ y.1
  | none, some p => x.1 = y.1 ∧ p.2.isLeft
  | some p, none => x.1 = y.1 ∧ p.2.isLeft
  | some p, some q => x.1 = y.1 ∧ localEdge p q

def adj (H : Fin h → Fin h → Prop) (x y : Vertex n h) : Prop :=
  match x.2, y.2 with
  | none, none => baseEdge x.1 y.1
  | some _, none => x.1 = y.1
  | none, some _ => x.1 = y.1
  | some c, some d => x.1 = y.1 ∧ H c d

def hub (side : Bool) : Vertex n h := ((side,none),none)
def core (side : Bool) (i : Fin n) (a : Bool) : Vertex n h :=
  ((side,some (i,.inl a)),none)

theorem cross (H : Fin h → Fin h → Prop) (s : Bool) (i j : Fin n) :
    adj H (core s i false) (core s j true) ↔ i ≠ j := by
  simp [adj,core,baseEdge,localEdge]

theorem cone (H : Fin h → Fin h → Prop) (s : Bool) (i : Fin n) (a : Bool) :
    adj H (hub s) (core s i a) := by
  simp [adj,hub,core,baseEdge,Sum.isLeft]

theorem vertices (n h : ℕ) :
    Fintype.card (Vertex n h) = (2 + 2*(2 + extra h)*n)*(h+1) := by
  simp [Vertex,Base,Part,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  ring

theorem concrete : Fintype.card (Vertex 61 1) = 736 ∧
    CrownBudget.palette (1+extra 1) 1 = 60 := by
  rw [vertices]; decide

theorem separation {h n ordinary connected : ℕ}
    (upper : ordinary ≤ CrownBudget.palette (h+extra h) h)
    (lower : n+1 ≤ connected) :
    ordinary + (n+1-CrownBudget.palette (h+extra h) h) ≤ connected ∨
    n+1 < CrownBudget.palette (h+extra h) h := by omega

theorem unbounded {h : ℕ} (target : ℕ) :
    ∃ n, CrownBudget.palette (h+extra h) h ≤ n ∧
      ∀ ordinary connected : ℕ, ordinary ≤ CrownBudget.palette (h+extra h) h →
        n+1 ≤ connected → ordinary + target ≤ connected := by
  exact ⟨CrownBudget.palette (h+extra h) h + target,by omega,by intros; omega⟩

#print axioms cross
#print axioms cone
#print axioms vertices
#print axioms concrete
#print axioms separation
#print axioms unbounded
end CrownFamily
