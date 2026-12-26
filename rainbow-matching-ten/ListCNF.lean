module

public import Mathlib.Logic.Function.Basic

@[expose] public section

/- The certificate format uses lists of signed variables. Retain that format
under Lean 4.36, whose standard-library CNF clauses use a different layout.
The soundness proof below transports assignments along injections. -/
namespace RainbowTen

abbrev CNF.Clause (α : Type) := List (α × Bool)

structure CNF (α : Type) where
  clauses : Array (CNF.Clause α)

namespace CNF

variable {α β : Type}

def Clause.eval (v : α → Bool) (c : Clause α) : Bool :=
  c.any (fun l => v l.1 == l.2)

@[simp] theorem Clause.eval_nil (v : α → Bool) :
    Clause.eval v [] = false := rfl

def eval (v : α → Bool) (f : CNF α) : Bool :=
  f.clauses.all (fun c => c.eval v)

def Sat (v : α → Bool) (f : CNF α) : Prop := f.eval v = true

def Unsat (f : CNF α) : Prop := ∀ v, f.eval v = false

def relabel (g : α → β) (f : CNF α) : CNF β :=
  ⟨f.clauses.map (fun cl => cl.map (fun l => (g l.1, l.2)))⟩

theorem eq_of_clauses {a b : CNF α} (h : a.clauses = b.clauses) : a = b := by
  cases a; cases b; exact congrArg CNF.mk h

theorem eval_relabel (g : α → β) (f : CNF α) (v : β → Bool) :
    (f.relabel g).eval v = f.eval (v ∘ g) := by
  simp [eval, relabel, Clause.eval, List.any_map, Function.comp_def]

theorem unsat_relabel_iff {g : α → β} {f : CNF α}
    (hg : ∀ a b, g a = g b → a = b) : (f.relabel g).Unsat ↔ f.Unsat := by
  constructor
  · intro h v
    have inj : Function.Injective g := fun {a b} => hg a b
    have hr := h (Function.extend g v (fun _ => false))
    rw [eval_relabel, show Function.extend g v (fun _ => false) ∘ g = v from
      funext (inj.extend_apply v (fun _ => false))] at hr
    exact hr
  · intro h v
    rw [eval_relabel]
    exact h _

end CNF
end RainbowTen
