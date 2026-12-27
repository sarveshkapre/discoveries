import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sums with multiplicity

We sum over lists, so different vertices or histories producing the same
tree still count separately. The lemmas here work for any finite list.
-/

noncomputable section
namespace Variation

variable {α β : Type*}

/-- Sum of real weights of a list, with multiplicity. -/
def total (l : List α) (f : α → ℝ) := (l.map f).sum

namespace total
variable (l : List α) (f g : α → ℝ)

@[simp] theorem nil : total [] f = 0 := by simp [total]

@[simp] theorem cons (x : α) : total (x :: l) f = f x + total l f := by simp [total]

@[simp] theorem append (a : List α) : total (l ++ a) f = total l f + total a f := by
  simp [total]

@[simp] theorem map (a : α → β) (h : β → ℝ) :
    total (l.map a) h = total l (fun x => h (a x)) := by
  simp [total, Function.comp_def]

@[simp] theorem bind (a : α → List β) (h : β → ℝ) :
    total (l.flatMap a) h = total l (fun x => total (a x) h) := by
  induction l <;> simp_all

theorem add : total l (fun x => f x + g x) = total l f + total l g := by
  induction l <;> simp_all
  ring

theorem sub : total l (fun x => f x - g x) = total l f - total l g := by
  induction l <;> simp_all
  ring

theorem mul (c : ℝ) : total l (fun x => c * f x) = c * total l f := by
  induction l <;> simp_all [mul_add]

theorem mul_right (c : ℝ) : total l (fun x => f x * c) = total l f * c := by
  induction l <;> simp_all [add_mul]

theorem div (c : ℝ) : total l (fun x => f x / c) = total l f / c := by
  simp only [div_eq_mul_inv, mul_right]

@[simp] theorem const (c : ℝ) : total l (fun _ => c) = l.length * c := by
  induction l <;> simp_all
  ring

theorem comm (r : List β) (h : α → β → ℝ) :
    total l (fun x => total r (h x)) = total r (fun y => total l (fun x => h x y)) := by
  induction l <;> simp_all [add]

variable {l f g}

theorem mono (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x a ih =>
    simp only [cons]
    exact add_le_add (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem cong (h : ∀ x ∈ l, f x = g x) : total l f = total l g :=
  le_antisymm (mono fun x hx => (h x hx).le) (mono fun x hx => (h x hx).ge)

theorem nonneg (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ total l f := by
  simpa using (mono (l := l) (f := fun _ => 0) h)

theorem single (h : ∀ x ∈ l, 0 ≤ f x) {x : α} (hx : x ∈ l) : f x ≤ total l f := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [cons]
    have pos (x) (p : x ∈ t) := h x (List.mem_cons_of_mem _ p)
    rcases List.mem_cons.mp hx with rfl | e
    · exact le_add_of_nonneg_right (nonneg pos)
    · exact (ih pos e).trans (le_add_of_nonneg_left (h _ List.mem_cons_self))

end total
end Variation
