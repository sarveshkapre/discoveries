import Ranked.Insertion
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform attachment as a finite product

There are n insertions after the root. At insertion i, the new
vertex has label i+1 and its parent can be any label from 0 to i.
No ordering of siblings is part of this finite sample space.
-/

noncomputable section
open Finset
namespace Ranked

abbrev Parents (n : ℕ) := (i : Fin n) → Fin (i.val+1)
abbrev Vertex (n : ℕ) := Fin (n+1)

theorem parents_card (n : ℕ) : Fintype.card (Parents n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i+1), prod_range_add_one_eq_factorial]

namespace Parents
variable {n : ℕ} (p : Parents n)

/-- The parent of vertex i+1. -/
def prev (i : Fin n) : Vertex n := ⟨(p i).val, by have := (p i).isLt; omega⟩

theorem prev_lt (i : Fin n) : (prev p i).val < i.succ.val := (p i).isLt

abbrev Kids (v : Vertex n) := {i : Fin n // prev p i = v}

theorem kid_gt {v : Vertex n} (j : Kids p v) : v.val < j.val.succ.val := by
  simpa only [j.property] using prev_lt p j.val

/-- Subtree sizes including the vertex itself. -/
def size (v : Vertex n) : ℕ :=
  1 + ∑ j : Kids p v, size j.val.succ
termination_by n-v.val
decreasing_by
  have := kid_gt p j
  have := j.val.succ.isLt
  omega

theorem size_eq (v : Vertex n) :
    size p v = 1 + ∑ j : Kids p v, size p j.val.succ := by
  rw [size]

theorem size_pos (v : Vertex n) : 0 < size p v := by
  rw [size_eq]
  omega

theorem size_root : size p 0 = n+1 := by
  have h := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun v _ => size_eq p v)
  rw [Fin.sum_univ_succ, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Fintype.sum_fiberwise (prev p) (fun i => size p i.succ)] at h
  omega

/-- An auxiliary ordering assigns arbitrary distinct natural ranks to
the children of each vertex. It is forgotten in the parent law. -/
abbrev Label := ∀ v : Vertex n, Kids p v ↪ ℕ

theorem labels_countable : Countable (Label p) := by
  have (v : Vertex n) : Countable (Kids p v ↪ ℕ) :=
    Function.Injective.countable (f := fun e : Kids p v ↪ ℕ => e.toFun)
      (by intro x y h; exact Function.Embedding.ext (congrFun h))
  unfold Label
  infer_instance

def rank (a : Label p) (i : Fin n) := a (prev p i) ⟨i,rfl⟩

theorem rank_kid (a : Label p) {v : Vertex n} (j : Kids p v) :
    rank p a j.val = a v j := by
  rcases j with ⟨i, rfl⟩
  rfl

theorem unique_kid (a : Label p) {i j : Fin n} (h : prev p i = prev p j)
    (e : rank p a i = rank p a j) : i = j := by
  have g : a (prev p j) ⟨i,h⟩ = a (prev p j) ⟨j,rfl⟩ := by
    rw [← rank_kid, ← rank_kid]
    exact e
  exact congrArg Subtype.val ((a _).injective g)

def address (a : Label p) (v : Vertex n) : Address :=
  match v with
  | ⟨0,_⟩ => []
  | ⟨i+1,h⟩ =>
    let j : Fin n := ⟨i, by omega⟩
    address a (prev p j) ++ [rank p a j]
termination_by v.val
decreasing_by exact prev_lt p _

theorem address_zero (a : Label p) : address p a 0 = [] := by
  rw [address.eq_def]
  rfl

theorem address_succ (a : Label p) (i : Fin n) :
    address p a i.succ = address p a (prev p i) ++ [rank p a i] := by
  rw [address.eq_def]
  rfl

theorem strip_last {x y : Address} {i j : ℕ} (h : x++[i] = y++[j]) :
    x = y ∧ i = j := by
  have e := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at e
  exact ⟨List.reverse_injective (List.cons.inj e).2, (List.cons.inj e).1⟩

theorem address_inj (a : Label p) : Function.Injective (address p a) := by
  suffices h : ∀ b : ℕ, ∀ u v : Vertex n, u.val < b → address p a u = address p a v → u = v by
    exact fun u v e => h _ u v (Nat.lt_succ_self _) e
  intro b
  induction b with
  | zero => intro u v h; omega
  | succ b ih =>
    intro u v
    induction u using Fin.cases <;> induction v using Fin.cases
    · exact fun _ _ => rfl
    · simp [address_zero, address_succ]
    · simp [address_zero, address_succ]
    · rename_i i j
      intro h e
      rw [address_succ, address_succ] at e
      obtain ⟨g,t⟩ := strip_last e
      exact congrArg Fin.succ (unique_kid p a (ih _ _ (by have := prev_lt p i; omega) g) t)

end Parents
end Ranked
