import Variation.Uniform

/-!
# Mark a child and delete its branch

For a sum over marked branches, growth either creates the marked
branch, occurs inside it, or occurs in the remaining tree. Unlike a
selection by age or size this identity keeps the remainder unbiased.
-/

noncomputable section
namespace Variation.Tree

def marked (f : Tree → Tree → ℝ) (t : Tree) :=
  total t.cuts fun z => f z.1 z.2

@[simp] theorem marked_tip (f : Tree → Tree → ℝ) : marked f tip = 0 := rfl

theorem marked_put (f : Tree → Tree → ℝ) (a b : Tree) :
    marked f (put a b) = f a b + marked (fun x y => f x (put a y)) b := by
  simp only [marked, cuts,total.cons,total.map]

theorem marked_sum (f g : Tree → Tree → ℝ) (t : Tree) :
    marked (fun x y => f x y + g x y) t = marked f t + marked g t :=
  total.add _ _ _

theorem marked_comm {α : Type*} (t : Tree) (l : List α) (f : α → Tree → Tree → ℝ) :
    total l (fun z => marked (f z) t) =
      marked (fun a b => total l (fun z => f z a b)) t := by
  unfold marked
  rw [total.comm]

theorem marked_inside (f : Tree → Tree → ℝ) (t : Tree) :
    total t.inside (marked f) =
      marked (fun a b => total a.grow (fun z => f z b) + total b.inside (f a)) t := by
  induction t generalizing f with
  | tip => rfl
  | put a b _ ih =>
    let g := fun x y => f x (put a y)
    rw [inside_put, total.append, total.map, total.map,marked_put]
    simp only [marked_put, total.add,inside_put,total.append,total.map]
    rw [marked_comm, ih g]
    simp only [marked_sum,g]
    ring

theorem marked_grow (f : Tree → Tree → ℝ) (t : Tree) :
    total t.grow (marked f) = f tip t +
      marked (fun a b => total a.grow (fun z => f z b) + total b.grow (f a)) t := by
  rw [grow, total.cons, marked_put, marked_inside]
  simp only [grow,total.cons,marked_sum]
  ring

end Variation.Tree
