import Variation.Double

/-!
# Two different marks

When we remove two children, the final remainder does not depend on
the order of removal. Both the embedding argument and the moment
calculation need this fact, including the case of isomorphic siblings.
-/

noncomputable section
namespace Variation.Tree

variable {t x a y b : Tree}

theorem Cut.exchange (p : Cut t x a) (q : Cut a y b) :
    ∃ c, Cut t y c ∧ Cut c x b := by
  induction t generalizing a b with
  | tip => simp [Cut,cuts] at p
  | put d e _ ih =>
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨u,h,rfl⟩
    · exact ⟨_,q.behind _,front _ _⟩
    rcases cut_put.mp q with ⟨rfl,rfl⟩ | ⟨v,g,rfl⟩
    · exact ⟨_,front _ _,h⟩
    obtain ⟨c, f, k⟩ := ih h g
    exact ⟨_,f.behind _,k.behind _⟩

theorem marked_mono {f g : Tree → Tree → ℝ} (h : ∀ u v, Cut t u v → f u v ≤ g u v) :
    marked f t ≤ marked g t :=
  total.mono fun z hz => h z.1 z.2 hz

theorem marked_nonneg {f : Tree → Tree → ℝ} (h : ∀ u v, Cut t u v → 0 ≤ f u v) :
    0 ≤ marked f t :=
  total.nonneg fun z hz => h z.1 z.2 hz

/-- Pay for a particular branch and still pay for every branch of the rest. -/
theorem Cut.retain (p : Cut t x a) (f g : Tree → Tree → ℝ)
    (h : ∀ y b c, Cut c x b → g y b ≤ f y c) :
    f x a + marked g a ≤ marked f t := by
  induction t generalizing a f g with
  | tip => simp [Cut,cuts] at p
  | put d e _ ih =>
    rw [marked_put]
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨u,k,rfl⟩
    · exact add_le_add le_rfl (marked_mono fun y b _ => h y b _ (front _ _))
    rw [marked_put]
    have w := ih k (fun y b => f y (put d b)) (fun y b => g y (put d b))
      (fun y b c z => h y _ _ (z.behind d))
    rw [← add_assoc, add_comm (f x _), add_assoc]
    exact add_le_add (h d u e k) w

end Variation.Tree

namespace Variation
open Variation.Tree

theorem both_pos (t u : Tree) {f : Tree → Tree → Tree → Tree → ℝ}
    (h : ∀ x y a b, Cut t x a → Cut u y b → 0 ≤ f x y a b) :
    0 ≤ both f t u :=
  marked_nonneg fun x a hx => marked_nonneg fun y b hy => h x y a b hx hy

theorem both_mono {t u : Tree} {f g : Tree → Tree → Tree → Tree → ℝ}
    (h : ∀ x y a b, Cut t x a → Cut u y b → f x y a b ≤ g x y a b) :
    both f t u ≤ both g t u :=
  marked_mono fun x a hx => marked_mono fun y b hy => h x y a b hx hy

/-- After spending one row and one column, the remaining rectangle is
still available. The two unused strips have nonnegative costs. -/
theorem both_retain {t u x y a b : Tree} (p : Cut t x a) (q : Cut u y b)
    (f : Tree → Tree → Tree → Tree → ℝ) (h : ∀ i j r s, 0 ≤ f i j r s)
    (inc : ∀ i j r s v w, Cut v x r → Cut w y s → f i j r s ≤ f i j v w) :
    f x y a b + both f a b ≤ both f t u := by
  have h₁ : f x y a b ≤ marked (fun j s => f x j a s) u :=
    total.single (fun z _ => h x z.1 a z.2) q
  refine le_trans (add_le_add h₁ le_rfl) (p.retain
    (fun i v => marked (fun j s => f i j v s) u)
    (fun i r => marked (fun j s => f i j r s) b) ?_)
  intro i r v hv
  exact le_trans (le_add_of_nonneg_left (h i y v b))
    (q.retain (fun j w => f i j v w) (fun j s => f i j r s)
      (fun j s w hw => inc i j r s v w hv hw))

end Variation
