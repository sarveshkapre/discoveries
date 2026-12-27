import Variation.High

/-!
# A linear relaxation along a downward path

If every vertex can collect a nonnegative reward, the best path
collects the root reward and at most one child's continuation.
The p-th power of that continuation is bounded by the sum of p-th
powers of the available continuations.
-/

noncomputable section
namespace Variation
open Variation.Tree

variable {α : Type*}

/-- A maximum with zero available even for an empty list. -/
def best (l : List α) (f : α → ℝ) := l.foldr (fun x v => max (f x) v) 0

theorem best_pos (l : List α) (f : α → ℝ) : 0 ≤ best l f := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)

theorem best_le {l : List α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ l, f x ≤ c) : best l f ≤ c := by
  induction l with
  | nil => exact hc
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem le_best {l : List α} {x : α} (f : α → ℝ) (hx : x ∈ l) : f x ≤ best l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | e
    · exact le_max_left _ _
    · exact (ih e).trans (le_max_right _ _)

theorem best_congr {l : List α} {f g : α → ℝ} (h : ∀ x ∈ l, f x = g x) :
    best l f = best l g :=
  le_antisymm (best_le (best_pos _ _) fun _ hx => (h _ hx).le.trans (le_best _ hx))
    (best_le (best_pos _ _) fun _ hx => (h _ hx).ge.trans (le_best _ hx))

theorem best_pow {l : List α} {f : α → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) {p : ℕ} (hp : 0 < p) :
    best l f ^ p ≤ total l (fun x => f x ^ p) := by
  induction l with
  | nil => simp [best, zero_pow hp.ne']
  | cons y l ih =>
    have v (x) (hx : x ∈ l) := h x (List.mem_cons_of_mem _ hx)
    rw [total.cons]
    change max (f y) (best l f) ^ p ≤ _
    rcases le_total (f y) (best l f) with w | w
    · rw [max_eq_right w]
      exact (ih v).trans (le_add_of_nonneg_left (pow_nonneg (h _ List.mem_cons_self) _))
    rw [max_eq_left w]
    exact le_add_of_nonneg_right (total.nonneg fun x hx => pow_nonneg (v x hx) _)

def traverse (f : Tree → ℝ) : ℕ → Tree → ℝ
  | 0, _ => 0
  | k+1, t => f t + best t.cuts (fun c => traverse f k c.1)

/-- Order steps suffice even on a path. -/
def walk (f : Tree → ℝ) (t : Tree) := traverse f t.order t

theorem enough (f : Tree → ℝ) {t : Tree} {k j : ℕ} (hk : t.order ≤ k) (hj : t.order ≤ j) :
    traverse f k t = traverse f j t := by
  induction k generalizing t j with
  | zero => have := t.pos; omega
  | succ k ih =>
    cases j with
    | zero => have := t.pos; omega
    | succ j =>
      rw [traverse,traverse]
      congr 1
      refine best_congr fun c hc => ?_
      have e := (show Cut t c.1 c.2 from hc).left
      exact ih (by omega) (by omega)

theorem walk_eq (f : Tree → ℝ) (t : Tree) :
    walk f t = f t + best t.cuts (fun c => walk f c.1) := by
  rw [walk,enough f le_rfl (Nat.le_succ t.order),traverse]
  congr 1
  exact best_congr fun c hc => enough f (show Cut t c.1 c.2 from hc).left.le le_rfl

theorem walk_start (f : Tree → ℝ) (t : Tree) : f t ≤ walk f t := by
  rw [walk_eq]
  exact le_add_of_nonneg_right (best_pos _ _)

theorem walk_next {t x a : Tree} (f : Tree → ℝ) (h : Cut t x a) :
    f t + walk f x ≤ walk f t := by
  rw [walk_eq f t]
  exact add_le_add le_rfl (le_best (fun c => walk f c.1) h)

def extend (f : Tree → Tree → ℝ) (t u : Tree) := walk (fun z => f z u) t

theorem extend_pow {f : Tree → Tree → ℝ} (hf : ∀ t u, 0 ≤ f t u) (t u : Tree)
    {p : ℕ} (hp : 0 < p) :
    extend f t u ^ p ≤ (1+2*(p:ℝ))^p * f t u ^ p +
      2 * marked (fun x _ => extend f x u ^ p) t := by
  unfold extend
  rw [walk_eq _ t]
  refine (two_parts hp (hf _ _) (best_pos _ _)).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact best_pow (fun v _ => (hf _ _).trans (walk_start (fun z => f z u) v.1)) hp

end Variation
