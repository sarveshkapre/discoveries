import LossComparison

/-! Build the comparison directly from cut minima. The common off term
is the increase outside a gate set. Truncation to s deletes those slots. -/
namespace LossComparison

variable {X S : Type}

structure CutForm (f : X → Int) (a : S → Int) (off : X → S → Int) : Prop where
  le : ∀ x s, f x ≤ a s + off x s
  hit : ∀ x, ∃ s, f x = a s + off x s

structure Projection (off : X → S → Int) (keep : X → S → X) : Prop where
  inside : ∀ x s, off (keep x s) s = 0
  removed : ∀ x s t, off x t ≤ off (keep x s) t + off x s

variable {p q : X → Int} {a b v : S → Int}
    {off : X → S → Int} {keep : X → S → X}

theorem delete_cost (hp : CutForm p a off) (pr : Projection off keep)
    (x : X) (s : S) : p x ≤ p (keep x s) + off x s := by
  obtain ⟨t,ht⟩ := hp.hit (keep x s)
  have h₁ := pr.removed x s t
  have h₂ := hp.le x t
  omega

theorem from_cuts (hp : CutForm p a off) (hq : CutForm q b off)
    (pr : Projection off keep)
    (upper : ∀ x s, p (keep x s) ≤ v s)
    (attained : ∀ s, ∃ x, p (keep x s) = v s) : Envelope p q b v off := by
  refine ⟨hq.le,hq.hit,?_,?_⟩
  · intro x s
    have h := delete_cost hp pr x s
    have := upper x s
    omega
  · intro s
    obtain ⟨x,hx⟩ := attained s
    exact ⟨keep x s,pr.inside x s,by omega⟩

theorem price_le (n : Nat) (greedy trial : Nat → Nat)
    (h : ∀ i < n, greedy i ≤ trial i) :
    ((List.range n).map greedy).sum ≤ ((List.range n).map trial).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem price_limit (n B : Nat) (greedy trial : Nat → Nat)
    (h : ∀ i < n, greedy i ≤ trial i)
    (tooDear : B < ((List.range n).map greedy).sum) :
    B < ((List.range n).map trial).sum := by
  exact Nat.lt_of_lt_of_le tooDear (price_le n greedy trial h)

#print axioms from_cuts
#print axioms price_limit
end LossComparison
