module

public import GridIncidence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic

public section
namespace LineFitting

/-- Unnormalized agreement. For randomized outputs w x y is the probability
of output y at x, extended by zero outside the grid. -/
def hits (s : Finset ℕ) (w : ℕ → ℕ → ℚ) (line : ℕ → ℕ) : ℚ :=
  ∑ x ∈ s, w x (line x)

/-- Against any predicted output at each input, some single constant loses
at most |s|−1 units of agreement. Choose its value at one input. -/
theorem constant_comparison (s : Finset ℕ) (hs : s.Nonempty)
    (w : ℕ → ℕ → ℚ) (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) (line : ℕ → ℕ) :
    ∃ c, hits s w line - hits s w (fun _ => c) ≤ (s.card : ℚ) - 1 := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨line i, ?_⟩
  unfold hits
  rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ hi]
  simp only [sub_self, add_zero]
  have h : (∑ x ∈ s.erase i, (w x (line x) - w x (line i))) ≤
      ∑ _x ∈ s.erase i, (1 : ℚ) := Finset.sum_le_sum fun x _ => by
        have := (hw x (line x)).2
        have := (hw x (line i)).1
        linarith
  have card := Finset.card_erase_add_one hi
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have eq : ((s.erase i).card : ℚ) + 1 = s.card := by exact_mod_cast card
  linarith

/-- Dividing by the number of evaluated inputs gives the uniform bound on
the improvement in agreement. A modular line is one possible prediction. -/
theorem normalized_gap_le (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty)
    (hgrid : s ⊆ Finset.range (n+1)) (w : ℕ → ℕ → ℚ)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) (line : ℕ → ℕ) :
    ∃ c, (hits s w line - hits s w (fun _ => c)) / s.card ≤ 1 - 1 / (n+1 : ℚ) := by
  obtain ⟨c, hc⟩ := constant_comparison s hs w hw line
  have pos : (0 : ℚ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have card : (s.card : ℚ) ≤ n+1 := by
    exact_mod_cast (show s.card ≤ n+1 by simpa using Finset.card_le_card hgrid)
  refine ⟨c, (div_le_div_of_nonneg_right hc pos.le).trans ?_⟩
  rw [sub_div, div_self (ne_of_gt pos)]
  linarith [one_div_le_one_div_of_le pos card]

/-- The decreasing output on the full grid has at most one integer hit,
attains one at the constant n, and has n+1 modular hits for p > n. -/
theorem decreasing_attains (n p : ℕ) (hp : n < p) :
    let s := Finset.range (n+1)
    let w := fun x y : ℕ => if x+y = n then (1 : ℚ) else 0
    (∀ a b : ℕ, hits s w (fun x => a*x+b) ≤ 1) ∧
    hits s w (fun _ => n) = 1 ∧
    hits s w (fun x => ((p-1)*x+n) % p) = n+1 := by
  dsimp only
  constructor
  · intro a b
    let good := (Finset.range (n+1)).filter fun x => x + (a*x+b) = n
    have atMost : good.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      have h : (1+a)*i = (1+a)*j := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1+a) h
    unfold hits
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast atMost
  constructor
  · unfold hits
    simp
  · unfold hits
    have per (x : ℕ) (hx : x ∈ Finset.range (n+1)) : ((p-1)*x+n) % p = n-x := by
      have hxn := Finset.mem_range.mp hx
      have e : (p-1)*x+n = n-x+x*p := by
        have h : p-1+1 = p := by omega
        have hm := congrArg (fun t : ℕ => t*x) h
        simp only [Nat.add_mul, Nat.one_mul] at hm
        rw [Nat.mul_comm x p]; omega
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    calc
      _ = ∑ _x ∈ Finset.range (n+1), (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxn := Finset.mem_range.mp hx
        simp [per x hx, show x + (n-x) = n by omega]
      _ = _ := by simp

#print axioms constant_comparison
#print axioms normalized_gap_le
#print axioms decreasing_attains
end LineFitting
