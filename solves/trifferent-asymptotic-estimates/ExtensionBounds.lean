/- Arithmetic of vertex extension for the signed graph argument.
The local counting and conditioning steps are in the paper. -/
import Std

namespace TernaryExtensions

/-- Lower bound for the number of extensions, multiplied by 3^6.
There are i occupied single-edge neighbors and j occupied double-edge neighbors. -/
def scaled (i j : Nat) : Nat :=
  729 + 3 * (3^(6 - (j + i/2)) + 3^(6 - (j + (i+1)/2)))

def packD : Nat → Nat → Nat → Nat
  | 0, i, j => scaled i j
  | d+1, i, j => packD d i j + 6 * packD d i (j+1)

def pack : Nat → Nat → Nat → Nat
  | 0, d, i => packD d i 0
  | s+1, d, i => pack s d i + 6 * pack s d (i+1)

/-- Test X/Y > 9 (5/9)^((h+1)/2) on nonnegative arguments. -/
def improves (h X Y : Nat) : Prop := 81 * 5^(h+1) * Y^2 < 9^(h+1) * X^2
instance (h X Y : Nat) : Decidable (improves h X Y) := by
  unfold improves
  infer_instance

set_option maxHeartbeats 2000000 in
theorem ordinary_cases (s d : Nat) (b : s+2*d ≤ 6)
    (allow : s+2*d ≠ 2) (regular : d = 0 → s ≠ 3 ∧ s ≠ 4) :
    improves (s+2*d) (pack s d 0) (729 * 7^(s+d)) := by
  have cases :
      (s=0 ∧ d=0) ∨ (s=1 ∧ d=0) ∨ (s=1 ∧ d=1) ∨
      (s=2 ∧ d=1) ∨ (s=0 ∧ d=2) ∨
      (s=5 ∧ d=0) ∨ (s=3 ∧ d=1) ∨ (s=1 ∧ d=2) ∨
      (s=6 ∧ d=0) ∨ (s=4 ∧ d=1) ∨ (s=2 ∧ d=2) ∨ (s=0 ∧ d=3) := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> decide

/-- At a degree-four vertex with only single edges, one neighbor can
first be bounded by probability 5/6 instead of 6/7. -/
theorem four_single :
    improves 4 (pack 3 0 0 + 5 * pack 3 0 1) (729 * 6 * 7^3) := by decide

/-- In a fiber fixing all vertices except w and y, b counts choices
for nonzero y when w is zero, and m counts extensions with w nonzero. -/
theorem marginal_caps (m b : Nat) (h : m ≤ 6+4*b) :
    (4 ≤ b → 27*m ≤ 22*(m+b+1)) ∧
    (2 ≤ b → 17*m ≤ 14*(m+b+1)) ∧
    (1 ≤ b → 6*m ≤ 5*(m+b+1)) := by omega

theorem two_bound (T a b Z : Nat)
    (ha : 27*a ≤ 22*T) (hb : 27*b ≤ 22*T)
    (h : 7*T ≤ Z+2*(a+b)) : 101*T ≤ 27*Z := by omega

/-- T is the old count. The three marginal counts are a,b,c.
The events "first zero at position 2" and "first zero at position 3"
have counts u and v. All-occupied count q plus the first-zero counts
equals T. Z is the new count after adding the central vertex. -/
theorem three_bound (T a b c u v q Z : Nat)
    (ha : 17*a ≤ 14*T) (hb : 17*b ≤ 14*T) (hc : 17*c ≤ 14*T)
    (hu : 7*u + 6*b ≤ 6*T) (hv : 49*v + 36*c ≤ 36*T)
    (hq : q+u+v = a)
    (h : 21*T+4*q ≤ 3*Z+6*(a+b+c)) : 409*T ≤ 147*Z := by omega

theorem two_single : improves 2 101 27 := by decide
theorem three_single : improves 3 409 147 := by decide

theorem large_degree (h : Nat) (hh : 7 ≤ h) : improves h 1 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  clear hh
  induction n with
  | zero => decide
  | succ n ih =>
    unfold improves at ih ⊢
    simp only [Nat.one_pow,Nat.mul_one] at ih ⊢
    change 81 * 5^((7+n+1).succ) < 9^((7+n+1).succ)
    rw [Nat.pow_succ 5 (7+n+1),Nat.pow_succ 9 (7+n+1), ← Nat.mul_assoc]
    omega

theorem double_edge : 25^2 * 9^4 = 81^2 * 5^4 := by decide

#print axioms marginal_caps
#print axioms two_bound
#print axioms three_bound
#print axioms ordinary_cases
#print axioms four_single
#print axioms two_single
#print axioms three_single
#print axioms large_degree
#print axioms double_edge
end TernaryExtensions
