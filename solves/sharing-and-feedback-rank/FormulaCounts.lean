import Mathlib

/-! Numerical steps for the formula bounds. The factors count the
possible distinct masks below a root in a forest of paid gates. -/
namespace FormulaCounts

theorem split (m i j a b : ℕ) (hm : 1 ≤ m) (ha : a ≤ m ^ i) (hb : b ≤ m ^ j) :
    a + b ≤ 1 + m ^ (i+j) := by
  rw [pow_add]
  have hi : 1 ≤ m ^ i := one_le_pow₀ hm
  have hj : 1 ≤ m ^ j := one_le_pow₀ hm
  nlinarith

theorem binary (i j a b : ℕ) (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ j) :
    a + b ≤ 1 + 2 ^ (i+j) :=
  split 2 i j a b (by decide) ha hb

theorem ternary (i j a b : ℕ) (ha : a ≤ 3 ^ i) (hb : b ≤ 3 ^ j) :
    a + b + a*b ≤ 1 + 2*3 ^ (i+j) := by
  have ha' := split 3 i j a b (by decide) ha hb
  have hb' : a*b ≤ 3 ^ (i+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul ha hb
  omega

def cap (d e : ℕ) := 1 + d*(d+1)^e

theorem combine (d i j : ℕ) :
    cap d i * cap d j ≤ (d+1) * cap d (i+j) := by
  have h := split (d+1) i j ((d+1)^i) ((d+1)^j) (by omega) le_rfl le_rfl
  unfold cap
  rw [pow_add] at h ⊢
  nlinarith [Nat.mul_le_mul_left d h]

theorem forest (d e : ℕ) (xs : List ℕ) :
    cap d e * (xs.map (cap d)).prod ≤
       (d+1)^xs.length * cap d (e+xs.sum) := by
  induction xs generalizing e with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ← mul_assoc,
        ← add_assoc, pow_succ', mul_assoc (d+1) _ (cap d _)]
    calc
      _ ≤ (d+1) * cap d (e+x) * (xs.map (cap d)).prod :=
        Nat.mul_le_mul_right _ (combine d e x)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (ih (e+x))

theorem evaluate (d r b : ℕ) :
    (d+1)^r * cap d b = d*(d+1)^(r+b) + (d+1)^r := by
  unfold cap
  rw [pow_add]
  ring

#print axioms binary
#print axioms ternary
#print axioms forest
#print axioms evaluate

end FormulaCounts
