import Variation.Increment

/-!
# Moment recurrence with no assumption on the optimizer

The selected pairs are dependent. We first pay for every possible
pair and only then average, using the marked branch identity. The
mixed term splits into two independent expectations.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

def moment (f : Tree → Tree → ℝ) (p n m : ℕ) := pair n m (fun t u => (f t u)^p)

def charge (q : ℕ) (x y a b : Tree) :=
  2 * R x y ^ (q+1) + mix q * R x y * (R a b)^q

theorem charge_nonneg (q : ℕ) (x y a b : Tree) : 0 ≤ charge q x y a b :=
  add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (R_nonneg x y) _))
    (mul_nonneg (mul_nonneg (mix_nonneg q) (R_nonneg x y)) (pow_nonneg (R_nonneg a b) _))

theorem charge_inc {x y a b t u : Tree} (q : ℕ) (i j : Tree) (v : Cut t x a) (w : Cut u y b) :
    charge q i j a b ≤ charge q i j t u :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_nonneg a b) (R_more v w) _)
    (mul_nonneg (mix_nonneg _) (R_nonneg _ _)))

theorem Match.paid {t u : Tree} {k : ℕ} (h : Match t u k) (q : ℕ) :
    (k:ℝ)^(q+1) ≤ 1 + both (charge q) t u := by
  induction h with
  | root t u =>
    rw [Nat.cast_one, one_pow]
    exact le_add_of_nonneg_right (both_pos _ _ fun _ _ _ _ _ _ => charge_nonneg _ _ _ _ _)
  | @join t u x y a b i j p v s r _ ih =>
    have x₁ : (i:ℝ) ≤ R x y := Nat.cast_le.mpr s.le
    have x₂ : (j:ℝ) ≤ R a b := Nat.cast_le.mpr r.le
    have h₁ : 2 * (i:ℝ)^(q+1) + mix q*i*(j:ℝ)^q ≤ charge q x y a b :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) x₁ _) (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left x₁ (mix_nonneg _))
          (pow_le_pow_left₀ (by positivity) x₂ _) (by positivity)
          (mul_nonneg (mix_nonneg _) (R_nonneg _ _)))
    have d := both_retain p v (charge q) (charge_nonneg q)
      (fun _ _ _ _ _ _ l m => charge_inc q _ _ l m)
    rw [Nat.cast_add]
    exact (increment (Nat.cast_nonneg _) (Nat.cast_nonneg _) q).trans
      ((add_le_add ih h₁).trans (by rw [add_assoc,add_comm (both _ a b)]; exact add_le_add le_rfl d))

theorem cost_sum (q : ℕ) (t u : Tree) :
    both (charge q) t u =
      2 * both (fun x y _ _ => R x y ^ (q+1)) t u +
      mix q * both (fun x y a b => R x y * R a b ^ q) t u := by
  simp only [both,marked,charge, mul_assoc, total.add,total.mul]

/-- A one-step estimate entirely in terms of deterministic numbers. -/
theorem recurse {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (q : ℕ) :
    moment R (q+1) n m ≤
      1 + (2 * mass n (fun i => mass m (moment R (q+1) i)) +
        mix q * mass n (fun i => mass m (fun j => r i j * moment R q (n-i) (m-j)))) := by
  have u : moment R (q+1) n m ≤ pair n m (fun t u => 1 + both (charge q) t u) :=
    pair.mono fun t u _ _ => (optimal t u).paid q
  refine u.trans (le_of_eq ?_)
  simp_rw [cost_sum]
  rw [pair.add, pair.const hn hm, pair.add, pair.mul, pair.mul, cut_branches,
    cut_product n m R (fun a b => R a b ^ q)]
  rfl

/-- Lose a factor of at most two to remove one power. -/
theorem one_less {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) {D : ℝ} (hd : 0 < D)
    (h : moment R (q+1) n m ≤ D^(q+1)) : moment R q n m ≤ 2 * D^q := by
  have a : D * moment R q n m ≤ D^(q+1) + moment R (q+1) n m := by
    rw [moment, moment,← pair.mul,← pair.const hn hm (D^(q+1)),← pair.add]
    refine pair.mono fun t u _ _ => ?_
    rcases le_total (R t u) D with e | e
    · refine le_trans ?_ (le_add_of_nonneg_right (pow_nonneg (R_nonneg t u) _))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_nonneg t u) e q) hd.le
    · rw [pow_succ' (R t u)]
      exact (mul_le_mul_of_nonneg_right e (pow_nonneg (R_nonneg _ _) _)).trans
        (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_left _ hd
  rw [pow_succ] at a h
  linarith

end Variation
