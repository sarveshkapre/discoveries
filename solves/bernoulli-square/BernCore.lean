import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! An integer certificate for a primorial-weighted Bernoulli sum.
Neither the choices of denominator and coefficients nor their generator
need to be trusted. The checker tests the triangular system over ℕ. -/
open Finset Nat
namespace PrimBern

def coeff (l : List ℕ) (k : ℕ) : ℕ := l[k]?.getD 0

def dot (n i c : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | t+1, x::xs => c*x + dot n (i+1) (c*(n-i)/(i+1)) t xs

lemma dot_eq (n t i : ℕ) (l : List ℕ) :
    dot n i (n.choose i) t l = ∑ j ∈ range t, n.choose (i+j) * coeff l j := by
  induction t generalizing i l with
  | zero => simp [dot]
  | succ t ih =>
    cases l with
    | nil => simp [dot, coeff]
    | cons x xs =>
      rw [dot, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i), ih,
          sum_range_succ', add_comm _ (n.choose _ * coeff _ 0)]
      simp [coeff, Nat.add_right_comm, Nat.add_assoc]

def validRow (D : ℕ) (l r : List ℕ) (i : ℕ) : Bool :=
  dot (i+1) 0 1 (i+1) l == D*(i+1) + dot (i+1) 0 1 (i+1) r

def block (D : ℕ) (l r : List ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => validRow D l r (lo+t) && block D l r lo t

lemma rows {D lo t : ℕ} {l r : List ℕ} (h : block D l r lo t = true) :
    ∀ i, lo ≤ i → i < lo+t → validRow D l r i = true := by
  induction t with
  | zero => intros; omega
  | succ t ih =>
    rw [block, Bool.and_eq_true] at h
    intro i hi hb
    by_cases he : i = lo+t
    · exact he.symm ▸ h.1
    exact ih h.2 i hi (by omega)

lemma row_linear {D i : ℕ} {l r : List ℕ} (h : validRow D l r i = true) :
    (∑ j ∈ range (i+1), ((i+1).choose j : ℚ) *
    ((D : ℚ) * bernoulli' j - (coeff l j - (coeff r j : ℚ)))) = 0 := by
  have sum_eq (x : List ℕ) :
      (dot (i+1) 0 1 (i+1) x : ℚ) =
      ∑ j ∈ range (i+1), ((i+1).choose j : ℚ) * coeff x j := by
    have ht := dot_eq (i+1) (i+1) 0 x
    simp only [Nat.choose_zero_right, zero_add] at ht
    rw [ht]
    push_cast
    rfl
  unfold validRow at h
  rw [beq_iff_eq] at h
  have hh := congrArg (fun x : ℕ => (x : ℚ)) h
  simp only [Nat.cast_add, Nat.cast_mul, sum_eq] at hh
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (D : ℚ), ← Finset.mul_sum,
      sum_bernoulli']
  push_cast at hh ⊢
  linear_combination -hh

theorem scaled {D N : ℕ} {l r : List ℕ}
    (h : ∀ i < N, validRow D l r i = true) (i : ℕ) (hi : i < N) :
    (D : ℚ) * (Polynomial.bernoulli i).eval 1 =
      coeff l i - (coeff r i : ℚ) := by
  rw [Polynomial.bernoulli_eval_one]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hh := row_linear (h i hi)
    rw [sum_range_succ, sum_eq_zero (fun j hj => by
      have hji := mem_range.mp hj
      rw [ih j hji (by omega), sub_self, mul_zero]), zero_add,
      Nat.choose_succ_self_right] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))

def factor (n : ℕ) : ℕ := if 2 ≤ n ∧ n.minFac = n then n else 1

lemma psucc (n : ℕ) : primorial (n+1) = primorial n * factor (n+1) := by
  simp only [primorial, prod_filter, prod_range_succ _ (n+1), factor, ← Nat.prime_def_minFac]

def pref : ℕ → ℕ
  | 0 => 1
  | n+1 => pref n * factor (n+1)

theorem pref_eq (n : ℕ) : pref n = primorial n := by
  induction n with
  | zero => simp [pref, primorial, prod_filter, Nat.prime_def_minFac]
  | succ n ih => rw [pref, ih, psucc]

def weighted (i p : ℕ) : ℕ → List ℕ → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | t+1,x::xs => p*x + weighted (i+1) (p*factor (i+1)) t xs

lemma weighted_eq (i t : ℕ) (l : List ℕ) :
    weighted i (primorial i) t l = ∑ j ∈ range t, primorial (i+j)*coeff l j := by
  induction t generalizing i l with
  | zero => simp [weighted]
  | succ t ih =>
    cases l with
    | nil => simp [weighted, coeff]
    | cons x xs =>
      rw [weighted, ← psucc, ih, sum_range_succ', add_comm _ (primorial _ * coeff _ 0)]
      simp [coeff, Nat.add_right_comm, Nat.add_assoc]

/-- The sum in OEIS A403966, with B₁(1)=+1/2. -/
noncomputable def value (N : ℕ) : ℚ :=
  primorial N * ∑ k ∈ range N, (primorial k : ℚ) * (Polynomial.bernoulli k).eval 1

theorem value_eq {D N : ℕ} {l r : List ℕ}
    (hp : pref N = D) (h : ∀ i < N, validRow D l r i = true) :
    value N = weighted 0 1 N l - (weighted 0 1 N r : ℚ) := by
  have w (x : List ℕ) : (weighted 0 1 N x : ℚ) =
      ∑ k ∈ range N, (primorial k : ℚ) * coeff x k := by
    have hw := weighted_eq 0 N x
    rw [show primorial 0 = 1 from (pref_eq 0).symm] at hw
    simp only [zero_add] at hw
    rw [hw]
    push_cast
    rfl
  rw [value, ← pref_eq, hp, Finset.mul_sum, w, w, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [mul_left_comm, scaled h k (mem_range.mp hk), mul_sub]

theorem kills {N q p : ℕ} (hp : 2 ≤ p)
    (h : value N = - (q : ℚ) * p^2) :
    ∃ z : ℤ, value N = z ∧ (p : ℤ)^2 ∣ z ∧ ¬ Squarefree z := by
  refine ⟨-(q : ℤ)*p^2, ?_, dvd_mul_left _ _, fun hs => ?_⟩
  · push_cast
    exact h
  have hu := hs p (by rw [← sq]; exact dvd_mul_left _ _)
  rw [Int.isUnit_iff] at hu
  omega

end PrimBern
