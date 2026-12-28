import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

/-!
# The common recurrence of OEIS A176488 and A176489

We start at the cells and count the Eulerian row by descent fibers.
The three resulting sequences admit a common order-three relation.
Independence over rational functions rules out shorter recurrences.
-/

namespace BagulaRows

open Finset Polynomial

/-- Zero-based descents of a permutation on n + 1 letters. -/
def descents {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  #{i : Fin n | σ i.castSucc > σ i.succ}

/-- A008292(n + 1,k + 1). -/
def eulerian (n k : ℕ) : ℚ :=
  ∑ σ : Equiv.Perm (Fin (n + 1)) with descents σ = k, (1 : ℚ)

theorem eulerian_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), eulerian n k = (n + 1).factorial := by
  have h (σ : Equiv.Perm (Fin (n + 1))) (_ : σ ∈ univ) : descents σ ∈ range (n + 1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (card_filter_le _ _).trans (by simp)
  unfold eulerian
  rw [sum_fiberwise_of_maps_to h]
  simp [Fintype.card_perm]

def cell487 (n k : ℕ) : ℚ := n.choose k + eulerian n k - 1

def cell488 (n k : ℕ) : ℚ := eulerian n k + cell487 n k - 1

def cell489 (n k : ℕ) : ℚ := cell487 n k + cell488 n k - 1

def row (cell : ℕ → ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), cell n k

def mix (a b c : ℚ) (n : ℕ) : ℚ :=
  a * (n + 1).factorial + b * 2 ^ n + c * (n + 1 : ℚ)

private theorem binomial_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

theorem row488 : row cell488 = mix 2 1 (-2) := by
  funext n
  simp only [row, cell488, cell487, sum_sub_distrib, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, binomial_sum, eulerian_sum, mix, Nat.cast_add, Nat.cast_one]
  ring

theorem row489 : row cell489 = mix 3 2 (-4) := by
  funext n
  simp only [row, cell489, cell488, cell487, sum_sub_distrib, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, binomial_sum, eulerian_sum, mix, Nat.cast_add, Nat.cast_one]
  ring

/-- Mathar's relation with t = n, the rightmost row index. -/
def relation (t u v w y z : ℚ) : ℚ :=
  (-45 * t + 124) * u + (45 * t ^ 2 + 127 * t - 654) * v +
  (-206 * t ^ 2 + 227 * t + 708) * w + (303 * t ^ 2 - 869 * t + 458) * y -
  2 * (71 * t - 125) * (t - 2) * z

def Mathar (s : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → relation n (s n) (s (n - 1)) (s (n - 2)) (s (n - 3)) (s (n - 4)) = 0

theorem common (a b c : ℚ) : Mathar (mix a b c) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, Nat.add_sub_cancel]
  simp only [mix, relation, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, pow_succ]
  ring

theorem solution : Mathar (row cell488) ∧ Mathar (row cell489) := by
  rw [row488, row489]
  exact ⟨common _ _ _, common _ _ _⟩

/-- An order-three recurrence in the forward direction. -/
def Short (s : ℕ → ℚ) : Prop :=
  ∀ n : ℕ,
    let x : ℚ := n
    (-2) * (x + 1) * (x + 2) ^ 3 * s n +
    (3 * x ^ 4 + 21 * x ^ 3 + 48 * x ^ 2 + 40 * x + 8) * s (n + 1) -
    x * (x ^ 3 + 9 * x ^ 2 + 19 * x + 12) * s (n + 2) +
    x * (x + 1) ^ 2 * s (n + 3) = 0

theorem shorter (a b c : ℚ) : Short (mix a b c) := by
  intro n
  simp only [mix, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, pow_succ]
  ring

private noncomputable def shift (p : ℚ[X]) : ℚ[X] := p.comp (X + C 1)

private theorem shift_ne {p : ℚ[X]} (hp : p ≠ 0) : shift p ≠ 0 :=
  mt comp_X_add_C_eq_zero_iff.mp hp

private theorem shift_deg (p : ℚ[X]) : (shift p).natDegree = p.natDegree := by
  rw [shift, natDegree_comp, natDegree_X_add_C, mul_one]

private theorem shift_lc (p : ℚ[X]) : (shift p).leadingCoeff = p.leadingCoeff := by
  rw [shift, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide), leadingCoeff_X_add_C]
  simp

private theorem shift_eval (p : ℚ[X]) (n : ℕ) :
    (shift p).eval (n : ℚ) = p.eval ↑(n + 1) := by
  simp [shift, eval_comp]

private theorem vanish (p : ℚ[X]) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n →
      p.eval (n : ℚ) = 0) : p = 0 := by
  apply eq_zero_of_infinite_isRoot
  let f (i : ℕ) := ((N + i : ℕ) : ℚ)
  have hi : Function.Injective f := by
    intro i j e
    unfold f at e
    exact Nat.add_left_cancel (show N + i = N + j by exact_mod_cast e)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i, rfl⟩
  exact h _ (Nat.le_add_right N i)


/-- Shifting the factorial inserts a factor of degree one. The competing
term is shifted by a nonzero scalar. -/
private theorem degree_cancel {p q : ℚ[X]} {d : ℚ} (hq : q ≠ 0) (hd : d ≠ 0)
    (h : (X + C 2) * shift p * q - C d * p * shift q = 0) : p = 0 := by
  by_contra hp
  have hx : (X + C 2 : ℚ[X]) ≠ 0 :=
    fun e => by simpa [e] using (natDegree_X_add_C (2 : ℚ))
  have e := congrArg natDegree (sub_eq_zero.mp h)
  have hdc : C d ≠ 0 := C_ne_zero.mpr hd
  rw [natDegree_mul (mul_ne_zero hx (shift_ne hp)) hq, natDegree_mul hx (shift_ne hp),
    natDegree_mul (mul_ne_zero hdc hp) (shift_ne hq), natDegree_mul hdc hp,
    natDegree_X_add_C, natDegree_C, shift_deg, shift_deg] at e
  omega

private theorem coeff_cancel {p q : ℚ[X]} (hq : q ≠ 0)
    (h : C 2 * shift p * q - p * shift q = 0) : p = 0 := by
  have e := congrArg leadingCoeff (sub_eq_zero.mp h)
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
    shift_lc, shift_lc] at e
  have f : p.leadingCoeff * q.leadingCoeff = 0 := by linear_combination e
  exact leadingCoeff_eq_zero.mp
    ((mul_eq_zero.mp f).resolve_right (leadingCoeff_ne_zero.mpr hq))


private theorem factorial_step (n : ℕ) :
    ((n + 1 + 1).factorial : ℚ) = ((n : ℚ) + 2) * (n + 1).factorial := by
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_succ, Nat.cast_succ]
  ring

private theorem two_terms (p q : ℚ[X]) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) * (n + 1).factorial + q.eval (n : ℚ) * 2 ^ n = 0) :
    p = 0 ∧ q = 0 := by
  have hp : p = 0 := by
    by_cases hq : q = 0
    · subst q
      apply vanish _ N
      intro n hn
      have e := h n hn
      simpa [Nat.factorial_ne_zero] using e
    apply degree_cancel hq (by decide : (2 : ℚ) ≠ 0)
    apply vanish _ N
    intro n hn
    have hnz : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
    apply (mul_eq_zero.mp (show _ * ((n + 1).factorial : ℚ) = 0 from ?_)).resolve_right hnz
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, shift_eval]
    have e := h (n + 1) (by omega)
    rw [factorial_step, pow_succ] at e
    linear_combination q.eval (n : ℚ) * e - 2 * q.eval ↑(n + 1) * h n hn
  subst p
  refine ⟨rfl, vanish _ N ?_⟩
  intro n hn
  have e := h n hn
  simpa using e

/-- Clearing denominators, these three sequences are independent over ℚ(X).
An identity on any tail of natural indices suffices. -/
theorem independent (p q r : ℚ[X]) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n →
      p.eval (n : ℚ) * (n + 1).factorial + q.eval (n : ℚ) * 2 ^ n + r.eval (n : ℚ) = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨hp, hq⟩ := two_terms p q N (by simpa using h)
    exact ⟨hp, hq, rfl⟩
  have he := two_terms ((X + C 2) * shift p * r - C 1 * p * shift r)
    (C 2 * shift q * r - q * shift r) N (by
      intro n hn
      simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C, shift_eval]
      have e := h (n + 1) (by omega)
      rw [factorial_step, pow_succ] at e
      linear_combination r.eval (n : ℚ) * e - r.eval ↑(n + 1) * h n hn)
  have hp := degree_cancel hr one_ne_zero he.1
  have hq := coeff_cancel hr he.2
  subst p q
  exact ⟨rfl, rfl, vanish _ N (by simpa using h)⟩


/-- A recurrence on four consecutive entries, with polynomial coefficients.
Coefficients are evaluated at the first index. -/
def Law (s : ℕ → ℚ) (p q r d : ℚ[X]) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    p.eval (n : ℚ) * s n + q.eval (n : ℚ) * s (n + 1) +
    r.eval (n : ℚ) * s (n + 2) + d.eval (n : ℚ) * s (n + 3) = 0

section
variable {a b c : ℚ} {p q r d : ℚ[X]}

private theorem equations (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Law (mix a b c) p q r d) :
    p + (X + 2) * q + (X + 2) * (X + 3) * r + (X + 2) * (X + 3) * (X + 4) * d = 0 ∧
    p + 2 * q + 4 * r + 8 * d = 0 ∧
    (X + 1) * p + (X + 2) * q + (X + 3) * r + (X + 4) * d = 0 := by
  obtain ⟨N, hN⟩ := h
  have e := independent
    (C a * (p + (X + 2) * q + (X + 2) * (X + 3) * r + (X + 2) * (X + 3) * (X + 4) * d))
    (C b * (p + 2 * q + 4 * r + 8 * d))
    (C c * ((X + 1) * p + (X + 2) * q + (X + 3) * r + (X + 4) * d)) N (by
      intro n hn
      have f := hN n hn
      simp only [eval_mul, eval_add, eval_C, eval_X, eval_ofNat, eval_one]
      simp only [mix, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, pow_succ] at f ⊢
      linear_combination f)
  simpa [ha, hb, hc] using e

/-- The primitive forward coefficients. -/
noncomputable def first : ℚ[X] := -2 * (X + 1) * (X + 2) ^ 3
noncomputable def second : ℚ[X] := 3 * X ^ 4 + 21 * X ^ 3 + 48 * X ^ 2 + 40 * X + 8
noncomputable def third : ℚ[X] := -X * (X ^ 3 + 9 * X ^ 2 + 19 * X + 12)
noncomputable def last : ℚ[X] := X * (X + 1) ^ 2

private theorem coprime : IsCoprime last second := by
  have h : (15 * X ^ 3 + 75 * X ^ 2 + 72 * X - 40) * last +
      (1 - 5 * X ^ 2) * second = 8 := by
    unfold last second
    ring
  refine ⟨C (1 / 8) * (15 * X ^ 3 + 75 * X ^ 2 + 72 * X - 40),
    C (1 / 8) * (1 - 5 * X ^ 2), ?_⟩
  rw [mul_assoc, mul_assoc (C _), ← mul_add, h,
    show (8 : ℚ[X]) = C 8 from (map_ofNat C 8).symm, ← map_mul]
  norm_num

/-- Every eventual polynomial law on four consecutive terms is a polynomial
multiple of this one. In particular every last coefficient vanishes at zero. -/
theorem classify (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Law (mix a b c) p q r d ↔
    ∃ z : ℚ[X], p = first * z ∧ q = second * z ∧ r = third * z ∧ d = last * z := by
  constructor
  · intro h
    obtain ⟨e, f, g⟩ := equations ha hb hc h
    have hq : X * q + (3 * X + 1) * r + (7 * X + 4) * d = 0 := by
      linear_combination (X + 1) * f - g
    have hr : (X + 1) ^ 2 * r + (X ^ 3 + 9 * X ^ 2 + 19 * X + 12) * d = 0 := by
      linear_combination e - f - hq
    have hd : second * d = last * q := by
      unfold last second
      linear_combination (3 * X + 1) * hr - (X + 1) ^ 2 * hq
    obtain ⟨z, hz⟩ := coprime.dvd_of_dvd_mul_left (show last ∣ second * d from ⟨q, hd⟩)
    have hx : X + 1 ≠ (0 : ℚ[X]) := by
      intro eq
      simpa using congrArg (eval (0 : ℚ)) eq
    have qq : q = second * z := by
      apply mul_left_cancel₀ (show last ≠ 0 from mul_ne_zero X_ne_zero (pow_ne_zero _ hx))
      rw [← hd, hz]
      ring
    have rr : r = third * z := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      rw [hz] at hr
      unfold last at hr
      unfold third
      linear_combination hr
    refine ⟨z, ?_, qq, rr, hz⟩
    rw [qq, rr, hz] at f
    unfold first
    unfold second third last at f
    linear_combination f
  · rintro ⟨z, rfl, rfl, rfl, rfl⟩
    refine ⟨0, fun n _ => ?_⟩
    simp only [first, second, third, last, eval_mul, eval_add, eval_pow, eval_neg,
      eval_X, eval_ofNat, eval_one]
    have e := shorter a b c n
    dsimp only at e
    linear_combination z.eval (n : ℚ) * e

end


/-- Existence and exact order for the two source row sums. -/
def Exact (s : ℕ → ℚ) : Prop :=
  last ≠ 0 ∧ Law s first second third last ∧
    ∀ p q r : ℚ[X], Law s p q r 0 → p = 0 ∧ q = 0 ∧ r = 0

theorem exact_mix (a b c : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Exact (mix a b c) := by
  have hn : last ≠ 0 := by
    intro e
    have : last.eval 1 = (4 : ℚ) := by norm_num [last]
    rw [e, eval_zero] at this
    norm_num at this
  refine ⟨hn, (classify ha hb hc).mpr ⟨1, by simp⟩, ?_⟩
  intro p q r h
  obtain ⟨z, hp, hq, hr, hz⟩ := (classify ha hb hc).mp h
  have : z = 0 := (mul_eq_zero.mp hz.symm).resolve_left hn
  simp [hp, hq, hr, this]

theorem exact_order : Exact (row cell488) ∧ Exact (row cell489) := by
  rw [row488, row489]
  constructor <;> apply exact_mix <;> norm_num

end BagulaRows
