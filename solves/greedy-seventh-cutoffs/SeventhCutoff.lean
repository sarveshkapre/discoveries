import SeventhOrder

open Polynomial
namespace Seventh

/-- The table interpreted as polynomials in the original variable h. -/
noncomputable def family (r : ℕ) : ℚ[X] :=
  let p := row r
  let x : ℚ[X] := (X - C (r : ℚ)) * C (1 / 300)
  C (p.a : ℚ) + x * (C (p.b : ℚ) + x * (C (p.c : ℚ) + x *
    (C (p.d : ℚ) + x * (C (p.e : ℚ) + x * (C (p.f : ℚ) + x * C (p.g : ℚ))))))

def represents (m b : ℕ) (f : ℕ → ℚ[X]) : Prop :=
  ∀ h : ℕ, b ≤ h → 0 < h → (f (h % m)).eval (h : ℚ) = (term h : ℚ)

theorem continuation (h : ℕ) :
    (family (h % 300)).eval (h : ℚ) = (raw h : ℚ) := by
  have d : ((h : ℚ) - ↑(h % 300)) * (1/300) = ↑(h / 300 : ℕ) := by
    have e : ((h % 300 : ℕ) : ℚ) + 300 * ↑(h / 300 : ℕ) = h := by
      exact_mod_cast Nat.mod_add_div h 300
    linarith
  simp only [family, eval_add, eval_mul, eval_sub, eval_C, eval_X, d, raw, Row.value,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem formula : represents 300 92 family := by
  intro h hh _
  simpa only [term, if_neg (not_lt.mpr hh)] using continuation h

/-- Every other eventual description must agree as a polynomial on every intersection. -/
theorem coincide {m b : ℕ} {f : ℕ → ℚ[X]} (hm : 0 < m) (rep : represents m b f)
    (s : ℕ) : f (s % m) = family (s % 300) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt x
  let y := s + 300 * (m * (k + b + 92))
  have t : k + b + 92 ≤ m * (k + b + 92) := by
    simpa using Nat.mul_le_mul_right (k+b+92) hm
  have hky : k ≤ y := by omega
  have y300 : y % 300 = s % 300 := by
    exact Nat.add_mul_mod_self_left _ _ _
  have ym : y % m = s % m := by
    dsimp [y]
    rw [mul_left_comm 300 m]
    exact Nat.add_mul_mod_self_left _ _ _
  refine ⟨(y : ℚ), ?_, hk.trans_le (by exact_mod_cast hky)⟩
  change (f (s % m)).eval (y : ℚ) = (family (s % 300)).eval (y : ℚ)
  rw [← ym, ← y300, rep y (by omega) (by omega), formula y (by omega) (by omega)]

theorem cutoff {m b : ℕ} {f : ℕ → ℚ[X]} (hm : 0 < m) (rep : represents m b f) :
    92 ≤ b := by
  by_contra! hb
  have a := rep 91 (by omega) (by decide)
  rw [coincide hm rep 91, continuation, boundary.1, boundary.2.1] at a
  norm_num at a

/-- Constant term in h, with denominator cleared. -/
def intercept (r : ℕ) : ℤ :=
  let p := row r
  let x := -(r : ℤ)
  p.a * 300^6 + x * (p.b * 300^5 + x * (p.c * 300^4 + x *
    (p.d * 300^3 + x * (p.e * 300^2 + x * (p.f * 300 + x * p.g)))))

theorem scaled (r : ℕ) : (intercept r : ℚ) = (family r).eval 0 * 300^6 := by
  simp only [family, intercept, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  push_cast
  ring

theorem same {i j : ℕ} (he : family i = family j) : intercept i = intercept j := by
  have v : (intercept i : ℚ) = intercept j := by rw [scaled, scaled, he]
  exact_mod_cast v

def pairTest (r : ℕ) : Bool :=
  decide (intercept 0 = intercept r → intercept 1 = intercept ((r + 1) % 300) → r = 0)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem pairTable : (List.range 300).all pairTest = true := by
  decide +kernel

theorem period {m b : ℕ} {f : ℕ → ℚ[X]} (hm : 0 < m) (rep : represents m b f) :
    300 ∣ m := by
  have t := List.all_eq_true.mp pairTable (m % 300) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [pairTest, decide_eq_true_eq] at t
  apply Nat.dvd_of_mod_eq_zero
  apply t
  · apply same
    have a := coincide hm rep 0
    have c := coincide hm rep m
    simp only [Nat.zero_mod, Nat.mod_self] at a c
    exact a.symm.trans c
  · apply same
    have a := coincide hm rep 1
    have c := coincide hm rep (m+1)
    rw [show (m+1) % m = 1 % m by simp,
        show (m+1) % 300 = (m % 300 + 1) % 300 by omega] at c
    exact a.symm.trans c

theorem optimal : represents 300 92 family ∧
    ∀ m b : ℕ, 0 < m → ∀ f : ℕ → ℚ[X], represents m b f → 92 ≤ b ∧ 300 ∣ m :=
  ⟨formula, fun _ _ hm _ h => ⟨cutoff hm h, period hm h⟩⟩

#print axioms Seventh.optimal

end Seventh
