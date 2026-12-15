import Mathlib

/-! Two missing positions in an abelian group. We work with indicators
    in the rational group ring, with X^g written as atom g. -/
namespace SmallDefect
noncomputable section
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]

abbrev R (G : Type*) [AddCommGroup G] := AddMonoidAlgebra ℚ G
def atom (i : G) : R G := single i 1

theorem prod (i j : G) : atom i * atom j = atom (i+j) := by
  simp [atom, single_mul_single]

theorem unit0 : atom (0 : G) = 1 := by
  rw [atom, AddMonoidAlgebra.one_def]

/-- Once the translates of a vector by the two holes sum to zero, their
    difference acts by minus one. Odd order forces the vector to vanish. -/
theorem odd_cancel (a b : G) {n : ℕ} (odd : Odd n) (order : n • (b-a) = 0)
    {z : R G} (h : (atom a + atom b)*z = 0) : z = 0 := by
  have t := congrArg (fun u => atom (-a) * u) h
  rw [← mul_assoc, mul_add, prod, prod, neg_add_cancel, unit0, one_add_mul, mul_zero,
    add_comm (-a) b, ← sub_eq_add_neg] at t
  have eq : atom (b-a) * z = -z := by
    exact eq_neg_of_add_eq_zero_right t
  have each (j : ℕ) : atom (b-a)^j * z = (-1 : R G)^j * z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, eq, mul_neg, ih, pow_succ (-1 : R G), mul_neg_one, neg_mul]
  have final := each n
  have ord : atom (b-a)^n = 1 := by
    rw [atom, single_pow, order, one_pow, AddMonoidAlgebra.one_def]
  rw [ord, odd.neg_one_pow, one_mul, neg_one_mul] at final
  have zero : (2 : R G) * z = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact final
  have hu := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map
    (singleZeroRingHom (M := G))
  rw [map_ofNat] at hu
  exact hu.mul_left_cancel (by rw [zero, mul_zero])

theorem hole_symmetry (a b c d : G) (ne : a ≠ b)
    (h : (atom a + atom b)*(atom (-a) + atom (-b)) =
         (atom c + atom d)*(atom (-c) + atom (-d))) :
    ∃ g, atom c + atom d = atom g * (atom a + atom b) := by
  classical
  have hd : a - b = c - d ∨ a - b = d - c := by
    by_contra! hf
    simp only [add_mul, mul_add, prod, ← sub_eq_add_neg, sub_self] at h
    have e := congrArg (fun x : R G => x.coeff (a-b)) h
    simp only [atom, coeff_add, coeff_single, Finsupp.add_apply] at e
    have h₁ : 0 ≠ a - b := Ne.symm (sub_ne_zero.mpr ne)
    simp only [Finsupp.single_apply, h₁, Ne.symm hf.1, Ne.symm hf.2, ↓reduceIte] at e
    split at e <;> norm_num at e
  rcases hd with e|e
  · refine ⟨d-b, ?_⟩
    rw [mul_add, prod, prod, sub_add_cancel, show d-b+a=c by rw [show d-b+a = a-b+d by abel, e, sub_add_cancel]]
  · refine ⟨c-b, ?_⟩
    have z : c-b+a=d := by rw [show c-b+a = a-b+c by abel, e, sub_add_cancel]
    rw [mul_add, prod, prod, sub_add_cancel, z, add_comm]

/-- Interpret S' and T' as the reflected indicators and J as the
    all-ones sum. The four product equalities describe the holes of the
    two packings and their reflections. -/
theorem two_holes {S S' T T' J : R G} {a b c d : G} (ne : a ≠ b)
    (uniform : ∀ g : G, atom g * J = J)
    (balance : J * T = J * T')
    (original : J - S*T = atom a + atom b)
    (reflected : J - S'*T' = atom (-a) + atom (-b))
    (other : J - S*T' = atom c + atom d)
    (mirror : J - S'*T = atom (-c) + atom (-d))
    {n : ℕ} (odd : Odd n) (order : n • (b-a) = 0) :
    ∃ g, T' = atom g * T := by
  have ha : (atom a + atom b)*(atom (-a) + atom (-b)) =
            (atom c + atom d)*(atom (-c) + atom (-d)) := by
    rw [← original, ← reflected, ← other, ← mirror]
    linear_combination (S' - S) * balance
  obtain ⟨g,hg⟩ := hole_symmetry a b c d ne ha
  rw [← original, ← other, mul_sub, uniform] at hg
  have hs : S * T' = atom g * (S*T) := sub_right_inj.mp hg
  have step : S * (T' - atom g * T) = 0 := by
    rw [mul_sub, hs]
    ring
  have unif : J * (T' - atom g * T) = 0 := by
    rw [mul_sub, ← balance, ← mul_assoc J (atom g), mul_comm J (atom g), uniform, sub_self]
  refine ⟨g, sub_eq_zero.mp ?_⟩
  apply odd_cancel a b odd order
  rw [← original, sub_mul, unif, mul_comm S T, mul_assoc, step, mul_zero, sub_zero]

#print axioms two_holes
#print axioms odd_cancel
#print axioms hole_symmetry

end
end SmallDefect
