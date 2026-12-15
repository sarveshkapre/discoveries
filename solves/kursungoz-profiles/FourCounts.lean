import Mathlib

/-! We work in integers with coefficients multiplied by twelve. -/
namespace Four

def raw (d z n : ℤ) : ℤ :=
  6*(n+1)*(z+2)*(z+1) - 3*d*(2*z+3)*n*(n+1) + d^2*n*(n+1)*(2*n+1)

def cnt (d z : ℤ) : ℤ := raw d z (max (-1) (z/d))

theorem difference (d z n : ℤ) :
    raw d z n - raw d z (n-1) = 6*(z-d*n+2)*(z-d*n+1) := by
  unfold raw
  ring

theorem base (d z : ℤ) : raw d z (-1) = 0 := by unfold raw; ring

theorem empty (d z : ℤ) (hd : 0 < d) (hz : z < 0) : cnt d z = 0 := by
  have : z / d < 0 := (Int.ediv_lt_iff_lt_mul hd).mpr (by simpa using hz)
  unfold cnt
  rw [max_eq_left (by omega),base]

def early (m k : ℤ) : ℤ :=
  6*(m+1)*(k+2)*(k+1) - (cnt 1 (k-1) + cnt 1 (k-2) + cnt 1 (k-3)) +
  (cnt 2 (k-3) + cnt 2 (k-4) + cnt 2 (k-5)) - cnt 3 (k-6)

def back (m j : ℤ) : ℤ :=
  cnt 3 j - (cnt 2 (j-m-1) + cnt 2 (j-m-2) + cnt 2 (j-m-3))

def strict (f : ℤ → ℤ) (i : ℤ) : Prop :=
  0 < f i ^ 2 - f (i-1)*f (i+1)

lemma middle (k m : ℤ) (hm : 1 ≤ m)
    (hu : 2*k ≤ 3*m+5) :
    (m+1) - (3*m+2) + ((k-3)/2+1) + ((k-4)/2+1) +
      ((k-5)/2+1) - (k/3-1) < 0 := by
  have h₀ : (k-3)/2 + (k-4)/2 ≤ k-4 := by omega
  have h₁ : 2*((k-3)/2+1+((k-4)/2+1)+((k-5)/2+1)) ≤ 3*k-7 := by omega
  have h₂ : k-5 ≤ 3*(k/3-1) := by omega
  linarith only [h₁,h₂,hu,hm]

lemma strict_arc (a b c : ℤ) (ha : 0 < a) (h : c-2*b+a < 0) :
    0 < b^2 - a*c := by
  nlinarith [sq_nonneg (b-a),mul_neg_of_pos_of_neg ha h]

#print axioms difference
#print axioms empty
#print axioms middle
#print axioms strict_arc
end Four
