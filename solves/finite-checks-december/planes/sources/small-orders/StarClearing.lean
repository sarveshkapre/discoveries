import Std.Tactic

namespace PlaneApproximation

private theorem product_bound (a b n : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ n) : 4*a*b ≤ n*(a+b) := by
  have sq := Int.sq_nonneg (a-b)
  have m := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a+b by omega)
  grind

/-- Count bound for the union of r whole rows and s whole columns of an n-square
    d-regular relation. The two hypotheses on score follow from inclusion-exclusion
    and the size of its complement. -/
theorem full_star_union_nonpositive (n d r s score : Int)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrn : r ≤ n) (hsn : s ≤ n)
    (sparse : 8*d ≤ 3*n)
    (byRows : score ≤ -(n-2*d)*(r+s) + r*s)
    (byComplement : score ≤ -(n-2*d)*n + (n-r)*(n-s)) :
    score ≤ 0 := by
  have density : n ≤ 4*(n-2*d) := by omega
  by_cases small : r+s ≤ n
  · have prod := product_bound r s n hr hs small
    have scale := Int.mul_le_mul_of_nonneg_right density (show 0 ≤ r+s by omega)
    grind
  · have prod := product_bound (n-r) (n-s) n (by omega) (by omega) (by omega)
    have nn : 0 ≤ n := by omega
    have part := Int.mul_le_mul_of_nonneg_left (show (n-r)+(n-s) ≤ n by omega) nn
    have scale := Int.mul_le_mul_of_nonneg_right density nn
    grind

/-- R and C denote numbers of selected rows and columns. Common counts the hits in
    their intersection; Outside counts the hits outside their union. The two score
    identities follow by counting the union and its complement, respectively. -/
theorem clearing_from_counts (n d r s score common outside : Int)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrn : r ≤ n) (hsn : s ≤ n)
    (sparse : 8*d ≤ 3*n) (hc : 0 ≤ common) (ho : 0 ≤ outside)
    (unionCount : score = (2*d-n)*(r+s) + r*s - 2*common)
    (complementCount : score = (2*d-n)*n + (n-r)*(n-s) - 2*outside) :
    score ≤ 0 := by
  apply full_star_union_nonpositive n d r s score hr hs hrn hsn sparse <;> grind

#print axioms clearing_from_counts
end PlaneApproximation
