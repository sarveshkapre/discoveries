module

public import RadixBounds
public import UpperGreedy
public import Quartic

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

private theorem greedy_length (h k : ℕ) : (A369818.greedy h k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [A369818.greedy]; simp [ih]

theorem greedy_take (h : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    (A369818.greedy h l).take k = A369818.greedy h k := by
  induction l with
  | zero =>
    have hz : k = 0 := by omega
    subst k
    rfl
  | succ l ih =>
    by_cases he : k = l+1
    · subst k
      exact List.take_of_length_le (by rw [greedy_length])
    · have hkl' : k ≤ l := by omega
      rw [A369818.greedy, List.take_append_of_le_length (by rw [greedy_length]; exact hkl')]
      exact ih hkl'

private theorem upper_row (odd : Bool) {h a c d G : ℕ} {m e Q V U J : ℤ}
    (hh : 20000 ≤ h) (hlist : A369818.greedy h 6 = [0,1,a,c,d,G])
    (ha : (a:ℤ) = (h:ℤ)+1) (hc : (c:ℤ) = (h:ℤ)*a+1)
    (hd : (d:ℤ) = m*c+m*a+e) (hG : (G:ℤ) = Q*d+V*c+U*a+J)
    (hp : PrefixClose odd h m e Q V U J) :
    (g h 6 : ℤ) < (candidateP h+1)*(g h 5 : ℤ) := by
  have h2 : g h 2 = a := by
    rw [← greedy_getLastD_eq, ← greedy_take h (show 3 ≤ 6 by decide), hlist]
    rfl
  have h3 : g h 3 = c := by
    rw [← greedy_getLastD_eq, ← greedy_take h (show 4 ≤ 6 by decide), hlist]
    rfl
  have h4 : g h 4 = d := by
    rw [← greedy_getLastD_eq, ← greedy_take h (show 5 ≤ 6 by decide), hlist]
    rfl
  have h5 : g h 5 = G := by rw [← greedy_getLastD_eq, hlist]; rfl
  obtain ⟨hr,ht⟩ := radices_of_close odd (by exact_mod_cast hh) ha hc hd hG hp
  rw [h5]
  exact upper_of_radices odd hh (by rw [h2]) (by rw [h3]) (by rw [h4]) (by rw [h5]) hr hp ht

/-- Every sufficiently large greedy B_h list admits the six-positive-term extension
    before the mixed-radix block with quotient floor(8h/15)+1001. -/
theorem sixth_upper (h : ℕ) (hh : 20000 ≤ h) :
    (g h 6 : ℤ) < (((8*(h:ℤ))/15)+1001)*(g h 5 : ℤ) := by
  change (g h 6 : ℤ) < (candidateP h+1)*(g h 5 : ℤ)
  let n := h/6-2
  have split : h = 6*n+12+(h%6) := by dsimp [n]; omega
  have cases : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega
  rcases cases with r | r | r | r | r | r
  · have hrow : h = 6*n+12 := by omega
    rw [hrow] at hh ⊢
    apply upper_row false (m := 3*n+6) (e := 3*n+7) (Q := 4*n+8)
      (V := n+2) (U := n+2) (J := n+3) hh (A369818.fifth_0 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)
  · have hrow : h = 6*n+13 := by omega
    rw [hrow] at hh ⊢
    apply upper_row true (m := 3*n+7) (e := -(3*n+7)) (Q := 4*n+8)
      (V := n+3) (U := n+2) (J := 5*n+12) hh (A369818.fifth_1 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)
  · have hrow : h = 6*n+14 := by omega
    rw [hrow] at hh ⊢
    apply upper_row false (m := 3*n+7) (e := 3*n+8) (Q := 4*n+9)
      (V := n+3) (U := n+2) (J := n+3) hh (A369818.fifth_2 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)
  · have hrow : h = 6*n+15 := by omega
    rw [hrow] at hh ⊢
    apply upper_row true (m := 3*n+8) (e := -(3*n+8)) (Q := 4*n+10)
      (V := n+2) (U := n+3) (J := 5*n+13) hh (A369818.fifth_3 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)
  · have hrow : h = 6*n+16 := by omega
    rw [hrow] at hh ⊢
    apply upper_row false (m := 3*n+8) (e := 3*n+9) (Q := 4*n+11)
      (V := n+2) (U := n+3) (J := n+4) hh (A369818.fifth_4 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)
  · have hrow : h = 6*n+17 := by omega
    rw [hrow] at hh ⊢
    apply upper_row true (m := 3*n+9) (e := -(3*n+9)) (Q := 4*n+11)
      (V := n+3) (U := n+3) (J := 5*n+15) hh (A369818.fifth_5 n)
    all_goals first | (constructor <;> push_cast <;> norm_num [abs_le] <;> omega) | (push_cast; ring)

/-- An explicit upper error term at the leading coefficient 8/45. -/
theorem sixth_upper_polynomial (h : ℕ) (hh : 20000 ≤ h) :
    45*(g h 6 : ℤ) ≤ 8*(h:ℤ)^5+20000*(h:ℤ)^4 := by
  let H : ℤ := h
  have hlarge : 20000 ≤ H := by
    change (20000 : ℤ) ≤ (h : ℤ)
    exact_mod_cast hh
  have h0 : 0 ≤ H := by omega
  have h1 : 1 ≤ H := by omega
  have h12 : H ≤ H^2 := by
    have hs := mul_le_mul_of_nonneg_right h1 h0
    simpa [pow_two] using hs
  have h23 : H^2 ≤ H^3 := by
    have hs := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 2)
    simpa [pow_succ' H 2] using hs
  have h34 : 1 ≤ H^3 := h1.trans (h12.trans h23)
  have he := A369818.source_formula h (show 1 ≤ h by omega)
  have he' : 6*(g h 5 : ℤ) = (A369818.sourceNumerator h : ℤ) := by
    rw [← greedy_getLastD_eq]
    exact_mod_cast he
  have hfifth : 6*(g h 5 : ℤ) ≤ 2*H^4+35*H^3 := by
    rw [he']
    have hn : h ≠ 4 := by omega
    have hr : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega
    rcases hr with r | r | r | r | r | r <;>
      simp only [A369818.sourceNumerator,if_neg hn,r] <;> push_cast <;>
      change 2*H^4+_ ≤ 2*H^4+35*H^3 <;>
      linarith only [h12,h23,h34]
  let P := 8*H/15+1001
  have hP : 15*P ≤ 8*H+15015 := by dsimp [P]; omega
  have hG : 0 ≤ (g h 5 : ℤ) := by positivity
  have hu : (g h 6 : ℤ) < P*(g h 5 : ℤ) := sixth_upper h hh
  have h90 : 90*(g h 6 : ℤ) ≤ 16*H^5+40000*H^4 := calc
    _ ≤ (15*P)*(6*(g h 5 : ℤ)) := by nlinarith only [hu.le]
    _ ≤ (8*H+15015)*(6*(g h 5 : ℤ)) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ (8*H+15015)*(2*H^4+35*H^3) :=
      mul_le_mul_of_nonneg_left hfifth (by positivity)
    _ = 16*H^5+30310*H^4+525525*H^3 := by ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right (show 525525 ≤ 9690*H by omega) (pow_nonneg h0 3)
      nlinarith only [hm]
  change 45*(g h 6 : ℤ) ≤ 8*H^5+20000*H^4
  linarith only [h90]

end A369819

#print axioms A369819.sixth_upper
#print axioms A369819.sixth_upper_polynomial
