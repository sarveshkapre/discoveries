module

public import FiveDigitCarries

@[expose] public section

namespace A369819

structure PrefixClose (odd : Bool) (h m e Q V U J : ℤ) : Prop where
  fourth : 0 ≤ 30*m-15*h ∧ 30*m-15*h ≤ 15
  fourth_units : |30*e-(if odd then -15 else 15)*h| ≤ 30
  fifth : |30*Q-20*h| ≤ 20
  fifth_third : |30*V-5*h| ≤ 25
  fifth_second : |30*U-5*h| ≤ 20
  fifth_units : |30*J-(if odd then 25 else 5)*h| ≤ 50

def candidateQ (h : ℤ) : ℤ := h/5-10
def candidateV (h : ℤ) : ℤ := 7*h/30-10
def candidateU (h : ℤ) : ℤ := 23*h/30-10
def candidateJ (odd : Bool) (h : ℤ) : ℤ := (if odd then 7 else 1)*h/30-10
def candidateP (h : ℤ) : ℤ := 8*h/15+1000

private theorem product_error {k x a b : ℤ} (ha : 0 ≤ a)
    (hk : |k| ≤ a) (hx : |x| ≤ b) : |k*x| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hk hx (abs_nonneg _) ha

private theorem error_q {h Q d0 d1 : ℤ} (hQ : |30*Q-20*h| ≤ 20)
    (h0 : -1 ≤ d0 ∧ d0 ≤ 2) (h1 : -3 ≤ d1 ∧ d1 ≤ 3) :
    |30*(candidateQ h-d0*Q+d1)-h*slopeQ d0| ≤ 5000 := by
  have hA := abs_le.mp (product_error (k := d0) (by decide : (0 : ℤ) ≤ 2) (show |d0| ≤ 2 by rw [abs_le]; omega) hQ)
  unfold candidateQ slopeQ
  apply abs_le.mpr
  constructor <;> nlinarith only [hA.1,hA.2,h1.1,h1.2,
    show 6*h-324 ≤ 30*(h/5-10) by omega, show 30*(h/5-10) ≤ 6*h-300 by omega]

private theorem error_v {h V m d0 d1 d2 : ℤ} (hV : |30*V-5*h| ≤ 25)
    (hm : |30*m-15*h| ≤ 15) (h0 : -1 ≤ d0 ∧ d0 ≤ 2)
    (h1 : -3 ≤ d1 ∧ d1 ≤ 3) (h2 : -5 ≤ d2 ∧ d2 ≤ 5) :
    |30*(candidateV h-d0*V-d1*m+d2)-h*slopeV d0 d1| ≤ 5000 := by
  have hA := abs_le.mp (product_error (k := d0) (by decide : (0 : ℤ) ≤ 2) (show |d0| ≤ 2 by rw [abs_le]; omega) hV)
  have hB := abs_le.mp (product_error (k := d1) (by decide : (0 : ℤ) ≤ 3) (show |d1| ≤ 3 by rw [abs_le]; omega) hm)
  unfold candidateV slopeV
  apply abs_le.mpr
  constructor <;> nlinarith only [hA.1,hA.2,hB.1,hB.2,h2.1,h2.2,
    show 7*h-329 ≤ 30*(7*h/30-10) by omega, show 30*(7*h/30-10) ≤ 7*h-300 by omega]

private theorem error_u {h U m d0 d1 d2 d3 : ℤ} (hU : |30*U-5*h| ≤ 20)
    (hm : |30*m-15*h| ≤ 15) (h0 : -1 ≤ d0 ∧ d0 ≤ 2)
    (h1 : -3 ≤ d1 ∧ d1 ≤ 3) (h3 : -7 ≤ d3 ∧ d3 ≤ 7) :
    |30*(candidateU h-d0*U-d1*m-d2*h+d3)-h*slopeU d0 d1 d2| ≤ 5000 := by
  have hA := abs_le.mp (product_error (k := d0) (by decide : (0 : ℤ) ≤ 2) (show |d0| ≤ 2 by rw [abs_le]; omega) hU)
  have hB := abs_le.mp (product_error (k := d1) (by decide : (0 : ℤ) ≤ 3) (show |d1| ≤ 3 by rw [abs_le]; omega) hm)
  unfold candidateU slopeU
  apply abs_le.mpr
  constructor <;> nlinarith only [hA.1,hA.2,hB.1,hB.2,h3.1,h3.2,
    show 23*h-329 ≤ 30*(23*h/30-10) by omega, show 30*(23*h/30-10) ≤ 23*h-300 by omega]

private theorem error_j (odd : Bool) {h a J e d0 d1 d2 d3 : ℤ}
    (ha : a = h+1) (hJ : |30*J-(if odd then 25 else 5)*h| ≤ 50)
    (he : |30*e-(if odd then -15 else 15)*h| ≤ 30) (h0 : -1 ≤ d0 ∧ d0 ≤ 2)
    (h1 : -3 ≤ d1 ∧ d1 ≤ 3) (h2 : -5 ≤ d2 ∧ d2 ≤ 5) (h3 : -7 ≤ d3 ∧ d3 ≤ 7) :
    |30*(candidateJ odd h-d0*J-d1*e-d2-d3*a)-h*slopeJ odd d0 d1 d3| ≤ 5000 := by
  have hA := abs_le.mp (product_error (k := d0) (by decide : (0 : ℤ) ≤ 2) (show |d0| ≤ 2 by rw [abs_le]; omega) hJ)
  have hB := abs_le.mp (product_error (k := d1) (by decide : (0 : ℤ) ≤ 3) (show |d1| ≤ 3 by rw [abs_le]; omega) he)
  rw [ha]
  cases odd
  · simp only [Bool.false_eq_true, if_false] at hA hB
    simp only [candidateJ, slopeJ, Bool.false_eq_true, if_false, one_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [hA.1,hA.2,hB.1,hB.2,h2.1,h2.2,h3.1,h3.2,
      show h-329 ≤ 30*(h/30-10) by omega, show 30*(h/30-10) ≤ h-300 by omega]
  · simp only [if_true] at hA hB
    simp only [candidateJ, slopeJ, if_true]
    apply abs_le.mpr
    constructor <;> nlinarith only [hA.1,hA.2,hB.1,hB.2,h2.1,h2.2,h3.1,h3.2,
      show 7*h-329 ≤ 30*(7*h/30-10) by omega, show 30*(7*h/30-10) ≤ 7*h-300 by omega]

private theorem neg_sums {h q v u j : ℤ} (hb : mass (-q) (-v) (-u) (-j) < h) :
    -v-u < h ∧ -q-u-j < h ∧ -u-j < h ∧ -q-v-j < h := by
  unfold mass at hb
  have pq := le_max_left (-q) 0
  have pv := le_max_left (-v) 0
  have pu := le_max_left (-u) 0
  have pj := le_max_left (-j) 0
  have zq := le_max_right (-q) 0
  have zv := le_max_right (-v) 0
  have zu := le_max_right (-u) 0
  have zj := le_max_right (-j) 0
  omega

/-- The candidate budgets are inconsistent for every permitted carry vector. -/
theorem no_candidate_carry (odd : Bool) {h a m e Q V U J d0 d1 d2 d3 : ℤ}
    (hh : 20000 ≤ h) (ha : a = h+1) (hc : PrefixClose odd h m e Q V U J)
    (h0 : -1 ≤ d0 ∧ d0 ≤ 2) (h1 : -3 ≤ d1 ∧ d1 ≤ 3)
    (h2 : -5 ≤ d2 ∧ d2 ≤ 5) (h3 : -7 ≤ d3 ∧ d3 ≤ 7) :
    let q := candidateQ h-d0*Q+d1
    let v := candidateV h-d0*V-d1*m+d2
    let u := candidateU h-d0*U-d1*m-d2*h+d3
    let j := candidateJ odd h-d0*J-d1*e-d2-d3*a
    ¬ (candidateP h+d0+mass q v u j ≤ h ∧ mass (-q) (-v) (-u) (-j) < h) := by
  dsimp only
  rintro ⟨hp,hn⟩
  have hm := hc.fourth
  have hma : |30*m-15*h| ≤ 15 := abs_le.mpr (by omega)
  have HE := exclude_nonexceptional odd hh (show 16*h+29970 ≤ 30*candidateP h by unfold candidateP; omega)
    h0 h1 h2 h3 (error_q hc.fifth h0 h1) (error_v hc.fifth_third hma h0 h1 h2)
      (error_u hc.fifth_second hma h0 h1 h3) (error_j odd ha hc.fifth_units hc.fourth_units h0 h1 h2 h3)
        hp hn
  have hm' := hc.fourth
  have hQ := abs_le.mp hc.fifth
  have hV := abs_le.mp hc.fifth_third
  have hU := abs_le.mp hc.fifth_second
  have hJ := abs_le.mp hc.fifth_units
  have he := abs_le.mp hc.fourth_units
  obtain ⟨hvu,hquj,huj,hqvj⟩ := neg_sums hn
  cases odd
  · simp only [exceptional, Bool.false_eq_true, if_false] at HE hJ he
    rcases HE with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · simp [candidateV,candidateU] at hvu
      omega
    · simp [candidateQ,candidateU,candidateJ] at hquj
      omega
  · simp only [exceptional, if_true] at HE hJ he
    rcases HE with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · simp [candidateV,candidateU] at hvu
      omega
    · simp [candidateU,candidateJ] at huj
      omega
    · simp [candidateQ,candidateV,candidateJ] at hqvj
      omega

end A369819

#print axioms A369819.no_candidate_carry
