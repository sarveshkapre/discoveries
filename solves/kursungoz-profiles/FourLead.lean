import FourCounts

namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

lemma lead0 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+6)+x)) (6*v+6) := by
  have e0 : max (-1:ℤ) (((6*v+6)-1) / 1) = 6*v+5 := by omega
  have e1 : max (-1:ℤ) (((6*v+6)-2) / 1) = 6*v+4 := by omega
  have e2 : max (-1:ℤ) (((6*v+6)-3) / 1) = 6*v+3 := by omega
  have e3 : max (-1:ℤ) (((6*v+6)-3) / 2) = 3*v+1 := by omega
  have e4 : max (-1:ℤ) (((6*v+6)-4) / 2) = 3*v+1 := by omega
  have e5 : max (-1:ℤ) (((6*v+6)-5) / 2) = 3*v+0 := by omega
  have e6 : max (-1:ℤ) (((6*v+6)-6) / 3) = 2*v+0 := by omega
  have e7 : max (-1:ℤ) (((6*v+6)-1-1) / 1) = 6*v+4 := by omega
  have e8 : max (-1:ℤ) (((6*v+6)-1-2) / 1) = 6*v+3 := by omega
  have e9 : max (-1:ℤ) (((6*v+6)-1-3) / 1) = 6*v+2 := by omega
  have e10 : max (-1:ℤ) (((6*v+6)-1-3) / 2) = 3*v+1 := by omega
  have e11 : max (-1:ℤ) (((6*v+6)-1-4) / 2) = 3*v+0 := by omega
  have e12 : max (-1:ℤ) (((6*v+6)-1-5) / 2) = 3*v+0 := by omega
  have e13 : max (-1:ℤ) (((6*v+6)-1-6) / 3) = 2*v+(-1) := by omega
  have e14 : max (-1:ℤ) (((6*v+6)+1-1) / 1) = 6*v+6 := by omega
  have e15 : max (-1:ℤ) (((6*v+6)+1-2) / 1) = 6*v+5 := by omega
  have e16 : max (-1:ℤ) (((6*v+6)+1-3) / 1) = 6*v+4 := by omega
  have e17 : max (-1:ℤ) (((6*v+6)+1-3) / 2) = 3*v+2 := by omega
  have e18 : max (-1:ℤ) (((6*v+6)+1-4) / 2) = 3*v+1 := by omega
  have e19 : max (-1:ℤ) (((6*v+6)+1-5) / 2) = 3*v+1 := by omega
  have e20 : max (-1:ℤ) (((6*v+6)+1-6) / 3) = 2*v+0 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead0

lemma lead1 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+7)+x)) (6*v+7) := by
  have e0 : max (-1:ℤ) (((6*v+7)-1) / 1) = 6*v+6 := by omega
  have e1 : max (-1:ℤ) (((6*v+7)-2) / 1) = 6*v+5 := by omega
  have e2 : max (-1:ℤ) (((6*v+7)-3) / 1) = 6*v+4 := by omega
  have e3 : max (-1:ℤ) (((6*v+7)-3) / 2) = 3*v+2 := by omega
  have e4 : max (-1:ℤ) (((6*v+7)-4) / 2) = 3*v+1 := by omega
  have e5 : max (-1:ℤ) (((6*v+7)-5) / 2) = 3*v+1 := by omega
  have e6 : max (-1:ℤ) (((6*v+7)-6) / 3) = 2*v+0 := by omega
  have e7 : max (-1:ℤ) (((6*v+7)-1-1) / 1) = 6*v+5 := by omega
  have e8 : max (-1:ℤ) (((6*v+7)-1-2) / 1) = 6*v+4 := by omega
  have e9 : max (-1:ℤ) (((6*v+7)-1-3) / 1) = 6*v+3 := by omega
  have e10 : max (-1:ℤ) (((6*v+7)-1-3) / 2) = 3*v+1 := by omega
  have e11 : max (-1:ℤ) (((6*v+7)-1-4) / 2) = 3*v+1 := by omega
  have e12 : max (-1:ℤ) (((6*v+7)-1-5) / 2) = 3*v+0 := by omega
  have e13 : max (-1:ℤ) (((6*v+7)-1-6) / 3) = 2*v+0 := by omega
  have e14 : max (-1:ℤ) (((6*v+7)+1-1) / 1) = 6*v+7 := by omega
  have e15 : max (-1:ℤ) (((6*v+7)+1-2) / 1) = 6*v+6 := by omega
  have e16 : max (-1:ℤ) (((6*v+7)+1-3) / 1) = 6*v+5 := by omega
  have e17 : max (-1:ℤ) (((6*v+7)+1-3) / 2) = 3*v+2 := by omega
  have e18 : max (-1:ℤ) (((6*v+7)+1-4) / 2) = 3*v+2 := by omega
  have e19 : max (-1:ℤ) (((6*v+7)+1-5) / 2) = 3*v+1 := by omega
  have e20 : max (-1:ℤ) (((6*v+7)+1-6) / 3) = 2*v+0 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead1

lemma lead2 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+8)+x)) (6*v+8) := by
  have e0 : max (-1:ℤ) (((6*v+8)-1) / 1) = 6*v+7 := by omega
  have e1 : max (-1:ℤ) (((6*v+8)-2) / 1) = 6*v+6 := by omega
  have e2 : max (-1:ℤ) (((6*v+8)-3) / 1) = 6*v+5 := by omega
  have e3 : max (-1:ℤ) (((6*v+8)-3) / 2) = 3*v+2 := by omega
  have e4 : max (-1:ℤ) (((6*v+8)-4) / 2) = 3*v+2 := by omega
  have e5 : max (-1:ℤ) (((6*v+8)-5) / 2) = 3*v+1 := by omega
  have e6 : max (-1:ℤ) (((6*v+8)-6) / 3) = 2*v+0 := by omega
  have e7 : max (-1:ℤ) (((6*v+8)-1-1) / 1) = 6*v+6 := by omega
  have e8 : max (-1:ℤ) (((6*v+8)-1-2) / 1) = 6*v+5 := by omega
  have e9 : max (-1:ℤ) (((6*v+8)-1-3) / 1) = 6*v+4 := by omega
  have e10 : max (-1:ℤ) (((6*v+8)-1-3) / 2) = 3*v+2 := by omega
  have e11 : max (-1:ℤ) (((6*v+8)-1-4) / 2) = 3*v+1 := by omega
  have e12 : max (-1:ℤ) (((6*v+8)-1-5) / 2) = 3*v+1 := by omega
  have e13 : max (-1:ℤ) (((6*v+8)-1-6) / 3) = 2*v+0 := by omega
  have e14 : max (-1:ℤ) (((6*v+8)+1-1) / 1) = 6*v+8 := by omega
  have e15 : max (-1:ℤ) (((6*v+8)+1-2) / 1) = 6*v+7 := by omega
  have e16 : max (-1:ℤ) (((6*v+8)+1-3) / 1) = 6*v+6 := by omega
  have e17 : max (-1:ℤ) (((6*v+8)+1-3) / 2) = 3*v+3 := by omega
  have e18 : max (-1:ℤ) (((6*v+8)+1-4) / 2) = 3*v+2 := by omega
  have e19 : max (-1:ℤ) (((6*v+8)+1-5) / 2) = 3*v+2 := by omega
  have e20 : max (-1:ℤ) (((6*v+8)+1-6) / 3) = 2*v+1 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead2

lemma lead3 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+9)+x)) (6*v+9) := by
  have e0 : max (-1:ℤ) (((6*v+9)-1) / 1) = 6*v+8 := by omega
  have e1 : max (-1:ℤ) (((6*v+9)-2) / 1) = 6*v+7 := by omega
  have e2 : max (-1:ℤ) (((6*v+9)-3) / 1) = 6*v+6 := by omega
  have e3 : max (-1:ℤ) (((6*v+9)-3) / 2) = 3*v+3 := by omega
  have e4 : max (-1:ℤ) (((6*v+9)-4) / 2) = 3*v+2 := by omega
  have e5 : max (-1:ℤ) (((6*v+9)-5) / 2) = 3*v+2 := by omega
  have e6 : max (-1:ℤ) (((6*v+9)-6) / 3) = 2*v+1 := by omega
  have e7 : max (-1:ℤ) (((6*v+9)-1-1) / 1) = 6*v+7 := by omega
  have e8 : max (-1:ℤ) (((6*v+9)-1-2) / 1) = 6*v+6 := by omega
  have e9 : max (-1:ℤ) (((6*v+9)-1-3) / 1) = 6*v+5 := by omega
  have e10 : max (-1:ℤ) (((6*v+9)-1-3) / 2) = 3*v+2 := by omega
  have e11 : max (-1:ℤ) (((6*v+9)-1-4) / 2) = 3*v+2 := by omega
  have e12 : max (-1:ℤ) (((6*v+9)-1-5) / 2) = 3*v+1 := by omega
  have e13 : max (-1:ℤ) (((6*v+9)-1-6) / 3) = 2*v+0 := by omega
  have e14 : max (-1:ℤ) (((6*v+9)+1-1) / 1) = 6*v+9 := by omega
  have e15 : max (-1:ℤ) (((6*v+9)+1-2) / 1) = 6*v+8 := by omega
  have e16 : max (-1:ℤ) (((6*v+9)+1-3) / 1) = 6*v+7 := by omega
  have e17 : max (-1:ℤ) (((6*v+9)+1-3) / 2) = 3*v+3 := by omega
  have e18 : max (-1:ℤ) (((6*v+9)+1-4) / 2) = 3*v+3 := by omega
  have e19 : max (-1:ℤ) (((6*v+9)+1-5) / 2) = 3*v+2 := by omega
  have e20 : max (-1:ℤ) (((6*v+9)+1-6) / 3) = 2*v+1 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead3

lemma lead4 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+10)+x)) (6*v+10) := by
  have e0 : max (-1:ℤ) (((6*v+10)-1) / 1) = 6*v+9 := by omega
  have e1 : max (-1:ℤ) (((6*v+10)-2) / 1) = 6*v+8 := by omega
  have e2 : max (-1:ℤ) (((6*v+10)-3) / 1) = 6*v+7 := by omega
  have e3 : max (-1:ℤ) (((6*v+10)-3) / 2) = 3*v+3 := by omega
  have e4 : max (-1:ℤ) (((6*v+10)-4) / 2) = 3*v+3 := by omega
  have e5 : max (-1:ℤ) (((6*v+10)-5) / 2) = 3*v+2 := by omega
  have e6 : max (-1:ℤ) (((6*v+10)-6) / 3) = 2*v+1 := by omega
  have e7 : max (-1:ℤ) (((6*v+10)-1-1) / 1) = 6*v+8 := by omega
  have e8 : max (-1:ℤ) (((6*v+10)-1-2) / 1) = 6*v+7 := by omega
  have e9 : max (-1:ℤ) (((6*v+10)-1-3) / 1) = 6*v+6 := by omega
  have e10 : max (-1:ℤ) (((6*v+10)-1-3) / 2) = 3*v+3 := by omega
  have e11 : max (-1:ℤ) (((6*v+10)-1-4) / 2) = 3*v+2 := by omega
  have e12 : max (-1:ℤ) (((6*v+10)-1-5) / 2) = 3*v+2 := by omega
  have e13 : max (-1:ℤ) (((6*v+10)-1-6) / 3) = 2*v+1 := by omega
  have e14 : max (-1:ℤ) (((6*v+10)+1-1) / 1) = 6*v+10 := by omega
  have e15 : max (-1:ℤ) (((6*v+10)+1-2) / 1) = 6*v+9 := by omega
  have e16 : max (-1:ℤ) (((6*v+10)+1-3) / 1) = 6*v+8 := by omega
  have e17 : max (-1:ℤ) (((6*v+10)+1-3) / 2) = 3*v+4 := by omega
  have e18 : max (-1:ℤ) (((6*v+10)+1-4) / 2) = 3*v+3 := by omega
  have e19 : max (-1:ℤ) (((6*v+10)+1-5) / 2) = 3*v+3 := by omega
  have e20 : max (-1:ℤ) (((6*v+10)+1-6) / 3) = 2*v+1 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead4

lemma lead5 (v x : ℤ) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    strict (early ((6*v+11)+x)) (6*v+11) := by
  have e0 : max (-1:ℤ) (((6*v+11)-1) / 1) = 6*v+10 := by omega
  have e1 : max (-1:ℤ) (((6*v+11)-2) / 1) = 6*v+9 := by omega
  have e2 : max (-1:ℤ) (((6*v+11)-3) / 1) = 6*v+8 := by omega
  have e3 : max (-1:ℤ) (((6*v+11)-3) / 2) = 3*v+4 := by omega
  have e4 : max (-1:ℤ) (((6*v+11)-4) / 2) = 3*v+3 := by omega
  have e5 : max (-1:ℤ) (((6*v+11)-5) / 2) = 3*v+3 := by omega
  have e6 : max (-1:ℤ) (((6*v+11)-6) / 3) = 2*v+1 := by omega
  have e7 : max (-1:ℤ) (((6*v+11)-1-1) / 1) = 6*v+9 := by omega
  have e8 : max (-1:ℤ) (((6*v+11)-1-2) / 1) = 6*v+8 := by omega
  have e9 : max (-1:ℤ) (((6*v+11)-1-3) / 1) = 6*v+7 := by omega
  have e10 : max (-1:ℤ) (((6*v+11)-1-3) / 2) = 3*v+3 := by omega
  have e11 : max (-1:ℤ) (((6*v+11)-1-4) / 2) = 3*v+3 := by omega
  have e12 : max (-1:ℤ) (((6*v+11)-1-5) / 2) = 3*v+2 := by omega
  have e13 : max (-1:ℤ) (((6*v+11)-1-6) / 3) = 2*v+1 := by omega
  have e14 : max (-1:ℤ) (((6*v+11)+1-1) / 1) = 6*v+11 := by omega
  have e15 : max (-1:ℤ) (((6*v+11)+1-2) / 1) = 6*v+10 := by omega
  have e16 : max (-1:ℤ) (((6*v+11)+1-3) / 1) = 6*v+9 := by omega
  have e17 : max (-1:ℤ) (((6*v+11)+1-3) / 2) = 3*v+4 := by omega
  have e18 : max (-1:ℤ) (((6*v+11)+1-4) / 2) = 3*v+4 := by omega
  have e19 : max (-1:ℤ) (((6*v+11)+1-5) / 2) = 3*v+3 := by omega
  have e20 : max (-1:ℤ) (((6*v+11)+1-6) / 3) = 2*v+2 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms lead5

end Four
