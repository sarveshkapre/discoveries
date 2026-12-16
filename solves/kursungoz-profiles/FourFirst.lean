import FourCounts

namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

lemma leadSmall1 (x : ℤ) (hx : 0 ≤ x) :
    strict (early ((1)+x)) (1) := by
  have e0 : max (-1:ℤ) (((1)-1) / 1) = 0 := by omega
  have e1 : max (-1:ℤ) (((1)-2) / 1) = (-1) := by omega
  have e2 : max (-1:ℤ) (((1)-3) / 1) = (-1) := by omega
  have e3 : max (-1:ℤ) (((1)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) (((1)-4) / 2) = (-1) := by omega
  have e5 : max (-1:ℤ) (((1)-5) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) (((1)-6) / 3) = (-1) := by omega
  have e7 : max (-1:ℤ) (((1)-1-1) / 1) = (-1) := by omega
  have e8 : max (-1:ℤ) (((1)-1-2) / 1) = (-1) := by omega
  have e9 : max (-1:ℤ) (((1)-1-3) / 1) = (-1) := by omega
  have e10 : max (-1:ℤ) (((1)-1-3) / 2) = (-1) := by omega
  have e11 : max (-1:ℤ) (((1)-1-4) / 2) = (-1) := by omega
  have e12 : max (-1:ℤ) (((1)-1-5) / 2) = (-1) := by omega
  have e13 : max (-1:ℤ) (((1)-1-6) / 3) = (-1) := by omega
  have e14 : max (-1:ℤ) (((1)+1-1) / 1) = 1 := by omega
  have e15 : max (-1:ℤ) (((1)+1-2) / 1) = 0 := by omega
  have e16 : max (-1:ℤ) (((1)+1-3) / 1) = (-1) := by omega
  have e17 : max (-1:ℤ) (((1)+1-3) / 2) = (-1) := by omega
  have e18 : max (-1:ℤ) (((1)+1-4) / 2) = (-1) := by omega
  have e19 : max (-1:ℤ) (((1)+1-5) / 2) = (-1) := by omega
  have e20 : max (-1:ℤ) (((1)+1-6) / 3) = (-1) := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms leadSmall1

lemma leadSmall2 (x : ℤ) (hx : 0 ≤ x) :
    strict (early ((2)+x)) (2) := by
  have e0 : max (-1:ℤ) (((2)-1) / 1) = 1 := by omega
  have e1 : max (-1:ℤ) (((2)-2) / 1) = 0 := by omega
  have e2 : max (-1:ℤ) (((2)-3) / 1) = (-1) := by omega
  have e3 : max (-1:ℤ) (((2)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) (((2)-4) / 2) = (-1) := by omega
  have e5 : max (-1:ℤ) (((2)-5) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) (((2)-6) / 3) = (-1) := by omega
  have e7 : max (-1:ℤ) (((2)-1-1) / 1) = 0 := by omega
  have e8 : max (-1:ℤ) (((2)-1-2) / 1) = (-1) := by omega
  have e9 : max (-1:ℤ) (((2)-1-3) / 1) = (-1) := by omega
  have e10 : max (-1:ℤ) (((2)-1-3) / 2) = (-1) := by omega
  have e11 : max (-1:ℤ) (((2)-1-4) / 2) = (-1) := by omega
  have e12 : max (-1:ℤ) (((2)-1-5) / 2) = (-1) := by omega
  have e13 : max (-1:ℤ) (((2)-1-6) / 3) = (-1) := by omega
  have e14 : max (-1:ℤ) (((2)+1-1) / 1) = 2 := by omega
  have e15 : max (-1:ℤ) (((2)+1-2) / 1) = 1 := by omega
  have e16 : max (-1:ℤ) (((2)+1-3) / 1) = 0 := by omega
  have e17 : max (-1:ℤ) (((2)+1-3) / 2) = 0 := by omega
  have e18 : max (-1:ℤ) (((2)+1-4) / 2) = (-1) := by omega
  have e19 : max (-1:ℤ) (((2)+1-5) / 2) = (-1) := by omega
  have e20 : max (-1:ℤ) (((2)+1-6) / 3) = (-1) := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms leadSmall2

lemma leadSmall3 (x : ℤ) (hx : 0 ≤ x) :
    strict (early ((3)+x)) (3) := by
  have e0 : max (-1:ℤ) (((3)-1) / 1) = 2 := by omega
  have e1 : max (-1:ℤ) (((3)-2) / 1) = 1 := by omega
  have e2 : max (-1:ℤ) (((3)-3) / 1) = 0 := by omega
  have e3 : max (-1:ℤ) (((3)-3) / 2) = 0 := by omega
  have e4 : max (-1:ℤ) (((3)-4) / 2) = (-1) := by omega
  have e5 : max (-1:ℤ) (((3)-5) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) (((3)-6) / 3) = (-1) := by omega
  have e7 : max (-1:ℤ) (((3)-1-1) / 1) = 1 := by omega
  have e8 : max (-1:ℤ) (((3)-1-2) / 1) = 0 := by omega
  have e9 : max (-1:ℤ) (((3)-1-3) / 1) = (-1) := by omega
  have e10 : max (-1:ℤ) (((3)-1-3) / 2) = (-1) := by omega
  have e11 : max (-1:ℤ) (((3)-1-4) / 2) = (-1) := by omega
  have e12 : max (-1:ℤ) (((3)-1-5) / 2) = (-1) := by omega
  have e13 : max (-1:ℤ) (((3)-1-6) / 3) = (-1) := by omega
  have e14 : max (-1:ℤ) (((3)+1-1) / 1) = 3 := by omega
  have e15 : max (-1:ℤ) (((3)+1-2) / 1) = 2 := by omega
  have e16 : max (-1:ℤ) (((3)+1-3) / 1) = 1 := by omega
  have e17 : max (-1:ℤ) (((3)+1-3) / 2) = 0 := by omega
  have e18 : max (-1:ℤ) (((3)+1-4) / 2) = 0 := by omega
  have e19 : max (-1:ℤ) (((3)+1-5) / 2) = (-1) := by omega
  have e20 : max (-1:ℤ) (((3)+1-6) / 3) = (-1) := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms leadSmall3

lemma leadSmall4 (x : ℤ) (hx : 0 ≤ x) :
    strict (early ((4)+x)) (4) := by
  have e0 : max (-1:ℤ) (((4)-1) / 1) = 3 := by omega
  have e1 : max (-1:ℤ) (((4)-2) / 1) = 2 := by omega
  have e2 : max (-1:ℤ) (((4)-3) / 1) = 1 := by omega
  have e3 : max (-1:ℤ) (((4)-3) / 2) = 0 := by omega
  have e4 : max (-1:ℤ) (((4)-4) / 2) = 0 := by omega
  have e5 : max (-1:ℤ) (((4)-5) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) (((4)-6) / 3) = (-1) := by omega
  have e7 : max (-1:ℤ) (((4)-1-1) / 1) = 2 := by omega
  have e8 : max (-1:ℤ) (((4)-1-2) / 1) = 1 := by omega
  have e9 : max (-1:ℤ) (((4)-1-3) / 1) = 0 := by omega
  have e10 : max (-1:ℤ) (((4)-1-3) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) (((4)-1-4) / 2) = (-1) := by omega
  have e12 : max (-1:ℤ) (((4)-1-5) / 2) = (-1) := by omega
  have e13 : max (-1:ℤ) (((4)-1-6) / 3) = (-1) := by omega
  have e14 : max (-1:ℤ) (((4)+1-1) / 1) = 4 := by omega
  have e15 : max (-1:ℤ) (((4)+1-2) / 1) = 3 := by omega
  have e16 : max (-1:ℤ) (((4)+1-3) / 1) = 2 := by omega
  have e17 : max (-1:ℤ) (((4)+1-3) / 2) = 1 := by omega
  have e18 : max (-1:ℤ) (((4)+1-4) / 2) = 0 := by omega
  have e19 : max (-1:ℤ) (((4)+1-5) / 2) = 0 := by omega
  have e20 : max (-1:ℤ) (((4)+1-6) / 3) = (-1) := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms leadSmall4

lemma leadSmall5 (x : ℤ) (hx : 0 ≤ x) :
    strict (early ((5)+x)) (5) := by
  have e0 : max (-1:ℤ) (((5)-1) / 1) = 4 := by omega
  have e1 : max (-1:ℤ) (((5)-2) / 1) = 3 := by omega
  have e2 : max (-1:ℤ) (((5)-3) / 1) = 2 := by omega
  have e3 : max (-1:ℤ) (((5)-3) / 2) = 1 := by omega
  have e4 : max (-1:ℤ) (((5)-4) / 2) = 0 := by omega
  have e5 : max (-1:ℤ) (((5)-5) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) (((5)-6) / 3) = (-1) := by omega
  have e7 : max (-1:ℤ) (((5)-1-1) / 1) = 3 := by omega
  have e8 : max (-1:ℤ) (((5)-1-2) / 1) = 2 := by omega
  have e9 : max (-1:ℤ) (((5)-1-3) / 1) = 1 := by omega
  have e10 : max (-1:ℤ) (((5)-1-3) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) (((5)-1-4) / 2) = 0 := by omega
  have e12 : max (-1:ℤ) (((5)-1-5) / 2) = (-1) := by omega
  have e13 : max (-1:ℤ) (((5)-1-6) / 3) = (-1) := by omega
  have e14 : max (-1:ℤ) (((5)+1-1) / 1) = 5 := by omega
  have e15 : max (-1:ℤ) (((5)+1-2) / 1) = 4 := by omega
  have e16 : max (-1:ℤ) (((5)+1-3) / 1) = 3 := by omega
  have e17 : max (-1:ℤ) (((5)+1-3) / 2) = 1 := by omega
  have e18 : max (-1:ℤ) (((5)+1-4) / 2) = 1 := by omega
  have e19 : max (-1:ℤ) (((5)+1-5) / 2) = 0 := by omega
  have e20 : max (-1:ℤ) (((5)+1-6) / 3) = 0 := by omega
  unfold strict early cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  unfold raw
  ring_nf
  positivity

#print axioms leadSmall5

end Four
