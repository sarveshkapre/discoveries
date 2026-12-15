import FourCounts

namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

lemma later00 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+6)) ((4*v+3*w+6)+(2*v+4)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))) / 3) = 2*v+w+3 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-(4*v+3*w+6)-1) / 2) = 1*v+1 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-(4*v+3*w+6)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-(4*v+3*w+6)-3) / 2) = 1*v+0 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-1) / 3) = 2*v+w+3 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-1-(4*v+3*w+6)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-1-(4*v+3*w+6)-2) / 2) = 1*v+0 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))-1-(4*v+3*w+6)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))+1) / 3) = 2*v+w+3 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))+1-(4*v+3*w+6)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))+1-(4*v+3*w+6)-2) / 2) = 1*v+1 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+6)+(2*v+4))+1-(4*v+3*w+6)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later00

lemma later01 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+7)) ((4*v+3*w+7)+(2*v+4)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))) / 3) = 2*v+w+3 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-(4*v+3*w+7)-1) / 2) = 1*v+1 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-(4*v+3*w+7)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-(4*v+3*w+7)-3) / 2) = 1*v+0 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-1) / 3) = 2*v+w+3 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-1-(4*v+3*w+7)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-1-(4*v+3*w+7)-2) / 2) = 1*v+0 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))-1-(4*v+3*w+7)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))+1) / 3) = 2*v+w+4 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))+1-(4*v+3*w+7)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))+1-(4*v+3*w+7)-2) / 2) = 1*v+1 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+7)+(2*v+4))+1-(4*v+3*w+7)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later01

lemma later02 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+8)) ((4*v+3*w+8)+(2*v+4)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))) / 3) = 2*v+w+4 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-(4*v+3*w+8)-1) / 2) = 1*v+1 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-(4*v+3*w+8)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-(4*v+3*w+8)-3) / 2) = 1*v+0 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-1) / 3) = 2*v+w+3 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-1-(4*v+3*w+8)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-1-(4*v+3*w+8)-2) / 2) = 1*v+0 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))-1-(4*v+3*w+8)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))+1) / 3) = 2*v+w+4 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))+1-(4*v+3*w+8)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))+1-(4*v+3*w+8)-2) / 2) = 1*v+1 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+4))+1-(4*v+3*w+8)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later02

lemma later10 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+8)) ((4*v+3*w+8)+(2*v+5)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))) / 3) = 2*v+w+4 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-(4*v+3*w+8)-1) / 2) = 1*v+2 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-(4*v+3*w+8)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-(4*v+3*w+8)-3) / 2) = 1*v+1 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-1) / 3) = 2*v+w+4 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-1-(4*v+3*w+8)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-1-(4*v+3*w+8)-2) / 2) = 1*v+1 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))-1-(4*v+3*w+8)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))+1) / 3) = 2*v+w+4 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))+1-(4*v+3*w+8)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))+1-(4*v+3*w+8)-2) / 2) = 1*v+2 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+8)+(2*v+5))+1-(4*v+3*w+8)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later10

lemma later11 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+9)) ((4*v+3*w+9)+(2*v+5)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))) / 3) = 2*v+w+4 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-(4*v+3*w+9)-1) / 2) = 1*v+2 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-(4*v+3*w+9)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-(4*v+3*w+9)-3) / 2) = 1*v+1 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-1) / 3) = 2*v+w+4 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-1-(4*v+3*w+9)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-1-(4*v+3*w+9)-2) / 2) = 1*v+1 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))-1-(4*v+3*w+9)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))+1) / 3) = 2*v+w+5 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))+1-(4*v+3*w+9)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))+1-(4*v+3*w+9)-2) / 2) = 1*v+2 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+9)+(2*v+5))+1-(4*v+3*w+9)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later11

lemma later12 (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    strict (back (4*v+3*w+10)) ((4*v+3*w+10)+(2*v+5)) := by
  have e0 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))) / 3) = 2*v+w+5 := by omega
  have e1 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-(4*v+3*w+10)-1) / 2) = 1*v+2 := by omega
  have e2 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-(4*v+3*w+10)-2) / 2) = 1*v+1 := by omega
  have e3 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-(4*v+3*w+10)-3) / 2) = 1*v+1 := by omega
  have e4 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-1) / 3) = 2*v+w+4 := by omega
  have e5 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-1-(4*v+3*w+10)-1) / 2) = 1*v+1 := by omega
  have e6 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-1-(4*v+3*w+10)-2) / 2) = 1*v+1 := by omega
  have e7 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))-1-(4*v+3*w+10)-3) / 2) = 1*v+0 := by omega
  have e8 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))+1) / 3) = 2*v+w+5 := by omega
  have e9 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))+1-(4*v+3*w+10)-1) / 2) = 1*v+2 := by omega
  have e10 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))+1-(4*v+3*w+10)-2) / 2) = 1*v+2 := by omega
  have e11 : max (-1:ℤ) ((((4*v+3*w+10)+(2*v+5))+1-(4*v+3*w+10)-3) / 2) = 1*v+1 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms later12

end Four
