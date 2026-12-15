import FourCounts

namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

lemma laterSmall10 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+1)) ((3*w+1)+(1)) := by
  have e0 : max (-1:ℤ) ((((3*w+1)+(1))) / 3) = w+0 := by omega
  have e1 : max (-1:ℤ) ((((3*w+1)+(1))-(3*w+1)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+1)+(1))-(3*w+1)-2) / 2) = (-1) := by omega
  have e3 : max (-1:ℤ) ((((3*w+1)+(1))-(3*w+1)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+1)+(1))-1) / 3) = w+0 := by omega
  have e5 : max (-1:ℤ) ((((3*w+1)+(1))-1-(3*w+1)-1) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) ((((3*w+1)+(1))-1-(3*w+1)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+1)+(1))-1-(3*w+1)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+1)+(1))+1) / 3) = w+1 := by omega
  have e9 : max (-1:ℤ) ((((3*w+1)+(1))+1-(3*w+1)-1) / 2) = 0 := by omega
  have e10 : max (-1:ℤ) ((((3*w+1)+(1))+1-(3*w+1)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+1)+(1))+1-(3*w+1)-3) / 2) = (-1) := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall10

lemma laterSmall11 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+2)) ((3*w+2)+(1)) := by
  have e0 : max (-1:ℤ) ((((3*w+2)+(1))) / 3) = w+1 := by omega
  have e1 : max (-1:ℤ) ((((3*w+2)+(1))-(3*w+2)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+2)+(1))-(3*w+2)-2) / 2) = (-1) := by omega
  have e3 : max (-1:ℤ) ((((3*w+2)+(1))-(3*w+2)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+2)+(1))-1) / 3) = w+0 := by omega
  have e5 : max (-1:ℤ) ((((3*w+2)+(1))-1-(3*w+2)-1) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) ((((3*w+2)+(1))-1-(3*w+2)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+2)+(1))-1-(3*w+2)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+2)+(1))+1) / 3) = w+1 := by omega
  have e9 : max (-1:ℤ) ((((3*w+2)+(1))+1-(3*w+2)-1) / 2) = 0 := by omega
  have e10 : max (-1:ℤ) ((((3*w+2)+(1))+1-(3*w+2)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+2)+(1))+1-(3*w+2)-3) / 2) = (-1) := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall11

lemma laterSmall12 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+3)) ((3*w+3)+(1)) := by
  have e0 : max (-1:ℤ) ((((3*w+3)+(1))) / 3) = w+1 := by omega
  have e1 : max (-1:ℤ) ((((3*w+3)+(1))-(3*w+3)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+3)+(1))-(3*w+3)-2) / 2) = (-1) := by omega
  have e3 : max (-1:ℤ) ((((3*w+3)+(1))-(3*w+3)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+3)+(1))-1) / 3) = w+1 := by omega
  have e5 : max (-1:ℤ) ((((3*w+3)+(1))-1-(3*w+3)-1) / 2) = (-1) := by omega
  have e6 : max (-1:ℤ) ((((3*w+3)+(1))-1-(3*w+3)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+3)+(1))-1-(3*w+3)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+3)+(1))+1) / 3) = w+1 := by omega
  have e9 : max (-1:ℤ) ((((3*w+3)+(1))+1-(3*w+3)-1) / 2) = 0 := by omega
  have e10 : max (-1:ℤ) ((((3*w+3)+(1))+1-(3*w+3)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+3)+(1))+1-(3*w+3)-3) / 2) = (-1) := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall12

lemma laterSmall20 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+2)) ((3*w+2)+(2)) := by
  have e0 : max (-1:ℤ) ((((3*w+2)+(2))) / 3) = w+1 := by omega
  have e1 : max (-1:ℤ) ((((3*w+2)+(2))-(3*w+2)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+2)+(2))-(3*w+2)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+2)+(2))-(3*w+2)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+2)+(2))-1) / 3) = w+1 := by omega
  have e5 : max (-1:ℤ) ((((3*w+2)+(2))-1-(3*w+2)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+2)+(2))-1-(3*w+2)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+2)+(2))-1-(3*w+2)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+2)+(2))+1) / 3) = w+1 := by omega
  have e9 : max (-1:ℤ) ((((3*w+2)+(2))+1-(3*w+2)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+2)+(2))+1-(3*w+2)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+2)+(2))+1-(3*w+2)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall20

lemma laterSmall21 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+3)) ((3*w+3)+(2)) := by
  have e0 : max (-1:ℤ) ((((3*w+3)+(2))) / 3) = w+1 := by omega
  have e1 : max (-1:ℤ) ((((3*w+3)+(2))-(3*w+3)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+3)+(2))-(3*w+3)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+3)+(2))-(3*w+3)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+3)+(2))-1) / 3) = w+1 := by omega
  have e5 : max (-1:ℤ) ((((3*w+3)+(2))-1-(3*w+3)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+3)+(2))-1-(3*w+3)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+3)+(2))-1-(3*w+3)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+3)+(2))+1) / 3) = w+2 := by omega
  have e9 : max (-1:ℤ) ((((3*w+3)+(2))+1-(3*w+3)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+3)+(2))+1-(3*w+3)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+3)+(2))+1-(3*w+3)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall21

lemma laterSmall22 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+4)) ((3*w+4)+(2)) := by
  have e0 : max (-1:ℤ) ((((3*w+4)+(2))) / 3) = w+2 := by omega
  have e1 : max (-1:ℤ) ((((3*w+4)+(2))-(3*w+4)-1) / 2) = 0 := by omega
  have e2 : max (-1:ℤ) ((((3*w+4)+(2))-(3*w+4)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+4)+(2))-(3*w+4)-3) / 2) = (-1) := by omega
  have e4 : max (-1:ℤ) ((((3*w+4)+(2))-1) / 3) = w+1 := by omega
  have e5 : max (-1:ℤ) ((((3*w+4)+(2))-1-(3*w+4)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+4)+(2))-1-(3*w+4)-2) / 2) = (-1) := by omega
  have e7 : max (-1:ℤ) ((((3*w+4)+(2))-1-(3*w+4)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+4)+(2))+1) / 3) = w+2 := by omega
  have e9 : max (-1:ℤ) ((((3*w+4)+(2))+1-(3*w+4)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+4)+(2))+1-(3*w+4)-2) / 2) = 0 := by omega
  have e11 : max (-1:ℤ) ((((3*w+4)+(2))+1-(3*w+4)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall22

lemma laterSmall30 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+4)) ((3*w+4)+(3)) := by
  have e0 : max (-1:ℤ) ((((3*w+4)+(3))) / 3) = w+2 := by omega
  have e1 : max (-1:ℤ) ((((3*w+4)+(3))-(3*w+4)-1) / 2) = 1 := by omega
  have e2 : max (-1:ℤ) ((((3*w+4)+(3))-(3*w+4)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+4)+(3))-(3*w+4)-3) / 2) = 0 := by omega
  have e4 : max (-1:ℤ) ((((3*w+4)+(3))-1) / 3) = w+2 := by omega
  have e5 : max (-1:ℤ) ((((3*w+4)+(3))-1-(3*w+4)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+4)+(3))-1-(3*w+4)-2) / 2) = 0 := by omega
  have e7 : max (-1:ℤ) ((((3*w+4)+(3))-1-(3*w+4)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+4)+(3))+1) / 3) = w+2 := by omega
  have e9 : max (-1:ℤ) ((((3*w+4)+(3))+1-(3*w+4)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+4)+(3))+1-(3*w+4)-2) / 2) = 1 := by omega
  have e11 : max (-1:ℤ) ((((3*w+4)+(3))+1-(3*w+4)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall30

lemma laterSmall31 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+5)) ((3*w+5)+(3)) := by
  have e0 : max (-1:ℤ) ((((3*w+5)+(3))) / 3) = w+2 := by omega
  have e1 : max (-1:ℤ) ((((3*w+5)+(3))-(3*w+5)-1) / 2) = 1 := by omega
  have e2 : max (-1:ℤ) ((((3*w+5)+(3))-(3*w+5)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+5)+(3))-(3*w+5)-3) / 2) = 0 := by omega
  have e4 : max (-1:ℤ) ((((3*w+5)+(3))-1) / 3) = w+2 := by omega
  have e5 : max (-1:ℤ) ((((3*w+5)+(3))-1-(3*w+5)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+5)+(3))-1-(3*w+5)-2) / 2) = 0 := by omega
  have e7 : max (-1:ℤ) ((((3*w+5)+(3))-1-(3*w+5)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+5)+(3))+1) / 3) = w+3 := by omega
  have e9 : max (-1:ℤ) ((((3*w+5)+(3))+1-(3*w+5)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+5)+(3))+1-(3*w+5)-2) / 2) = 1 := by omega
  have e11 : max (-1:ℤ) ((((3*w+5)+(3))+1-(3*w+5)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall31

lemma laterSmall32 (w : ℤ) (hw : 0 ≤ w) :
    strict (back (3*w+6)) ((3*w+6)+(3)) := by
  have e0 : max (-1:ℤ) ((((3*w+6)+(3))) / 3) = w+3 := by omega
  have e1 : max (-1:ℤ) ((((3*w+6)+(3))-(3*w+6)-1) / 2) = 1 := by omega
  have e2 : max (-1:ℤ) ((((3*w+6)+(3))-(3*w+6)-2) / 2) = 0 := by omega
  have e3 : max (-1:ℤ) ((((3*w+6)+(3))-(3*w+6)-3) / 2) = 0 := by omega
  have e4 : max (-1:ℤ) ((((3*w+6)+(3))-1) / 3) = w+2 := by omega
  have e5 : max (-1:ℤ) ((((3*w+6)+(3))-1-(3*w+6)-1) / 2) = 0 := by omega
  have e6 : max (-1:ℤ) ((((3*w+6)+(3))-1-(3*w+6)-2) / 2) = 0 := by omega
  have e7 : max (-1:ℤ) ((((3*w+6)+(3))-1-(3*w+6)-3) / 2) = (-1) := by omega
  have e8 : max (-1:ℤ) ((((3*w+6)+(3))+1) / 3) = w+3 := by omega
  have e9 : max (-1:ℤ) ((((3*w+6)+(3))+1-(3*w+6)-1) / 2) = 1 := by omega
  have e10 : max (-1:ℤ) ((((3*w+6)+(3))+1-(3*w+6)-2) / 2) = 1 := by omega
  have e11 : max (-1:ℤ) ((((3*w+6)+(3))+1-(3*w+6)-3) / 2) = 0 := by omega
  unfold strict back cnt
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  unfold raw
  ring_nf
  positivity

#print axioms laterSmall32

end Four
