import FourCounts

namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

lemma steady0 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+6) := by
  have e0 : max (-1:ℤ) (((6*v+6)) / 3) = 2*v+2 := by omega
  have e1 : max (-1:ℤ) (((6*v+6)-1) / 3) = 2*v+1 := by omega
  have e2 : max (-1:ℤ) (((6*v+6)+1) / 3) = 2*v+2 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady0

lemma steady1 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+7) := by
  have e0 : max (-1:ℤ) (((6*v+7)) / 3) = 2*v+2 := by omega
  have e1 : max (-1:ℤ) (((6*v+7)-1) / 3) = 2*v+2 := by omega
  have e2 : max (-1:ℤ) (((6*v+7)+1) / 3) = 2*v+2 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady1

lemma steady2 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+8) := by
  have e0 : max (-1:ℤ) (((6*v+8)) / 3) = 2*v+2 := by omega
  have e1 : max (-1:ℤ) (((6*v+8)-1) / 3) = 2*v+2 := by omega
  have e2 : max (-1:ℤ) (((6*v+8)+1) / 3) = 2*v+3 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady2

lemma steady3 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+9) := by
  have e0 : max (-1:ℤ) (((6*v+9)) / 3) = 2*v+3 := by omega
  have e1 : max (-1:ℤ) (((6*v+9)-1) / 3) = 2*v+2 := by omega
  have e2 : max (-1:ℤ) (((6*v+9)+1) / 3) = 2*v+3 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady3

lemma steady4 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+10) := by
  have e0 : max (-1:ℤ) (((6*v+10)) / 3) = 2*v+3 := by omega
  have e1 : max (-1:ℤ) (((6*v+10)-1) / 3) = 2*v+3 := by omega
  have e2 : max (-1:ℤ) (((6*v+10)+1) / 3) = 2*v+3 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady4

lemma steady5 (v : ℤ) (hv : 0 ≤ v) :
    strict (cnt 3) (6*v+11) := by
  have e0 : max (-1:ℤ) (((6*v+11)) / 3) = 2*v+3 := by omega
  have e1 : max (-1:ℤ) (((6*v+11)-1) / 3) = 2*v+3 := by omega
  have e2 : max (-1:ℤ) (((6*v+11)+1) / 3) = 2*v+4 := by omega
  unfold strict cnt
  simp only [e0,e1,e2]
  unfold raw
  ring_nf
  positivity

#print axioms steady5

end Four
