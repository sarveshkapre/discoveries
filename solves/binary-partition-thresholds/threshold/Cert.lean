import Machine
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]
set_option maxHeartbeats 32000000
set_option maxRecDepth 36000
def test (N : Nat) [NeZero N] (m : Nat) := (List.range m).all fun i => run N m (i+1)
theorem checked_8_1 : run 16 8 1 = true := by decide +kernel
theorem checked_8_2 : run 16 8 2 = true := by decide +kernel
theorem checked_8_3 : run 16 8 3 = true := by decide +kernel
theorem checked_8_4 : run 16 8 4 = true := by decide +kernel
theorem checked_8_5 : run 16 8 5 = true := by decide +kernel
theorem checked_8_6 : run 16 8 6 = true := by decide +kernel
theorem checked_8_7 : run 16 8 7 = true := by decide +kernel
theorem checked_8_8 : run 16 8 8 = true := by decide +kernel
theorem mod16 : test 16 8 = true := by
  simp only [test,show List.range 8 = [0,1,2,3,4,5,6,7] by decide,List.all_cons,List.all_nil,
    Nat.reduceAdd,checked_8_1,checked_8_2,checked_8_3,checked_8_4,checked_8_5,checked_8_6,checked_8_7,checked_8_8, Bool.and_self]
theorem checked_16_1 : run 32 16 1 = true := by decide +kernel
theorem checked_16_2 : run 32 16 2 = true := by decide +kernel
theorem checked_16_3 : run 32 16 3 = true := by decide +kernel
theorem checked_16_4 : run 32 16 4 = true := by decide +kernel
theorem checked_16_5 : run 32 16 5 = true := by decide +kernel
theorem checked_16_6 : run 32 16 6 = true := by decide +kernel
theorem checked_16_7 : run 32 16 7 = true := by decide +kernel
theorem checked_16_8 : run 32 16 8 = true := by decide +kernel
theorem checked_16_9 : run 32 16 9 = true := by decide +kernel
theorem checked_16_10 : run 32 16 10 = true := by decide +kernel
theorem checked_16_11 : run 32 16 11 = true := by decide +kernel
theorem checked_16_12 : run 32 16 12 = true := by decide +kernel
theorem checked_16_13 : run 32 16 13 = true := by decide +kernel
theorem checked_16_14 : run 32 16 14 = true := by decide +kernel
theorem checked_16_15 : run 32 16 15 = true := by decide +kernel
theorem checked_16_16 : run 32 16 16 = true := by decide +kernel
theorem mod32 : test 32 16 = true := by
  simp only [test,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide,List.all_cons,List.all_nil,
    Nat.reduceAdd,checked_16_1,checked_16_2,checked_16_3,checked_16_4,checked_16_5,checked_16_6,checked_16_7,checked_16_8,checked_16_9,checked_16_10,checked_16_11,checked_16_12,checked_16_13,checked_16_14,checked_16_15,checked_16_16, Bool.and_self]
theorem passed (m h : Nat) (ok : test N m = true) (lo : 1 ≤ h) (hi : h ≤ m) :
    ∃ rs : List (Row N), audit m h rs = true := by
  have g := List.all_eq_true.mp ok (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel lo] at g
  exact ⟨_,g⟩
#print axioms mod32
end AtlasPartitions
