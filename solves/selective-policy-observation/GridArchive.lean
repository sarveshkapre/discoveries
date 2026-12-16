import GridA
import GridB
import GridC
import GridTotal

namespace GridCut
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def matched : List Packet :=
  [sample0,sample1,sample1,sample1,sample2,sample0,sample3,sample4,sample5,
   sample6,sample7,sample8,sample8,sample9,sample9,sample10,sample8,sample11,
   sample4,sample12,sample13,sample8,sample14,sample15,sample8,sample16,sample17,
   sample18,sample8,sample19,sample1,sample8,sample20,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample22,sample0,
   sample23,sample24,sample25,sample26,sample27,sample28,sample29,sample26,sample30,
   sample30,sample29,sample30,sample28,sample12,sample8,sample14,sample31,sample20,
   sample32,sample33,sample1,sample34,sample35,sample36,sample8,sample1,sample1,
   sample1,sample37,sample21,sample21,sample21,sample21,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample38,sample38,sample38,sample38,sample38,
   sample38,sample38,sample38,sample38,sample38,sample38,sample38,sample38,sample38,
   sample38,sample38,sample38,sample38,sample38,sample38,sample39,sample40,sample41,
   sample42,sample43,sample8,sample8,sample20,sample44,sample39,sample45,sample0,
   sample46,sample47,sample8,sample48,sample20,sample49,sample50,sample51,sample20,
   sample7,sample14,sample52,sample0,sample53,sample8,sample14,sample54,sample55,
   sample56,sample57,sample9,sample20,sample20,sample20,sample7,sample58,sample20,
   sample20,sample9,sample58,sample20,sample20,sample9,sample20,sample7,sample20,
   sample7,sample9,sample60]

theorem matched_exact : matched.length = 165 ∧ Minimum matched 3303 3404 := by
  refine ⟨by decide +kernel,checked_totals _ _ _ ?_ (by decide +kernel) (by decide +kernel)⟩
  simp only [matched,List.all_cons,List.all_nil,Bool.and_self,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,
    pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,
    pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,
    pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,
    pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,
    pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,
    pass48,pass49,pass50,pass51,pass52,pass53,pass54,pass55,
    pass56,pass57,pass58,pass60]

def complete : List Packet :=
  [sample0,sample1,sample1,sample1,sample2,sample0,sample3,sample4,sample5,
   sample6,sample7,sample8,sample8,sample9,sample9,sample10,sample8,sample11,
   sample4,sample12,sample13,sample8,sample14,sample15,sample8,sample16,sample17,
   sample18,sample8,sample19,sample1,sample8,sample20,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample22,sample0,
   sample23,sample24,sample25,sample26,sample27,sample28,sample29,sample26,sample30,
   sample30,sample29,sample30,sample28,sample12,sample8,sample14,sample31,sample20,
   sample32,sample33,sample1,sample34,sample35,sample36,sample8,sample1,sample1,
   sample1,sample37,sample21,sample21,sample21,sample21,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample21,sample21,
   sample21,sample21,sample21,sample21,sample38,sample38,sample38,sample38,sample38,
   sample38,sample38,sample38,sample38,sample38,sample38,sample38,sample38,sample38,
   sample38,sample38,sample38,sample38,sample38,sample38,sample39,sample40,sample41,
   sample42,sample43,sample8,sample8,sample20,sample44,sample39,sample45,sample0,
   sample46,sample47,sample8,sample48,sample20,sample49,sample50,sample51,sample20,
   sample7,sample14,sample52,sample0,sample53,sample8,sample14,sample54,sample55,
   sample56,sample57,sample9,sample20,sample20,sample20,sample7,sample58,sample20,
   sample20,sample9,sample58,sample20,sample20,sample9,sample20,sample7,sample20,
   sample7,sample9,sample59,sample60]

theorem complete_exact : complete.length = 166 ∧ Minimum complete 3309 3410 := by
  refine ⟨by decide +kernel,checked_totals _ _ _ ?_ (by decide +kernel) (by decide +kernel)⟩
  simp only [complete,List.all_cons,List.all_nil,Bool.and_self,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,
    pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,
    pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,
    pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,
    pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,
    pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,
    pass48,pass49,pass50,pass51,pass52,pass53,pass54,pass55,
    pass56,pass57,pass58,pass59,pass60]

end GridCut

#print axioms GridCut.matched_exact
#print axioms GridCut.complete_exact
