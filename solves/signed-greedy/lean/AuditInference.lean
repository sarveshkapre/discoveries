import Identification

/-! The position of the first skip bounds the length of the rule. -/
namespace SignedGreedy.Recovery

theorem recover_length {a b : ℕ → ℤ} {r : Rule}
    (g : Greedy Six.rule a) (g' : Greedy r b) (hs : r.total = 1)
    (same : ∀ i < 18, a i = b i) :
    r.h+1 = 6 := by
  have lo := six_needed g g' hs (same)
  have h4 : b 4 = 5 := (same 4 (by decide)).symm.trans (six_trace g 4 (by decide))
  have h5 : b 5 = 7 := (same 5 (by decide)).symm.trans (six_trace g 5 (by decide))
  have len : r.h ≤ 5 := by
    by_contra high
    have h : b 5 ≤ 6 := g'.least 4 6 (by omega) ⟨fun i hi => by omega, fun hi => by omega⟩
    omega
  omega

theorem recover_unconditionally {a b : ℕ → ℤ} {r : Rule}
    (g : Greedy Six.rule a) (g' : Greedy r b) (hs : r.total = 1)
    (same : ∀ i < 37, a i = b i) :
    vector r = [-15,13,2,16,-12,-3] := by
  have n := recover_length g g' hs (fun i hi => same i (by omega))
  apply recover_six g' hs (by omega)
  intro i hi
  exact (same i hi).symm.trans (data_trace g i hi)

example : traceOK Six.rule other 17 = false := by decide +kernel
example : traceOK mimic sample 17 = false := by decide +kernel
example : traceOK Six.rule (fun _ => 1) 1 = false := by decide +kernel

open SignedGreedy.Recovery.Tree
-- Corrupt a hit, then drop the final branch instead.
example : verify 1 18 sample impossible 6 [] (node 5 6
    [hit 0 0, hit 0 4, hit 0 3, hit 0 2, hit 0 1, hit 5 2, hit 3 0, hit 2 0, hit 1 0, hit 0 0]) =
    false := by decide +kernel
example : verify 1 18 sample impossible 6 [] (node 5 6
    [hit 1 5, hit 0 4, hit 0 3, hit 0 2, hit 0 1, hit 5 2, hit 3 0, hit 2 0, hit 1 0]) =
    false := by decide +kernel

#check @recover_length
#print axioms recover_length
#check @six_needed
#check @sharp
#check @recover_five
#check @recover_six
#check @recover_unconditionally
#check @five_sharp
#check @six_sharp
#print axioms six_needed
#print axioms sharp
#print axioms recover_five
#print axioms recover_six
#print axioms recover_unconditionally
#print axioms five_sharp
#print axioms six_sharp

end SignedGreedy.Recovery
