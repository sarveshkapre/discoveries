import Joint
namespace WitnessDescent.Reverse.Joint

/-- Same-height requests at positions 20, 42, 54 of the example suffix.
Any pair survives. No ordering of the triple passes the descent test. -/
theorem three_requests :
    let A : Query := ⟨3,15⟩
    let B : Query := ⟨3,0⟩
    let C : Query := ⟨3,-18⟩
    meet 9 52 zero 0 [A,B] 2 = true ∧
    meet 9 52 zero 0 [A,C] 2 = true ∧
    meet 9 52 zero 0 [B,C] 2 = true ∧
    meet 9 52 zero 0 [A,B,C] 3 = false := by
  decide +kernel

end WitnessDescent.Reverse.Joint
