import LastFace
import GateProof

namespace PEqualNP.Outside.L_meta_136358

theorem allRestrictions (x : ℕ × ℕ) (h : x ∈ graphQ) : Imp [] x.1 x.2 := by
  simp only [graphQ, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [r16, r32, r64, r1, r2, r4, r8, r128, r256, r1024, r131072, r16384]

theorem firstGateImplications {L : ℕ} (hL : L ≤ 16) (h0 : Imp [] 0 L) :
    ∀ g ∈ graphGs, Imp [g] 0 L :=
  graphGates allRestrictions hL h0

example : graphGs.length = 66 := by decide

#print axioms allRestrictions
#print axioms firstGateImplications
end PEqualNP.Outside.L_meta_136358
