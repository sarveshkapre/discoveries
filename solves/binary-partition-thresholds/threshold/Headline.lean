import Audit
import Unique
import Classification

namespace AtlasPartitions.Isolation
theorem isolated (c : Nat) :
    ((∃ n, 32 ∣ uniform 2 c n) ∧ avoids 64 c) ↔ c=137 := by
  constructor
  · exact fun w => uniqueIf verified c w.1 w.2
  · rintro rfl; exact General.exact137

theorem classify64 (c : Nat) (hc : 0<c) :
    avoids 64 c ↔ Listed (c+1) ∨ c=137 := by
  rw [← classify32 c hc]
  constructor
  · intro h
    by_cases a : ∃ n, 32 ∣ uniform 2 c n
    · exact .inr ((isolated c).mp ⟨a,h⟩)
    · exact .inl fun n w => a ⟨n,w⟩
  · rintro (w|rfl)
    · exact fun n e => w n (Nat.dvd_trans (by decide : 32 ∣ 64) e)
    · exact General.no64
#print axioms isolated
#print axioms classify64
end AtlasPartitions.Isolation
