import Linear
import Example
namespace AtlasPartitions.General
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000

theorem reaches (n : Nat) (a : (residue 5 137 n).val=32) :
    32 ∣ uniform 2 137 n := by
  rw [residueSpec] at a
  change uniform 2 137 n % 64 = 32 at a
  apply Nat.dvd_iff_mod_eq_zero.mpr
  omega

theorem exact137 : (∃ n, 32 ∣ uniform 2 137 n) ∧ (∀ n, ¬64 ∣ uniform 2 137 n) :=
  ⟨⟨274,reaches 274 (by decide +kernel)⟩,no64⟩
#print axioms exact137
end AtlasPartitions.General
