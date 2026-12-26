module
-- Adapted for Lean modules from https://github.com/sarveshkapre/pequalnp-proofs/blob/f34365b412bd7952c3c026971c16ec8b72061f2e/lean/PEqualNP/FiveRows/DistinctProof.lean

public import PEqualNP.FiveRows.Templates
public import PEqualNP.FiveRows.Geometry

@[expose] public section

namespace FiveRowDistinct
theorem distinct_iff (n : Nat) : DistinctGap n ↔ 7 ≤ n ∧ n ≤ 22 := by
  constructor
  · rintro ⟨z,hd,h3,h2,h4,lower⟩
    have lo := (FiveRowThreshold.gap_iff_seven_le n).mp ⟨z,h3,h2,h4,lower⟩
    obtain ⟨rows,cols,sep⟩ := uses_shared h3 (lower 3 (by decide)) hd
    exact ⟨lo,FiveRowPartition.shared_columns rows cols sep⟩
  · rintro ⟨lo,hi⟩
    exact intermediate n lo hi
end FiveRowDistinct
