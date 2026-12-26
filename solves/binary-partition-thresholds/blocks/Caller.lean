import Envelope
open AtlasPartitions.Higher

-- At the first legal exponent every even shifted count is admissible.
example (n : Nat) : hitCount 3 3 (2*n) = 2 * hitCount 3 1 n :=
  hitCount_blocks (c:=1) (by decide) (by decide) 1 n

-- The worked example also covers odd-length prefixes.
example (n : Nat) : hitCount 7 191 (2*n+1) =
    2 * hitCount 7 95 n + (if 128 ∣ AtlasPartitions.uniform 2 95 n then 1 else 0) := by
  have h := hitCount_partial (e:=7) (c:=95) (by decide) (by decide) 1 n 1 (by decide)
  rw [hitCount_blocks (e:=7) (c:=95) (by decide) (by decide)] at h
  exact h
#print axioms hit_block
#print axioms hitCount_partial
#print axioms hitCount_blocks

-- A uniform error bound transfers to the doubled row, and back.
example (p s D : Nat) : Within 7 95 p s D ↔ Within 7 191 p s (2*D) :=
  discrepancy (e:=7) (c:=95) (by decide) (by decide) 1 p s D
