import Corollaries

/-! # Divisibility in finite prefixes of colored binary partitions

The exponent e and color count c agree with the paper. The earlier
tower lemma uses k = e - 3 and x = c + 1. Counts exclude the endpoint.
-/
namespace AtlasPartitions.Higher

/-- Each index is replaced by a block of 2^j indices with the same
divisibility answer. The partition counts themselves may differ. -/
theorem hit_block {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1) (j i : Nat) :
    hit e (2^j*(c+1)-1) i ↔ hit e c (i/2^j) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e-3, by omega⟩
  exact tower k (c+1) j i (Nat.succ_pos _) hc

/-- Number of hits among indices 0, …, n-1, counting a zero coefficient as a hit. -/
def hitCount (e c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hitCount e c n + if 2^e ∣ uniform 2 c n then 1 else 0

/-- Even a prefix that stops partway through a repeated block can be
counted using one shorter prefix and a single extra divisibility test. -/
theorem hitCount_partial {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1)
    (j n r : Nat) (hr : r ≤ 2^j) :
    hitCount e (2^j*(c+1)-1) (2^j*n+r) =
      hitCount e (2^j*(c+1)-1) (2^j*n) +
      (if 2^e ∣ uniform 2 c n then r else 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdiv : (2^j*n+r)/2^j = n := by
      rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr, Nat.add_zero]
    have step := hit_block he hc j (2^j*n+r)
    rw [hdiv] at step
    unfold hit at step
    rw [← Nat.add_assoc, hitCount, ih (Nat.le_of_succ_le hr)]
    simp only [step]
    split <;> omega

/-- The proportion of hits is preserved on every full block prefix. -/
theorem hitCount_blocks {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1)
    (j n : Nat) :
    hitCount e (2^j*(c+1)-1) (2^j*n) = 2^j * hitCount e c n := by
  induction n with
  | zero => simp [hitCount]
  | succ n ih =>
    rw [Nat.mul_succ (2^j) n, hitCount_partial he hc j n _ (Nat.le_refl _), ih, hitCount,
      Nat.mul_add]
    split <;> simp

end AtlasPartitions.Higher
