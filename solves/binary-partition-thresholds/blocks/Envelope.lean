import Prefixes

/-! # Moving prefix estimates between color counts

Write q = 2^j. A bound at a multiple of q is a scaled copy of a bound
for the original row. Between consecutive multiples the count is affine,
so checking just the two endpoints suffices. All constants are natural
numbers. Cross multiplication allows any nonnegative rational slope.
-/
namespace AtlasPartitions.Higher

/-- The count on a partial block interpolates its two endpoint counts.
The weights add up to q, so the expression needs no division. -/
theorem interpolate {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1)
    (j n r : Nat) (hr : r ≤ 2^j) :
    hitCount e (2^j*(c+1)-1) (2^j*n+r) =
      (2^j-r)*hitCount e c n + r*hitCount e c (n+1) := by
  rw [hitCount_partial he hc j n r hr, hitCount_blocks he hc, hitCount,
    Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr]
  split <;> simp

private theorem blend {q r : Nat} (hr : r ≤ q) (a b d x y n : Nat) :
    (q-r)*(a*x+b*n+d) + r*(a*y+b*(n+1)+d) =
      a*((q-r)*x+r*y) + b*(q*n+r) + q*d := by
  have h : (q-r)*n+r*(n+1) = q*n+r := by
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr]
  rw [← h]
  conv => rhs; rhs; rw [← Nat.sub_add_cancel hr]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- Every affine bound on the counts lifts and descends. The constant
terms scale exactly with the block size. The two sides allow either an
upper or a lower estimate without requiring signed coefficients. -/
theorem transfer {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1)
    (j a b d A B D : Nat) :
    (∀ n, a*hitCount e c n + b*n+d ≤ A*hitCount e c n + B*n+D) ↔
    (∀ k, a*hitCount e (2^j*(c+1)-1) k + b*k + 2^j*d ≤
      A*hitCount e (2^j*(c+1)-1) k + B*k + 2^j*D) := by
  have hq : 0 < 2^j := Nat.pow_pos (by decide)
  constructor
  · intro h k
    let n := k/2^j
    let r := k%2^j
    have hr : r ≤ 2^j := Nat.le_of_lt (Nat.mod_lt k hq)
    have hk : k = 2^j*n+r := (Nat.div_add_mod k (2^j)).symm
    have h' := Nat.add_le_add (Nat.mul_le_mul_left (2^j-r) (h n))
      (Nat.mul_le_mul_left r (h (n+1)))
    rw [blend hr, blend hr, ← interpolate he hc j n r hr, ← hk] at h'
    exact h'
  · intro h n
    have hi := h (2^j*n)
    rw [hitCount_blocks he hc] at hi
    apply Nat.le_of_mul_le_mul_left _ hq
    simp only [Nat.mul_add]
    simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hi

/-- A two-sided bound on the discrepancy from slope p/s transfers with
no rounding loss, including at cutoffs inside a repeated block. -/
def Within (e c p s D : Nat) : Prop :=
  (∀ n, s*hitCount e c n ≤ p*n+D) ∧ (∀ n, p*n ≤ s*hitCount e c n+D)

theorem discrepancy {e c : Nat} (he : 3 ≤ e) (hc : 2^(e-2) ∣ c+1)
    (j p s D : Nat) :
    Within e c p s D ↔ Within e (2^j*(c+1)-1) p s (2^j*D) := by
  exact and_congr (by simpa using transfer he hc j s 0 0 0 p D)
    (by simpa using transfer he hc j 0 p 0 s 0 D)

end AtlasPartitions.Higher
#print axioms AtlasPartitions.Higher.interpolate
#print axioms AtlasPartitions.Higher.transfer
#print axioms AtlasPartitions.Higher.discrepancy
