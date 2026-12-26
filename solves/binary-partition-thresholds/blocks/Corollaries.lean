import Stability
namespace AtlasPartitions.Higher
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
def hit (e c i : Nat) := 2^e ∣ uniform 2 c i
def leastHit (e c n : Nat) := hit e c n ∧ ∀ i<n, ¬ hit e c i

theorem firstIndex (k x j n : Nat) (hx : 0<x) (hm : 2^(k+1) ∣ x) :
    leastHit (k+3) (x-1) n → leastHit (k+3) (2^j*x-1) (2^j*n) := by
  have pos : 0<2^j := Nat.pow_pos (by decide)
  rintro ⟨yes,no⟩
  constructor
  · apply (tower k x j _ hx hm).mpr
    rwa [Nat.mul_div_cancel_left _ pos]
  · intro i hi a
    exact no (i/2^j) ((Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm n]))
      ((tower k x j _ hx hm).mp a)
theorem same (k x j : Nat) (hx : 0<x) (hm : 2^(k+1) ∣ x) :
    (∃ i,hit (k+3) (2^j*x-1) i) ↔ ∃ i,hit (k+3) (x-1) i := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(tower k x j i hx hm).mp h⟩
  · rintro ⟨i,h⟩
    refine ⟨2^j*i,(tower k x j _ hx hm).mpr ?_⟩
    rwa [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

theorem dichotomy (t : Nat) (ht : 0<t) :
    (∀ k, ∃ n,hit (k+3) (2^(k+1)*t-1) n) ∨
    (∃ k, ∀ j n, ¬hit (k+3) (2^(k+1+j)*t-1) n) := by
  by_cases h : ∀ k, ∃ n,hit (k+3) (2^(k+1)*t-1) n
  · exact .inl h
  right
  obtain ⟨k,w⟩ := Classical.not_forall.mp h
  refine ⟨k,fun j n a => w ?_⟩
  apply (same k _ j (Nat.mul_pos (Nat.pow_pos (by decide)) ht) (Nat.dvd_mul_right _ t)).mp
  rw [Nat.pow_add,Nat.mul_comm (2^(k+1)),Nat.mul_assoc] at a
  exact ⟨n,a⟩
#print axioms firstIndex
#print axioms same
#print axioms dichotomy
end AtlasPartitions.Higher
