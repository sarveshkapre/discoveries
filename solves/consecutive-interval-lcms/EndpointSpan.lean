import AlignedRun

namespace IntervalLCM
open Finset

def meets (n m k s t : ℕ) : Prop :=
  s*(n+1) ≤ t*(m+k) ∧ t*(m+1) ≤ s*(n+k)

theorem span_sum {n m k s t : ℕ} (hk : 1 ≤ k) :
    (s*(n+k)+t*(m+k)) = (s*(n+1)+t*(m+1))+(s+t)*(k-1) := by
  have h := congrArg (fun w : ℕ => (s+t)*w) (show k-1+1=k from by omega)
  rw [mul_add,mul_one] at h
  rw [mul_add s n k,mul_add t m k,mul_add s n 1,mul_add t m 1,mul_one,mul_one]
  rw [add_mul s t k] at h
  omega

theorem rational_span {n m k s t : ℕ} (hk : 1 ≤ k) (h : meets n m k s t) :
    width n m k s t ≤ (s+t)*(k-1) := by
  have e := span_sum (n:=n) (m:=m) (s:=s) (t:=t) hk
  unfold meets at h
  unfold width
  omega

theorem aligned_span {n m k s t : ℕ} (hk : 1 ≤ k) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < multiplicity n m k s t) :
    width n m k s t + s*t*(multiplicity n m k s t-1) ≤ (s+t)*(k-1) := by
  let z := offset n m s t
  let a := multiplicity n m k s t
  have hp : 0 < a := ha
  obtain ⟨hl,hr⟩ := (in_run (n:=n) (m:=m) (k:=k) (z:=z+1) hs ht).mp
    (mem_Ioc.mpr (show z < z+1 ∧ z+1 ≤ z+a from by omega))
  obtain ⟨ul,ur⟩ := (in_run (n:=n) (m:=m) (k:=k) (z:=z+a) hs ht).mp
    (mem_Ioc.mpr (show z < z+a ∧ z+a ≤ z+a from by omega))
  have l := Nat.mul_le_mul_left s (show n+1 ≤ t*(z+1) from (bounds hl).1)
  have r := Nat.mul_le_mul_left t (show m+1 ≤ s*(z+1) from (bounds hr).1)
  have u := Nat.mul_le_mul_left s (bounds ul).2
  have v := Nat.mul_le_mul_left t (bounds ur).2
  have h : s*t*(z+a)=s*t*(z+1)+s*t*(a-1) := by
    rw [← mul_add]
    exact congrArg (fun i => s*t*i) (by omega)
  rw [← mul_assoc] at l u
  rw [← mul_assoc,mul_comm t s] at r v
  have e := span_sum (n:=n) (m:=m) (s:=s) (t:=t) hk
  change max (s*(n+k)-t*(m+1)) (t*(m+k)-s*(n+1)) + s*t*(a-1) ≤ _
  omega

theorem align_order {n m k s t : ℕ} (hd : n+k ≤ m) (ht : 0 < t)
    (h : meets n m k s t) : t < s := by
  by_contra! hl
  have h1 := Nat.mul_le_mul_right (n+k) hl
  have h2 := Nat.mul_lt_mul_of_pos_left (show n+k < m+1 by omega) ht
  exact (not_lt_of_ge h.2) (lt_of_le_of_lt h1 h2)

theorem aligned_meets {n m k s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < multiplicity n m k s t) : meets n m k s t := by
  let z := offset n m s t
  have hz : z < z+1 ∧ z+1 ≤ z+multiplicity n m k s t := by omega
  obtain ⟨hl,hr⟩ := (in_run (n:=n) (m:=m) (k:=k) (z:=z+1) hs ht).mp (mem_Ioc.mpr hz)
  have l := Nat.mul_le_mul_left s (show n+1 ≤ t*(z+1) from (bounds hl).1)
  have r := Nat.mul_le_mul_left t (show m+1 ≤ s*(z+1) from (bounds hr).1)
  have u := Nat.mul_le_mul_left s (bounds hl).2
  have v := Nat.mul_le_mul_left t (bounds hr).2
  rw [← mul_assoc] at l u
  rw [← mul_assoc,mul_comm t s] at r v
  exact ⟨l.trans v,r.trans u⟩

end IntervalLCM
#print axioms IntervalLCM.aligned_span
#print axioms IntervalLCM.align_order
#print axioms IntervalLCM.aligned_meets
