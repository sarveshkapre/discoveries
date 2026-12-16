import EndpointSpan
namespace IntervalLCM

theorem half_count {n m k s t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : 0 < t)
    (hc : s.Coprime t) :
    2*multiplicity n m k s t ≤ k+1 ∧ multiplicity n m k s t ≤ k-1 := by
  have hu := upper_align (n:=n) (m:=m) (k:=k) (s:=s) (by omega) ht hc
  have hd : (k-1)/s ≤ (k-1)/2 := Nat.div_le_div_left hs (by omega)
  omega

def price (s t : ℕ) := if t=1 then s+2 else s+t

theorem compressed_span {n m k s t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : 0 < t)
    (hc : s.Coprime t) (h : meets n m k s t) :
    width n m k s t ≤ price s t * (k-multiplicity n m k s t) := by
  let a := multiplicity n m k s t
  by_cases ha : a=0
  · apply le_trans (rational_span (by omega) h)
    change (s+t)*(k-1) ≤ price s t*(k-a)
    unfold price
    exact Nat.mul_le_mul (by split <;> omega) (by omega)
  have hp : 0 < multiplicity n m k s t := Nat.pos_of_ne_zero ha
  have hsp := aligned_span (by omega) (by omega) ht hp
  have hcnt := half_count (n:=n) (m:=m) hk hs ht hc
  have he : k-1 = (a-1)+(k-a) := by unfold a; omega
  change width n m k s t + s*t*(a-1) ≤ (s+t)*(k-1) at hsp
  rw [he,mul_add] at hsp
  change width n m k s t ≤ price s t * (k-a)
  unfold price
  split
  · rename_i ht1
    subst t
    have hlt : a-1 ≤ k-a := by unfold a; omega
    rw [show s+2=s+1+1 from rfl, add_mul (s+1) 1, one_mul]
    rw [mul_one,add_mul s 1 (a-1),one_mul] at hsp
    omega
  · rename_i ht1
    have heq : s+t ≤ s*t := by
      have hle := Nat.mul_le_mul_left s (show 2 ≤ t by omega)
      have hle' := Nat.mul_le_mul_right t hs
      rw [mul_two] at hle
      rw [two_mul] at hle'
      omega
    have hle := Nat.mul_le_mul_right (a-1) heq
    omega

def radius (k a : ℕ) :=
  if a ≤ 1+(k-1)/10 then 18 else if a ≤ 1+(k-1)/9 then 17 else 15

theorem radius_span {n m k s t : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m)
    (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (hh : width n m k s t ≤ 18*(k-multiplicity n m k s t)) :
    width n m k s t ≤ radius k (multiplicity n m k s t)*(k-multiplicity n m k s t) := by
  have hu := upper_align (n:=n) (m:=m) (k:=k) (s:=s) (by omega) ht hc
  unfold radius
  split
  · exact hh
  · rename_i h1
    have hm := aligned_meets (n:=n) (m:=m) (k:=k) (s:=s) (by omega) ht (by omega)
    have ho := align_order hd ht hm
    apply le_trans (compressed_span hk hs ht hc hm)
    apply Nat.mul_le_mul_right
    unfold price
    by_cases h9 : multiplicity n m k s t ≤ 1+(k-1)/9
    · have hl : s < 10 := by
        by_contra! he
        have hv : (k-1)/s ≤ (k-1)/10 := Nat.div_le_div_left he (by omega)
        omega
      split <;> omega
    · have hl : s < 9 := by
        by_contra! he
        have hv : (k-1)/s ≤ (k-1)/9 := Nat.div_le_div_left he (by omega)
        omega
      split <;> omega

end IntervalLCM
#print axioms IntervalLCM.compressed_span
#print axioms IntervalLCM.radius_span
