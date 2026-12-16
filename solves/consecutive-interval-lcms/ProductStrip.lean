import AlignedRun
import ResidualLayers

namespace IntervalLCM
open Finset

theorem residual_product {m k s t n : ℕ} (hk : 2 ≤ k)
    (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (eq : M n k = M m k) :
    (∏ y ∈ remainder n m k s t, y) * (multiplicity n m k s t).factorial ∣
    (k-1).factorial * M 0 (width n m k s t) := by
  have sp : 0 < s := by omega
  have ha : multiplicity n m k s t ≤ k-1 := by
    have h := upper_align (n:=n) (m:=m) (k:=k) sp ht hc
    have hd : (k-1)/s ≤ (k-1)/2 := Nat.div_le_div_left hs (by omega)
    omega
  have hsub : matched n m k s t ⊆ terms m k :=
    fun _ hy => ((in_matched sp ht hc).mp hy).1
  have hU : remainder n m k s t ∪ matched n m k s t = terms m k :=
    sdiff_union_of_subset hsub
  have hd : Disjoint (remainder n m k s t) (matched n m k s t) := sdiff_disjoint
  refine product_divides (m:=m+k) ha (Nat.pos_of_ne_zero (nonzero _ _)) ?_ ?_ ?_
  · intro y hy
    have hy' := (mem_sdiff.mp hy).1
    exact ⟨term_pos hy',(bounds hy').2⟩
  · intro y hy
    obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
    exact unaligned_smooth eq hy' fun hz => hn ((in_matched sp ht hc).mpr ⟨hy',hz⟩)
  · intro q hq
    exact residual_bound sp hU hd hq

theorem strip_bound {m k s t n : ℕ} (hk : 2 ≤ k)
    (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (eq : M n k = M m k) :
    (m+1)^(k-multiplicity n m k s t) * (multiplicity n m k s t).factorial ≤
    (k-1).factorial * M 0 (width n m k s t) := by
  have p := residual_product hk hs ht hc eq
  have hn := Nat.mul_pos (Nat.factorial_pos (k-1))
    (Nat.pos_of_ne_zero (nonzero 0 (width n m k s t)))
  apply le_trans _ (Nat.le_of_dvd hn p)
  apply Nat.mul_le_mul_right
  rw [← (sizes_align (n:=n) (m:=m) (k:=k) (s:=s) (by omega) ht hc).2,← Finset.prod_const]
  exact Finset.prod_le_prod fun _ hy => (bounds (mem_sdiff.mp hy).1).1

theorem smooth_bound {m k h : ℕ} (hC : ∀ y ∈ terms m k, y ∣ M 0 h) :
    (m+1)^k ≤ (k-1).factorial * M 0 h := by
  have hle : (∏ y ∈ terms m k, y) * Nat.factorial 0 ∣ (k-1).factorial * M 0 h :=
    product_divides (m:=m+k) (Nat.zero_le _) (Nat.pos_of_ne_zero (nonzero _ _))
      (fun _ hy => ⟨term_pos hy,(bounds hy).2⟩) hC
      (fun q hq => by simpa using (bounds_hits m k hq).2)
  rw [Nat.factorial_zero,mul_one] at hle
  apply le_trans _ (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero (nonzero _ _))) hle)
  calc
    _ = (∏ _ ∈ terms m k, (m+1)) := by rw [prod_const]; simp [terms]
    _ ≤ _ := Finset.prod_le_prod fun _ hy => (bounds hy).1

end IntervalLCM
#print axioms IntervalLCM.residual_product
#print axioms IntervalLCM.strip_bound
#print axioms IntervalLCM.smooth_bound
