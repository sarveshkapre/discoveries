import SpanBound
import ProductStrip

namespace IntervalLCM
open Finset

def rough (m k : ℕ) := (terms m k).filter fun y => ¬ y ∣ M 0 (18*k)

theorem mono_M {j h : ℕ} (hj : j ≤ h) : M 0 j ∣ M 0 h := by
  apply Finset.lcm_dvd
  intro y hy
  exact term_dvd (mem_Ioc.mpr ⟨(bounds hy).1,le_trans (bounds hy).2 (Nat.add_le_add_left hj 0)⟩)

theorem small_rough {n m k s t : ℕ} (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t)
    (eq : M n k = M m k) (hh : width n m k s t ≤ 18*(k-multiplicity n m k s t)) :
    rough m k ⊆ matched n m k s t := by
  intro y hy
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  apply (in_matched (by omega) ht hc).mpr
  refine ⟨hy,?_⟩
  by_contra ha
  have hb := hh.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact hn (dvd_trans (unaligned_smooth eq hy ha) (mono_M hb))

theorem grid_height {n m k s t : ℕ} (hk : 2 ≤ k)
    (hh : width n m k s t ≤ 18*k) : (s+t)*(k-1) ≤ 36*k ∧ s ≤ 72 := by
  have h := span_sum (n:=n) (m:=m) (s:=s) (t:=t) (k:=k) (by omega)
  unfold width at hh
  have hle : (s+t)*(k-1) ≤ 36*k := by omega
  have h72 : (s+t)*(k-1) ≤ 72*(k-1) := by omega
  have hst := Nat.le_of_mul_le_mul_right h72 (show 0 < k-1 by omega)
  exact ⟨hle,by omega⟩

theorem candidates {n m k s t : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m)
    (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t) (eq : M n k = M m k)
    (hh : width n m k s t ≤ 18*(k-multiplicity n m k s t))
    (hne : (rough m k).Nonempty) :
    s ∣ (rough m k).gcd id ∧ s ≤ 72 ∧ t < s ∧ width n m k s t ≤ 18*(k-1) ∧
    ∀ y ∈ rough m k, ∃ x ∈ terms n k, s*x = t*y := by
  have hr := small_rough hs ht hc eq hh
  have ha : ∀ y ∈ rough m k, aligned n k s t y := by
    intro y hy
    exact ((in_matched (by omega) ht hc).mp (hr hy)).2
  have hdv : s ∣ (rough m k).gcd id := by
    exact Finset.dvd_gcd fun y hy => aligned_multiple hc (ha y hy)
  have hpos : 0 < (matched n m k s t).card := card_pos.mpr (hne.mono hr)
  rw [(sizes_align (by omega) ht hc).1] at hpos
  have ht' := align_order hd ht (aligned_meets (by omega) ht hpos)
  have hb := hh.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have he := hh.trans (Nat.mul_le_mul_left 18 (show k-multiplicity n m k s t ≤ k-1 by omega))
  exact ⟨hdv,(grid_height hk hb).2,ht',he,ha⟩

def bounded (m k a : ℕ) : Prop :=
  (m+1)^(k-a) * a.factorial ≤ (k-1).factorial * M 0 (radius k a * (k-a))

theorem compressed_bound {n m k s t : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m)
    (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t) (eq : M n k = M m k)
    (hh : width n m k s t ≤ 18*(k-multiplicity n m k s t)) :
    bounded m k (multiplicity n m k s t) := by
  have h := mono_M (radius_span hk hd hs ht hc hh)
  exact (strip_bound hk hs ht hc eq).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero _ _)) h))

theorem no_rough {m k : ℕ} (h : rough m k = ∅) : bounded m k 0 := by
  have he : ∀ y ∈ terms m k, y ∣ M 0 (18*k) := by
    intro y hy
    by_contra hn
    have hf : y ∈ rough m k := mem_filter.mpr ⟨hy,hn⟩
    simp [h] at hf
  simpa [bounded,radius] using smooth_bound he

end IntervalLCM
#print axioms IntervalLCM.candidates
#print axioms IntervalLCM.compressed_bound
#print axioms IntervalLCM.no_rough
