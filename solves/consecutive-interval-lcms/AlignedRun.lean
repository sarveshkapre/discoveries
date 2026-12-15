import IntervalCount

namespace IntervalLCM
open Finset
def offset (n m s t : ℕ) := max (n/t) (m/s)
def multiplicity (n m k s t : ℕ) :=
  min ((n+k)/t) ((m+k)/s) - offset n m s t

def matched (n m k s t : ℕ) :=
  (terms (offset n m s t) (multiplicity n m k s t)).image fun z => s*z
def remainder (n m k s t : ℕ) := terms m k \ matched n m k s t

theorem in_run {n m k s t z : ℕ} (hs : 0 < s) (ht : 0 < t) :
    z ∈ terms (offset n m s t) (multiplicity n m k s t) ↔
    t*z ∈ terms n k ∧ s*z ∈ terms m k := by
  simp only [terms,mem_Ioc,multiplicity,offset]
  rw [show t*z = z*t from Nat.mul_comm t z, show s*z = z*s from Nat.mul_comm s z,
    ← Nat.div_lt_iff_lt_mul ht,← Nat.le_div_iff_mul_le ht,
    ← Nat.div_lt_iff_lt_mul hs,← Nat.le_div_iff_mul_le hs]
  omega

theorem in_matched {n m k s t y : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t) :
    y ∈ matched n m k s t ↔ y ∈ terms m k ∧ aligned n k s t y := by
  rw [matched,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hx,hy⟩ := (in_run hs ht).mp hz
    exact ⟨hy,_,hx,by ring⟩
  · rintro ⟨hy,ha⟩
    obtain ⟨z,rfl⟩ := aligned_multiple hc ha
    obtain ⟨x,hx,eq⟩ := ha
    have ex : x = t*z := Nat.eq_of_mul_eq_mul_left hs (eq.trans (by ring))
    exact ⟨z,(in_run hs ht).mpr ⟨ex ▸ hx,hy⟩,rfl⟩

theorem sizes_align {n m k s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t) :
    (matched n m k s t).card = multiplicity n m k s t ∧
    (remainder n m k s t).card = k - multiplicity n m k s t := by
  have h : matched n m k s t ⊆ terms m k :=
    fun _ hy => ((in_matched hs ht hc).mp hy).1
  have ha : (matched n m k s t).card = multiplicity n m k s t := progression _ _ _ hs
  refine ⟨ha,?_⟩
  rw [remainder,card_sdiff_of_subset h,ha]
  simp [terms]

theorem upper_align {n m k s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t) :
    multiplicity n m k s t ≤ (k-1)/s+1 := by
  apply le_trans _ (bounds_hits m k hs).2
  rw [← (sizes_align (n:=n) (m:=m) (k:=k) hs ht hc).1]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨h,ha⟩ := (in_matched hs ht hc).mp hy
  exact mem_filter.mpr ⟨h, aligned_multiple hc ha⟩

end IntervalLCM
#print axioms IntervalLCM.in_matched
#print axioms IntervalLCM.upper_align
