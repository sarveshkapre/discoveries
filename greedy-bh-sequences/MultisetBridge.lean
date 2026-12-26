module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace A369818

/-- The multiset definition used by the catalog statement. -/
def IsBn (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = n → Multiset.card t = n → (∀ x ∈ s, x ∈ S) →
    (∀ x ∈ t, x ∈ S) → s.sum = t.sum → s = t

private def bag (n : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) : Multiset ℕ :=
  Multiset.replicate (n - ∑ y ∈ T, m y) 0 + ∑ y ∈ T, Multiset.replicate (m y) y

private theorem bag_card {n : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hm : ∑ y ∈ T, m y ≤ n) : (bag n T m).card = n := by
  rw [bag, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  omega

private theorem bag_sum (n : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) :
    (bag n T m).sum = ∑ y ∈ T, m y * y := by
  change Multiset.sumAddMonoidHom
    (Multiset.replicate (n - ∑ y ∈ T, m y) 0 + ∑ y ∈ T, Multiset.replicate (m y) y) = _
  rw [map_add, map_sum]
  simp [Multiset.sumAddMonoidHom, Multiset.sum_replicate]

private theorem bag_mem {n x : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hx : x ∈ bag n T m) : x ∈ insert 0 T := by
  simp only [bag, Multiset.mem_add, Multiset.mem_sum] at hx
  rcases hx with hz | ⟨y, hy, hxy⟩
  · rw [(Multiset.mem_replicate.mp hz).2]
    exact Finset.mem_insert_self 0 T
  · rw [(Multiset.mem_replicate.mp hxy).2]
    exact Finset.mem_insert_of_mem hy

private theorem bag_count {n x : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hx : x ∈ T) (hx0 : x ≠ 0) : (bag n T m).count x = m x := by
  simp only [bag, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate,
    if_neg (Ne.symm hx0), zero_add]
  calc
    _ = (if x = x then m x else 0) :=
      Finset.sum_eq_single_of_mem x hx (by intro y _ hy; simp [hy])
    _ = m x := by simp

private theorem count_total {T : Finset ℕ} {s : Multiset ℕ}
    (hT : 0 ∉ T) (hs : ∀ x ∈ s, x ∈ insert 0 T) :
    s.count 0 + ∑ y ∈ T, s.count y = s.card := by
  rw [← Finset.sum_insert (f := fun y => s.count y) hT]
  exact Multiset.sum_count_eq_card hs

private theorem count_weighted {T : Finset ℕ} {s : Multiset ℕ}
    (hT : 0 ∉ T) (hs : ∀ x ∈ s, x ∈ insert 0 T) :
    ∑ y ∈ T, s.count y * y = s.sum := by
  have hsupp : s.toFinset ⊆ insert 0 T := by
    intro x hx
    exact hs x (Multiset.mem_toFinset.mp hx)
  have hsum := Finset.sum_multiset_map_count s (fun y => y)
  simp only [Multiset.map_id', nsmul_eq_mul] at hsum
  have htotal : (∑ y ∈ s.toFinset, s.count y * y) =
      ∑ y ∈ insert 0 T, s.count y * y := by
    apply Finset.sum_subset hsupp
    intro y _ hy
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hy (Multiset.mem_toFinset.mpr hm)), zero_mul]
  rw [Finset.sum_insert hT, mul_zero, zero_add] at htotal
  rw [← htotal]
  exact hsum.symm

private theorem cast_integral_part (z : ℤ) : (z.toNat : ℤ) = max z 0 := by omega

/-- Distinct equal-cardinality sums are exactly the balanced signed count vectors.
Zero pads each vector without affecting its weighted sum. -/
theorem multiset_iff_signed (n : ℕ) (T : Finset ℕ) (hT : 0 ∉ T) :
    IsBn n (insert 0 T) ↔
    ∀ z : ℕ → ℤ, (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) →
      (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) →
      (∑ y ∈ T, z y * (y : ℤ)) = 0 → ∀ y ∈ T, z y = 0 := by
  constructor
  · intro h z hzpos hzneg hz x hx
    let p : ℕ → ℕ := fun y => (z y).toNat
    let m : ℕ → ℕ := fun y => (-z y).toNat
    have hp : ∑ y ∈ T, p y ≤ n := by
      exact_mod_cast (show (↑(∑ y ∈ T, p y) : ℤ) ≤ (n : ℤ) by
        push_cast
        simpa [p, cast_integral_part] using hzpos)
    have hm : ∑ y ∈ T, m y ≤ n := by
      exact_mod_cast (show (↑(∑ y ∈ T, m y) : ℤ) ≤ (n : ℤ) by
        push_cast
        simpa [m, cast_integral_part] using hzneg)
    have hpz : ∀ y, ((p y : ℤ) - (m y : ℤ)) = z y := by
      intro y
      dsimp [p, m]
      omega
    have hweights : (bag n T p).sum = (bag n T m).sum := by
      rw [bag_sum, bag_sum]
      apply Int.ofNat_inj.mp
      push_cast
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_mul, hpz] using hz
    have heq := h _ _ (bag_card hp) (bag_card hm)
      (fun _ hy => bag_mem hy) (fun _ hy => bag_mem hy) hweights
    have hzero : x ≠ 0 := fun e => hT (e ▸ hx)
    have hcounts := congrArg (Multiset.count x) heq
    rw [bag_count hx hzero, bag_count hx hzero] at hcounts
    simpa [hcounts] using (hpz x).symm
  · intro h s t hs ht hmems hmemt heq
    let z : ℕ → ℤ := fun y => (s.count y : ℤ) - (t.count y : ℤ)
    have htotals := count_total hT hmems
    have htotalt := count_total hT hmemt
    have hsbound : (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) := by
      calc
        _ ≤ ∑ y ∈ T, (s.count y : ℤ) := Finset.sum_le_sum (by intro y _; dsimp [z]; omega)
        _ ≤ _ := by
          exact_mod_cast (show (∑ y ∈ T, s.count y) ≤ n by omega)
    have htbound : (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) := by
      calc
        _ ≤ ∑ y ∈ T, (t.count y : ℤ) := Finset.sum_le_sum (by intro y _; dsimp [z]; omega)
        _ ≤ _ := by
          exact_mod_cast (show (∑ y ∈ T, t.count y) ≤ n by omega)
    have hzweight : (∑ y ∈ T, z y * (y : ℤ)) = 0 := by
      simp only [z, sub_mul, Finset.sum_sub_distrib, ← Nat.cast_mul, ← Nat.cast_sum,
        count_weighted hT hmems, count_weighted hT hmemt, heq, sub_self]
    have hcoef := h z hsbound htbound hzweight
    have hcounts : ∀ y ∈ T, s.count y = t.count y := by
      intro y hy
      have hh := hcoef y hy
      dsimp [z] at hh
      omega
    apply Multiset.ext.mpr
    intro y
    by_cases hy : y ∈ T
    · exact hcounts y hy
    by_cases hy0 : y = 0
    · subst y
      have htots := Finset.sum_congr rfl hcounts
      omega
    · rw [Multiset.count_eq_zero_of_notMem (fun hm => hy (by simpa [hy0] using hmems y hm)),
        Multiset.count_eq_zero_of_notMem (fun hm => hy (by simpa [hy0] using hmemt y hm))]

/-- A failed greedy extension is witnessed by cancelling all common elements and keeping
a positive number of copies of the new value on one side. -/
theorem extension_iff_no_collision {n x : ℕ} {T : Finset ℕ}
    (hT : 0 ∉ T) (hxT : x ∉ T) (hx0 : x ≠ 0) (hprefix : IsBn n (insert 0 T)) :
    IsBn n (insert 0 (insert x T)) ↔
    ∀ (s : ℤ) (z : ℕ → ℤ), 1 ≤ s →
      (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) →
      s + (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) →
      s * (x : ℤ) = ∑ y ∈ T, z y * (y : ℤ) → False := by
  have hTx : 0 ∉ insert x T := by simp [Ne.symm hx0, hT]
  rw [multiset_iff_signed n (insert x T) hTx]
  constructor
  · intro h s z hs hp hm hw
    let z' : ℕ → ℤ := fun y => if y = x then -s else z y
    have hs0 : 0 ≤ s := by omega
    have hnot {y : ℕ} (hy : y ∈ T) : z' y = z y := by
      apply if_neg
      exact fun hxy => hxT (hxy ▸ hy)
    have hpos : ∑ y ∈ T, max (z' y) 0 = ∑ y ∈ T, max (z y) 0 :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hneg : ∑ y ∈ T, max (-z' y) 0 = ∑ y ∈ T, max (-z y) 0 :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hweight : ∑ y ∈ T, z' y * (y : ℤ) = ∑ y ∈ T, z y * (y : ℤ) :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hz : z' x = -s := if_pos rfl
    have hh := h z'
      (by rw [Finset.sum_insert hxT, hz, max_eq_right (by omega : -s ≤ 0), zero_add, hpos]
          exact hp)
      (by rw [Finset.sum_insert hxT, hz, neg_neg, max_eq_left hs0, hneg]
          exact hm)
      (by rw [Finset.sum_insert hxT, hz, hweight, ← hw, neg_mul, neg_add_cancel])
      x (Finset.mem_insert_self _ _)
    omega
  · intro h z hp hm hw
    rw [Finset.sum_insert hxT] at hp hm hw
    by_cases hzx : z x = 0
    · have hs : ∀ y ∈ T, z y = 0 := by
        rw [hzx] at hp hm hw
        simp only [max_self, zero_add, neg_zero, zero_mul] at hp hm hw
        exact (multiset_iff_signed n T hT).mp hprefix z hp hm hw
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hzx
      · exact hs y hy
    have neg_gives_false (b : ℕ → ℤ) (hb : b x < 0)
        (hbp : max (b x) 0 + (∑ y ∈ T, max (b y) 0) ≤ (n : ℤ))
        (hbm : max (-b x) 0 + (∑ y ∈ T, max (-b y) 0) ≤ (n : ℤ))
        (hbw : b x * (x : ℤ) + (∑ y ∈ T, b y * (y : ℤ)) = 0) : False := by
      rw [max_eq_right hb.le, zero_add] at hbp
      rw [max_eq_left (by omega : 0 ≤ -b x)] at hbm
      apply h (-b x) b (by omega) hbp hbm
      rw [neg_mul]
      omega
    exfalso
    by_cases hzneg : z x < 0
    · exact neg_gives_false z hzneg hp hm hw
    · apply neg_gives_false (fun y => -z y) (by omega)
      · exact hm
      · simpa only [neg_neg] using hp
      · simp only [neg_mul, Finset.sum_neg_distrib, ← neg_add, hw, neg_zero]

end A369818

#print axioms A369818.multiset_iff_signed
#print axioms A369818.extension_iff_no_collision
