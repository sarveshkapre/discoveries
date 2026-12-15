import PowerAlignment

namespace IntervalLCM
open Finset

def hits (s : Finset ℕ) (q : ℕ) := (s.filter fun y => q ∣ y).card

theorem split_hits {A B : Finset ℕ} (h : Disjoint A B) (q : ℕ) :
    hits (A ∪ B) q = hits A q + hits B q := by
  unfold hits
  rw [filter_union,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ A) (filter_subset _ B) h

theorem prefix_hits (n k q : ℕ) :
    n/q + hits (terms n k) q = (n+k)/q := by
  have hd : Disjoint (Ioc 0 n) (terms n k) :=
    Ioc_disjoint_Ioc.mpr (by omega)
  have h := split_hits hd q
  rw [show Ioc 0 n ∪ terms n k = Ioc 0 (n+k) from
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)] at h
  simpa only [hits,Nat.Ioc_filter_dvd_card_eq_div] using h.symm

theorem bounds_hits (n k : ℕ) {q : ℕ} (hq : 0 < q) :
    k/q ≤ hits (terms n k) q ∧ hits (terms n k) q ≤ (k-1)/q+1 := by
  have eq := prefix_hits n k q
  have lo (u : ℕ) := Nat.div_mul_le_self u q
  have hi (u : ℕ) : u < (u/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  have ht : (n/q+k/q)*q ≤ n+k := by rw [add_mul]; exact Nat.add_le_add (lo n) (lo k)
  have he := (Nat.le_div_iff_mul_le hq).mpr ht
  have hu : (n+k)/q < n/q+(k-1)/q+2 := by
    rw [Nat.div_lt_iff_lt_mul hq,add_mul,add_mul,two_mul]
    have a := hi n
    have b := hi (k-1)
    rw [add_mul,one_mul] at a b
    omega
  omega

theorem progression (l a s : ℕ) (hs : 0 < s) :
    ((terms l a).image (fun z => s*z)).card = a := by
  rw [card_image_of_injective]
  · simp [terms]
  · exact fun i j e => Nat.eq_of_mul_eq_mul_left hs e

theorem progression_hits (l a s : ℕ) (hs : 0 < s) {q : ℕ} (hq : 0 < q) :
    a/q ≤ hits ((terms l a).image (fun z => s*z)) q := by
  apply (bounds_hits l a hq).1.trans
  unfold hits
  apply card_le_card_of_injOn (fun z => s*z)
  · intro z hz
    obtain ⟨hm,hd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ hm, dvd_mul_of_dvd_right hd s⟩
  · exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hs e

theorem residual_bound {m k l a s : ℕ} {U : Finset ℕ} (hs : 0 < s)
    (eq : U ∪ (terms l a).image (fun z => s*z) = terms m k)
    (dis : Disjoint U ((terms l a).image (fun z => s*z)))
    {q : ℕ} (hq : 0 < q) :
    hits U q + a/q ≤ (k-1)/q+1 := by
  have h := (bounds_hits m k hq).2
  rw [← eq,split_hits dis q] at h
  exact (Nat.add_le_add_left (progression_hits l a s hs hq) _).trans h

end IntervalLCM
#print axioms IntervalLCM.bounds_hits
#print axioms IntervalLCM.residual_bound
