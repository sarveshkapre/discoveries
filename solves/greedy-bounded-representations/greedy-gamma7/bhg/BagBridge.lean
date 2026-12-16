import Multiplicity

namespace BoundedGreedy
open GreedyQuasipolynomial

variable {G h k : ℕ}

def BagGood (G h : ℕ) (T : Finset ℕ) : Prop :=
  ¬ ∃ b : Fin (G+1) → Multiset ℕ, Function.Injective b ∧
    (∀ r, (b r).card = h) ∧ (∀ r x, x ∈ b r → x ∈ T) ∧
    (∀ r u, (b r).sum = (b u).sum)

theorem one_bag (T : Finset ℕ) : BagGood 1 h T ↔ A369818.IsBn h T := by
  constructor
  · intro hgood s t hs ht hS hT heq
    by_contra hne
    apply hgood
    refine ⟨![s,t],?_,?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hne,Ne.symm hne]
    · intro i
      fin_cases i <;> simp [hs,ht]
    · intro i
      fin_cases i
      · exact hS
      · exact hT
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [heq]
  · rintro hB ⟨b,hi,hcard,hmem,hsum⟩
    have h01 := hi (hB (b 0) (b 1) (hcard 0) (hcard 1) (hmem 0) (hmem 1) (hsum 0 1))
    exact absurd h01 (by decide)

def support (w : VectorN k) : Finset ℕ := Finset.univ.image w

def bag (h : ℕ) (w u : VectorN k) : Multiset ℕ :=
  Multiset.replicate (h - wt u) 0 + ∑ i, Multiset.replicate (u i) (w i)

theorem bag_card {w u : VectorN k} (hu : wt u ≤ h) : (bag h w u).card = h := by
  rw [bag,Multiset.card_add,Multiset.card_replicate,Multiset.card_sum]
  simp only [Multiset.card_replicate]
  exact Nat.sub_add_cancel hu

theorem bag_sum (w u : VectorN k) : (bag h w u).sum = val w u := by
  change Multiset.sumAddMonoidHom
    (Multiset.replicate (h - wt u) 0 + ∑ i, Multiset.replicate (u i) (w i)) = _
  rw [map_add,map_sum]
  simp [Multiset.sumAddMonoidHom, Multiset.sum_replicate,val]

theorem bag_mem {w u : VectorN k} {x : ℕ} (hx : x ∈ bag h w u) :
    x ∈ insert 0 (support w) := by
  simp only [bag,Multiset.mem_add,Multiset.mem_sum] at hx
  rcases hx with hz | ⟨i,hi,hxi⟩
  · rw [(Multiset.mem_replicate.mp hz).2]
    exact Finset.mem_insert_self 0 _
  · rw [(Multiset.mem_replicate.mp hxi).2]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)

theorem bag_count {w : VectorN k} (hi : Function.Injective w)
    (hp : ∀ i, 0 < w i) (u : VectorN k) (i : Fin k) :
    (bag h w u).count (w i) = u i := by
  simp [bag,Multiset.count_sum',Multiset.count_replicate,hi.eq_iff,(hp i).ne]

def counts (w : VectorN k) (s : Multiset ℕ) : VectorN k := fun i => s.count (w i)

theorem total_counts {w : VectorN k} (hi : Function.Injective w) (hp : ∀ i, 0 < w i)
    {s : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ insert 0 (support w)) :
    s.count 0 + wt (counts w s) = s.card := by
  have h0 : 0 ∉ support w := by simp [support,fun i => (hp i).ne']
  have H := Multiset.sum_count_eq_card hs
  rw [Finset.sum_insert h0, support, Finset.sum_image hi.injOn] at H
  exact H

theorem value_counts {w : VectorN k} (hi : Function.Injective w) (hp : ∀ i, 0 < w i)
    {s : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ insert 0 (support w)) :
    val w (counts w s) = s.sum := by
  have h0 : 0 ∉ support w := by simp [support,fun i => (hp i).ne']
  have hsupp : s.toFinset ⊆ insert 0 (support w) := by
    intro x hx
    exact hs x (Multiset.mem_toFinset.mp hx)
  have hsum := Finset.sum_multiset_map_count s (fun y => y)
  simp only [Multiset.map_id',nsmul_eq_mul] at hsum
  have htotal : (∑ y ∈ s.toFinset, s.count y * y) =
      ∑ y ∈ insert 0 (support w), s.count y * y := by
    apply Finset.sum_subset hsupp
    intro y _ hy
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hy (Multiset.mem_toFinset.mpr hm)),zero_mul]
  rw [Finset.sum_insert h0, mul_zero, zero_add, support, Finset.sum_image hi.injOn] at htotal
  exact htotal.symm.trans hsum.symm

theorem good_iff_bag {w : VectorN k} (hi : Function.Injective w) (hp : ∀ i, 0 < w i) :
    Good G h w ↔ BagGood G h (insert 0 (support w)) := by
  constructor
  · rintro hw ⟨b,hinj,hcard,hmem,hsum⟩
    apply hw
    refine ⟨fun r => counts w (b r),?_,?_,?_⟩
    · intro r t heq
      change counts w (b r) = counts w (b t) at heq
      apply hinj
      apply Multiset.ext.mpr
      intro x
      by_cases hx : x ∈ insert 0 (support w)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · have h1 := total_counts hi hp (hmem r)
          have h2 := total_counts hi hp (hmem t)
          rw [heq,hcard] at h1
          rw [hcard] at h2
          omega
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
          exact congrFun heq i
      · rw [Multiset.count_eq_zero_of_notMem (fun hm => hx (hmem r x hm)),
            Multiset.count_eq_zero_of_notMem (fun hm => hx (hmem t x hm))]
    · intro r
      have H := total_counts hi hp (hmem r)
      rw [hcard] at H
      exact (Nat.le_add_left _ _).trans H.le
    · intro r t
      rw [value_counts hi hp (hmem r),value_counts hi hp (hmem t),hsum]
  · rintro hb ⟨a,hinj,hsize,heq⟩
    apply hb
    refine ⟨fun r => bag h w (a r),?_,fun r => bag_card (hsize r),fun _ _ hx => bag_mem hx,?_⟩
    · intro r t he
      apply hinj
      funext i
      have H := congrArg (Multiset.count (w i)) he
      rwa [bag_count hi hp,bag_count hi hp] at H
    · intro r t
      rw [bag_sum,bag_sum,heq]

end BoundedGreedy
#print axioms BoundedGreedy.good_iff_bag
