import Endpoint
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree


lemma retained (hw : 1<w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (ht : w ∉ t) (sz : card x ≤ card t + 2) (mc : c ∈ x) (hc : c ∈ t) (low : c ≤ w)
    (hz : up x z) (nz : Krow w t z ≠ 0) : c ∈ z := by
  by_contra no
  have cs : c < w := lt_of_le_of_ne low (by intro e;rw [e] at hc;contradiction)
  have lt : card z < card x := by
    by_contra! h
    exact no (by rw [←up_same hz h];exact mc)
  have tr := Krow_reach nz
  have le : card t ≤ card z := by
    by_contra! h
    have eq := up_same tr (by rw [card_cons];omega)
    exact ht (by rw [←eq];simp)
  by_cases eq : card t = card z
  · obtain ⟨_,a,ha,rfl⟩ := immediate hw (high_mono hx hz) eq nz
    have hu := grow hw (high_mono hx hz a ha)
    simp only [plug,mem_cons] at hc
    exact no (mem_of_mem_erase (hc.resolve_left (by omega)))
  obtain ⟨a,b,r,ha,ab,rfl,u,v⟩ := competing hw (high_mono hx hz) nz (by omega)
  have p := grow hw ha
  have q := grow hw (ha.trans ab)
  have l := Nat.mul_lt_mul_of_pos_left ab (show 0 < w by omega)
  have m : c ∈ r := by
    simp only [mem_cons] at hc
    exact (hc.resolve_left (by omega)).resolve_left (by omega)
  have h1 := up_adj u (by simp only [card_cons] at sz le eq ⊢;omega)
  have h2 := up_adj v (by simp only [card_cons] at sz le eq ⊢;omega)
  have mb : w*b ∈ z := by
    by_contra n
    exact only_new h1 no n (by omega) (by simp [m]) (by simp)
  have ma : w*a ∈ z := by
    by_contra n
    exact only_new h2 no n (by omega) (by simp [m]) (by simp)
  exact only_new (up_adj hz (by omega)) (fun h => p.not_ge (hm _ h))
    (fun h => q.not_ge (hm _ h)) l.ne ma mb

theorem rank_cancel (hw : 1<w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (ht : w ∉ t) (sz : card x ≤ card t + 2) (hc : 1 < c) (lt : c < w) :
    Krow w (c ::ₘ t) (c ::ₘ x) = Krow w t x := by
  symm
  apply identify_Krow w t x (fun y => Krow w (c ::ₘ t) (c ::ₘ y))
  intro z hz
  have hs := high_mono hx hz
  have inj : Set.InjOn (Multiset.cons c) (↑(cone z)) := by
    intro y _ y' _ e
    exact (cons_inj_right c).mp e
  have ss : (cone z).image (Multiset.cons c) ⊆ cone (c ::ₘ z) := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact mem_cone.mpr (stay (mem_cone.mp hu) c)
  have eq : up (w ::ₘ c ::ₘ z) (c ::ₘ t) ↔ up (w ::ₘ z) t := by
    rw [cons_swap w c]
    exact ⟨cancel_common (by omega) (high_cons.mpr ⟨hw,hs⟩),fun h => stay h c⟩
  rw [←Finset.sum_image (f:=Krow w (c ::ₘ t)) inj,←if_congr eq rfl rfl,←sum_Krow]
  apply Finset.sum_subset ss
  intro y hy miss
  by_contra nz
  have mm : ∀ d ∈ c ::ₘ x, d ≤ w := by simpa using And.intro lt.le hm
  have p := retained hw (high_cons.mpr ⟨hc,hx⟩) mm (by simp [ht,lt.ne.symm])
    (by simp;omega) (by simp) (by simp) lt.le ((stay hz c).trans (mem_cone.mp hy)) nz
  obtain ⟨u,rfl⟩ := exists_cons_of_mem p
  exact miss (Finset.mem_image.mpr ⟨u,mem_cone.mpr
    (cancel_common (by omega) hs (mem_cone.mp hy)),rfl⟩)

#print axioms rank_cancel

end Tree

end
end FactorPoset.Filter
